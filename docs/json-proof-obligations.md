# What the fast paths do not claim: three deliberate differences

**1 December 2026 · base `970acb9` · claims reached from
`LeanLLVM/JSON/Parse.lean`, `LeanLLVM/JSON/ParseNative.lean` and
`LeanLLVM/JSON/Refinement/JsonDelivery*.lean`.**

The specification is `LeanLLVM/JSON/Spec.lean`. Its `Value` keeps a number as its exact
source lexeme (`Spec.lean:22-28`), an object as ordered, possibly repeated members whose
keys are code-point lists, and it has no notion of object identity. Three properties of
the fast paths therefore differ from a strict read of that value, by design. None of the
three is a proof target: each is a boundary that a theorem or a measurement makes exact.
For each: what is claimed, what is not claimed, what supports it, and where the reader
meets the declaration.

## 1. A limit outcome is a policy verdict, not a validity verdict

**Claimed.** `ParseError`'s four outcomes are separate constructors, so no value is both
a syntax rejection and a limit exhaustion, and only `invalid` carries a validity claim
(`Parse.lean:60-64`). `Limits` are policy bounds on one call, permitted by RFC 8259 §9
and §6; exceeding one reports that limit's own constructor and says nothing about whether
the input is valid JSON (`Parse.lean:24-27`). `parseBytes` fixes the precedence — input
length, then byte-order mark, then syntax, then token capacity (`Parse.lean:389-402`).
The native entries keep the constructors: on a producer refusal `decodeNativeOut` replays
the reference entry on the same limits and bytes and returns its `ParseError` verbatim,
so the reason, its payload, the offset and the precedence between a syntax refusal and a
limit outcome are the reference's by construction (`ParseNative.lean:155-172`); if the
replay accepts, the producer's own word is used, and statuses 2/3/4 decode to
`inputTooLong`/`depthExceeded`/`outOfCapacity` (`ParseNative.lean:144-153,173-186`).

**Not claimed.** A limit outcome is not a statement that the input is or is not valid
JSON, and nothing here proves the producer's decision under a limit. That decision is the
producer's; it is sound under `Hpart`, which no theorem states and only the corpus
observes (`docs/json-native-tape-pipeline.md` §"The trust boundary, which is the whole
evidence"). Two release-scope conditions bound
it: the producer refuses a container beyond `min(maxDepth, 520)` nesting and an input of
`2^30` bytes or more, so a configuration above either is outside the claim
(`docs/json-native-tape-pipeline.md` §"The trust boundary, which is the whole evidence"); `Limits.default` is inside both
(`Parse.lean:34-36`).

**Supported by.** `parseRef_sound` states its two clauses only for a successful parse and
for `.error (.invalid r)`; a limit outcome appears in neither (`Correct.lean:2731-2735`).
Measured: cross-entry status agreement — `status_diff = 0` and `accept_diff = 0` over the
103-document flat run, which compares the producer's C entry (`leanllvm_json_tape_flat`) with
the committed native C entry (`leanllvm_json_tape`) directly, with no replay; it exercises
neither the reference nor the replay, so it corroborates the status mapping rather than
checking it (`probes/bench/flat/run-20261130/accept.txt:104`; `flat-accept.c:80-86`). And
identical decisions, token counts and spans over the 372-document native differential, which
compares the reference `parseBytes` with the native entry `parseBytesNativeTape`
(`docs/json-native-tape-pipeline.md` §"The measurement"; `probes/bench/NativeTapeCheck.lean:173-174,316-317`).
`limit_diff` belongs to the flat run only, and increments inside a status-equal branch, so it
cannot separate the limit constructors.

**Where met.** The declaration and its contract are `decodeNativeOut`
(`ParseNative.lean:155-186`) and `parseBytesNativeTape` (`ParseNative.lean:190-195`). The
applied narrative is `docs/json-native-tape-pipeline.md` §"The repair: reference replay
on the refusal path" (§"The trust boundary, which is the whole evidence"), and the refusal channel the validate-only arm relies
on is `docs/json-validate-only-obligation.md` §"Observability, which is what bounds the exposure".

## 2. The Python delivery yields values, not lexemes

**Claimed.** The reference keeps a number as its source lexeme (`Spec.lean:22-28`); the
delivered object is its Python image `toPy` — a number as an `int` or a binary64 `float`
(`JsonDeliveryBuild.lean:80-86`), a string as a code-point list, an object as an
insertion-ordered dict (`JsonDeliveryBuild.lean:88-100`). `buildVal` is
`deliver_value_fast`'s model (`probes/bench/python-delivery/pdjson.c`) over the record
stream `encTokens` (`JsonDeliveryBuild.lean:358,382`); a big integer's record carries its
source span and
the builder converts it with `intOfLexeme` (`JsonDeliveryBuild.lean:394`), so the
delivered object is still an `int`, not the text.
`decodeDelivery_pack` proves the producer's words and
arena decode to `encTokens` of the reference token list
(`JsonDeliveryProducer.lean:1244-1254`); `buildVal_of_decode` substitutes that stream
into the builder (`JsonDeliveryProducer.lean:1256-1264`); and
`build_delivery_eq_reference` states the composition — on a document the reference
accepts at `Limits.default`, the builder returns `toPy` of the value `decodeTape` reads
(`JsonDeliveryBuild.lean:919-928`).

**Not claimed.** Not the reference value itself. `toPy` discards the lexeme and the theorem's
conclusion is `toPy v`, so no re-serialisation of the delivered object reproduces the
source. A number is the converted value, not its text: the consumer's lexeme check is the
grammar (`JsonNum.lean:680`, `numCarriedValidator_iff`), and the emitted conversion is the
correctly rounded binary64 only on the exact-operand class those statements name
(`JsonNum.lean:774`, `emittedDiv_eq_fastBinary`; above `2^53` the C rounds before the
divide and that equality is not true of it, as the statement records). A decimal that
overflows binary64 is refused (`probes/bench/python-delivery/capture-delivery.txt:63`),
where the reference keeps the lexeme — an acceptance difference, stated at
`JsonDeliveryBuild.lean:59-64`, not a value difference. The delivery entry itself carries
no lexeme verdict: its declaration says the consumer is the check on that path, and its
acceptance on its own is wider than the reference on malformed strings and numbers
(`ParseNative.lean:209-219`). The shipped C is pinned at one captured stream, not proved
equal to the model (`JsonDeliveryProducer.lean:39-47`); `buildVal`'s fuel and the
`TAPE_MAX_DEPTH` refusal are outside the model; and `SourceBodyRead`, `EscapedBodyRead`
and `FloatFinite` are hypotheses of `build_delivery_eq_reference`, not proved.

**Supported by.** The capture: `probes/bench/python-delivery/capture-delivery.txt:57`
renders the fixture's built object as keys, ints, strings and binary64 payloads
(`k97:i9`, `k115:s…`, `k102:d…`), and the `#guard`s at
`JsonDeliveryProducer.lean:1360-1392` compare the model to it. The theorems above are the
specification side — `buildVal_encTokens` (`JsonDeliveryBuild.lean:655`) is the core one,
which `build_delivery_eq_reference` composes — and the capture is the shipped builder's
observation.

**Where met.** `toPy` and `buildVal` (`JsonDeliveryBuild.lean:244-273,374-382`), the
delivery entry's declaration (`ParseNative.lean:209-224`), and the capture output
(`probes/bench/python-delivery/capture-delivery.txt`). The parse-side entry this one sits
beside is described in `docs/json-native-tape-pipeline.md` §"What it is".

## 3. A memoised key is a shared object

**Claimed.** `pd_memo_key` (`probes/bench/python-delivery/pdjson.c`) gives a name one
string object and reuses it. The model is `PdMemo`: a 64-slot linear-probe table with a
one-character bypass in front of it (`JsonDeliveryProducer.lean:446-521`). A hit returns the stored identity and leaves the
table unchanged (`keyTable_hit`, `JsonDeliveryProducer.lean:523-530`; `key_table_hit`,
`:786-791`); the one-byte bypass hands out CPython's cached object, so two members of
`"k"` share it even with the table full (`key_char_bypass`, `:766-772`; `key_char_shared`,
`:774-778`); an inserted name is held, so the next member of the same bytes receives the
identity the insert handed out (`key_insert_shares`, `:800-805`); and a name first met
after the table is full is built afresh, so it does not share (`key_full_fresh`,
`:807-820`). A hit's entry is a member of the coarse `KeyMemo`'s recorded names
(`probe_hit_mem`, `:822-834`).

**Not claimed.** Identity is not part of the reference value: `Spec.Value.object` members
are ordered code-point keys with no object identity (`Spec.lean:17-30`), and `==` and the
delivered value are unaffected by sharing (`JsonDeliveryBuild.lean:47-54`). Sharing holds
only for names the table carries: outside the 64 slots, or on a full probe chain, the
builder builds the key without recording it, and a later equal name gets a fresh object.
The table's no-duplicate property is not proved, so a hit is reached through the coarse
model by membership (`probe_hit_mem`), not by a first-match `lookup`. The one-character
identity is CPython's cache, an observation of CPython rather than a fact about this
tree. The shipped builder's agreement is pinned at the capture, not proved
(`JsonDeliveryProducer.lean:39-47`).

**Supported by.** The capture's key-identity rows, each an `is`-comparison made in the
shipped builder: `memo table_hit_shared: True`, `one_char_shared: True`,
`arena_hit_shared: True`, `full_fallback_unshared: True`, `held_after_full_shared: True`
(`probes/bench/python-delivery/capture-delivery.txt:58-62`), and the `#guard`s that
reproduce them from the model (`JsonDeliveryProducer.lean:1464-1483`). The clauses above
are theorems; the capture is what pins the shipped builder's agreement with them.

**Where met.** `PdMemo`/`PdMemo.key` and the clauses
(`JsonDeliveryProducer.lean:446-834`); the capture and its script
(`probes/bench/python-delivery/capture-delivery.sh`,
`probes/bench/python-delivery/capture-delivery.py:27-57`).

## The three together

They are the three properties this page treats, and each is a statement about a fast path,
not about the reference parser, whose `Value` and `ParseError` are unchanged. The first
bounds what an outcome means — a limit is a policy stop, never a validity verdict. The
second bounds what a delivered object is — a Python value, not the source text. The third
bounds what a key is — one shared object inside one built value, for names the table
holds.
On acceptance, the clauses are separately conditioned, and the directions are divergences. On
the delivered path, where the consumer validates bodies and lexemes, only the binary64
overflow in the second changes acceptance, as the shipped consumer implements those checks:
its refusal arms are `bad_number`, `bad_escape`, `bad_utf8`, `unpaired_surrogate`,
`noncharacter` and `control_character` (`probes/bench/python-delivery/pdjson.c:339-366`),
and the number grammar is `numCarriedValidator_iff`; the capture pins only the delivered
object, the key identities and the overflow (§2). The consumer's checks are what remove the
malformed strings and numbers that the delivery entry would otherwise accept. The delivery
entry on its own is wider than the reference on malformed strings and numbers because the
consumer is absent (§2), independently of the parse entry. For the native parse entry, what
remains is the producer's accept/refuse decision (`Hpart`, §1): where it fails, acceptance
can diverge in either direction — the entry refuses, with the producer's own constructor (a
limit constructor or `invalid`), a document the reference accepts, or accepts one the
reference refuses — and `Hpart` is unproved. The third
changes neither which documents are accepted nor what value is delivered.
