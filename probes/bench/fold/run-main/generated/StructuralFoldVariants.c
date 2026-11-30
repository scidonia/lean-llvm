// Lean compiler output
// Module: LeanLLVM.JSON.StructuralFoldVariants
// Imports: public import Init public meta import Init public import LeanLLVM.JSON.ParseNative public import LeanLLVM.JSON.StructuralSummary
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
size_t lean_usize_of_nat(lean_object*);
size_t lean_usize_add(size_t, size_t);
size_t lean_usize_sub(size_t, size_t);
uint64_t lean_uint8_to_uint64(uint8_t);
uint64_t lean_uint64_xor(uint64_t, uint64_t);
uint64_t lean_uint64_mul(uint64_t, uint64_t);
uint64_t lean_uint64_add(uint64_t, uint64_t);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_uint8_dec_eq(uint8_t, uint8_t);
uint8_t lean_byte_array_uget(lean_object*, size_t);
uint64_t lean_uint64_shift_left(uint64_t, uint64_t);
uint64_t lean_uint64_lor(uint64_t, uint64_t);
uint64_t lean_uint64_land(uint64_t, uint64_t);
uint8_t lean_uint64_dec_eq(uint64_t, uint64_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_uint64_to_nat(uint64_t);
LEAN_EXPORT uint8_t lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_byteAt(lean_object*, size_t);
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_byteAt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_wordAt(lean_object*, size_t);
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_wordAt___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint64_t lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_fnv(uint64_t, uint8_t);
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_fnv___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_tagOf(uint64_t);
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_tagOf___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_foldWordLoop(lean_object*, size_t, size_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_foldWordLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_summaryOfTapeWordImpl(lean_object*);
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_summaryOfTapeWordImpl___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_foldKindLoop(lean_object*, size_t, size_t, uint64_t, uint64_t);
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_foldKindLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_summaryOfTapeKindImpl(lean_object*);
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_summaryOfTapeKindImpl___boxed(lean_object*);
LEAN_EXPORT uint8_t lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_byteAt(lean_object* v_b_1_, size_t v_i_2_){
_start:
{
uint8_t v___x_3_; 
v___x_3_ = lean_byte_array_uget(v_b_1_, v_i_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_byteAt___boxed(lean_object* v_b_4_, lean_object* v_i_5_){
_start:
{
size_t v_i_boxed_6_; uint8_t v_res_7_; lean_object* v_r_8_; 
v_i_boxed_6_ = lean_unbox_usize(v_i_5_);
lean_dec(v_i_5_);
v_res_7_ = lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_byteAt(v_b_4_, v_i_boxed_6_);
lean_dec_ref(v_b_4_);
v_r_8_ = lean_box(v_res_7_);
return v_r_8_;
}
}
LEAN_EXPORT uint64_t lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_wordAt(lean_object* v_b_9_, size_t v_p_10_){
_start:
{
uint8_t v___x_11_; uint64_t v___x_12_; size_t v___x_13_; size_t v___x_14_; uint8_t v___x_15_; uint64_t v___x_16_; uint64_t v___x_17_; uint64_t v___x_18_; uint64_t v___x_19_; size_t v___x_20_; size_t v___x_21_; uint8_t v___x_22_; uint64_t v___x_23_; uint64_t v___x_24_; uint64_t v___x_25_; uint64_t v___x_26_; size_t v___x_27_; size_t v___x_28_; uint8_t v___x_29_; uint64_t v___x_30_; uint64_t v___x_31_; uint64_t v___x_32_; uint64_t v___x_33_; size_t v___x_34_; size_t v___x_35_; uint8_t v___x_36_; uint64_t v___x_37_; uint64_t v___x_38_; uint64_t v___x_39_; uint64_t v___x_40_; size_t v___x_41_; size_t v___x_42_; uint8_t v___x_43_; uint64_t v___x_44_; uint64_t v___x_45_; uint64_t v___x_46_; uint64_t v___x_47_; size_t v___x_48_; size_t v___x_49_; uint8_t v___x_50_; uint64_t v___x_51_; uint64_t v___x_52_; uint64_t v___x_53_; uint64_t v___x_54_; size_t v___x_55_; size_t v___x_56_; uint8_t v___x_57_; uint64_t v___x_58_; uint64_t v___x_59_; uint64_t v___x_60_; uint64_t v___x_61_; 
v___x_11_ = lean_byte_array_uget(v_b_9_, v_p_10_);
v___x_12_ = lean_uint8_to_uint64(v___x_11_);
v___x_13_ = ((size_t)1ULL);
v___x_14_ = lean_usize_add(v_p_10_, v___x_13_);
v___x_15_ = lean_byte_array_uget(v_b_9_, v___x_14_);
v___x_16_ = lean_uint8_to_uint64(v___x_15_);
v___x_17_ = 8ULL;
v___x_18_ = lean_uint64_shift_left(v___x_16_, v___x_17_);
v___x_19_ = lean_uint64_lor(v___x_12_, v___x_18_);
v___x_20_ = ((size_t)2ULL);
v___x_21_ = lean_usize_add(v_p_10_, v___x_20_);
v___x_22_ = lean_byte_array_uget(v_b_9_, v___x_21_);
v___x_23_ = lean_uint8_to_uint64(v___x_22_);
v___x_24_ = 16ULL;
v___x_25_ = lean_uint64_shift_left(v___x_23_, v___x_24_);
v___x_26_ = lean_uint64_lor(v___x_19_, v___x_25_);
v___x_27_ = ((size_t)3ULL);
v___x_28_ = lean_usize_add(v_p_10_, v___x_27_);
v___x_29_ = lean_byte_array_uget(v_b_9_, v___x_28_);
v___x_30_ = lean_uint8_to_uint64(v___x_29_);
v___x_31_ = 24ULL;
v___x_32_ = lean_uint64_shift_left(v___x_30_, v___x_31_);
v___x_33_ = lean_uint64_lor(v___x_26_, v___x_32_);
v___x_34_ = ((size_t)4ULL);
v___x_35_ = lean_usize_add(v_p_10_, v___x_34_);
v___x_36_ = lean_byte_array_uget(v_b_9_, v___x_35_);
v___x_37_ = lean_uint8_to_uint64(v___x_36_);
v___x_38_ = 32ULL;
v___x_39_ = lean_uint64_shift_left(v___x_37_, v___x_38_);
v___x_40_ = lean_uint64_lor(v___x_33_, v___x_39_);
v___x_41_ = ((size_t)5ULL);
v___x_42_ = lean_usize_add(v_p_10_, v___x_41_);
v___x_43_ = lean_byte_array_uget(v_b_9_, v___x_42_);
v___x_44_ = lean_uint8_to_uint64(v___x_43_);
v___x_45_ = 40ULL;
v___x_46_ = lean_uint64_shift_left(v___x_44_, v___x_45_);
v___x_47_ = lean_uint64_lor(v___x_40_, v___x_46_);
v___x_48_ = ((size_t)6ULL);
v___x_49_ = lean_usize_add(v_p_10_, v___x_48_);
v___x_50_ = lean_byte_array_uget(v_b_9_, v___x_49_);
v___x_51_ = lean_uint8_to_uint64(v___x_50_);
v___x_52_ = 48ULL;
v___x_53_ = lean_uint64_shift_left(v___x_51_, v___x_52_);
v___x_54_ = lean_uint64_lor(v___x_47_, v___x_53_);
v___x_55_ = ((size_t)7ULL);
v___x_56_ = lean_usize_add(v_p_10_, v___x_55_);
v___x_57_ = lean_byte_array_uget(v_b_9_, v___x_56_);
v___x_58_ = lean_uint8_to_uint64(v___x_57_);
v___x_59_ = 56ULL;
v___x_60_ = lean_uint64_shift_left(v___x_58_, v___x_59_);
v___x_61_ = lean_uint64_lor(v___x_54_, v___x_60_);
return v___x_61_;
}
}
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_wordAt___boxed(lean_object* v_b_62_, lean_object* v_p_63_){
_start:
{
size_t v_p_boxed_64_; uint64_t v_res_65_; lean_object* v_r_66_; 
v_p_boxed_64_ = lean_unbox_usize(v_p_63_);
lean_dec(v_p_63_);
v_res_65_ = lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_wordAt(v_b_62_, v_p_boxed_64_);
lean_dec_ref(v_b_62_);
v_r_66_ = lean_box_uint64(v_res_65_);
return v_r_66_;
}
}
LEAN_EXPORT uint64_t lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_fnv(uint64_t v_h_67_, uint8_t v_t_68_){
_start:
{
uint64_t v___x_69_; uint64_t v___x_70_; uint64_t v___x_71_; uint64_t v___x_72_; 
v___x_69_ = lean_uint8_to_uint64(v_t_68_);
v___x_70_ = lean_uint64_xor(v_h_67_, v___x_69_);
v___x_71_ = 1099511628211ULL;
v___x_72_ = lean_uint64_mul(v___x_70_, v___x_71_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_fnv___boxed(lean_object* v_h_73_, lean_object* v_t_74_){
_start:
{
uint64_t v_h_boxed_75_; uint8_t v_t_boxed_76_; uint64_t v_res_77_; lean_object* v_r_78_; 
v_h_boxed_75_ = lean_unbox_uint64(v_h_73_);
lean_dec_ref(v_h_73_);
v_t_boxed_76_ = lean_unbox(v_t_74_);
v_res_77_ = lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_fnv(v_h_boxed_75_, v_t_boxed_76_);
v_r_78_ = lean_box_uint64(v_res_77_);
return v_r_78_;
}
}
LEAN_EXPORT uint8_t lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_tagOf(uint64_t v_k_79_){
_start:
{
uint64_t v___x_80_; uint8_t v___x_81_; 
v___x_80_ = 0ULL;
v___x_81_ = lean_uint64_dec_eq(v_k_79_, v___x_80_);
if (v___x_81_ == 0)
{
uint64_t v___x_82_; uint8_t v___x_83_; 
v___x_82_ = 1ULL;
v___x_83_ = lean_uint64_dec_eq(v_k_79_, v___x_82_);
if (v___x_83_ == 0)
{
uint64_t v___x_84_; uint8_t v___x_85_; 
v___x_84_ = 2ULL;
v___x_85_ = lean_uint64_dec_eq(v_k_79_, v___x_84_);
if (v___x_85_ == 0)
{
uint64_t v___x_86_; uint8_t v___x_87_; 
v___x_86_ = 3ULL;
v___x_87_ = lean_uint64_dec_eq(v_k_79_, v___x_86_);
if (v___x_87_ == 0)
{
uint64_t v___x_88_; uint8_t v___x_89_; 
v___x_88_ = 4ULL;
v___x_89_ = lean_uint64_dec_eq(v_k_79_, v___x_88_);
if (v___x_89_ == 0)
{
uint64_t v___x_90_; uint8_t v___x_91_; 
v___x_90_ = 5ULL;
v___x_91_ = lean_uint64_dec_eq(v_k_79_, v___x_90_);
if (v___x_91_ == 0)
{
uint64_t v___x_92_; uint8_t v___x_93_; 
v___x_92_ = 6ULL;
v___x_93_ = lean_uint64_dec_eq(v_k_79_, v___x_92_);
if (v___x_93_ == 0)
{
uint64_t v___x_94_; uint8_t v___x_95_; 
v___x_94_ = 7ULL;
v___x_95_ = lean_uint64_dec_eq(v_k_79_, v___x_94_);
if (v___x_95_ == 0)
{
uint64_t v___x_96_; uint8_t v___x_97_; 
v___x_96_ = 8ULL;
v___x_97_ = lean_uint64_dec_eq(v_k_79_, v___x_96_);
if (v___x_97_ == 0)
{
uint64_t v___x_98_; uint8_t v___x_99_; 
v___x_98_ = 9ULL;
v___x_99_ = lean_uint64_dec_eq(v_k_79_, v___x_98_);
if (v___x_99_ == 0)
{
uint64_t v___x_100_; uint8_t v___x_101_; 
v___x_100_ = 10ULL;
v___x_101_ = lean_uint64_dec_eq(v_k_79_, v___x_100_);
if (v___x_101_ == 0)
{
uint8_t v___x_102_; 
v___x_102_ = 110;
return v___x_102_;
}
else
{
uint8_t v___x_103_; 
v___x_103_ = 34;
return v___x_103_;
}
}
else
{
uint8_t v___x_104_; 
v___x_104_ = 35;
return v___x_104_;
}
}
else
{
uint8_t v___x_105_; 
v___x_105_ = 102;
return v___x_105_;
}
}
else
{
uint8_t v___x_106_; 
v___x_106_ = 116;
return v___x_106_;
}
}
else
{
uint8_t v___x_107_; 
v___x_107_ = 110;
return v___x_107_;
}
}
else
{
uint8_t v___x_108_; 
v___x_108_ = 0;
return v___x_108_;
}
}
else
{
uint8_t v___x_109_; 
v___x_109_ = 0;
return v___x_109_;
}
}
else
{
uint8_t v___x_110_; 
v___x_110_ = 125;
return v___x_110_;
}
}
else
{
uint8_t v___x_111_; 
v___x_111_ = 123;
return v___x_111_;
}
}
else
{
uint8_t v___x_112_; 
v___x_112_ = 93;
return v___x_112_;
}
}
else
{
uint8_t v___x_113_; 
v___x_113_ = 91;
return v___x_113_;
}
}
}
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_tagOf___boxed(lean_object* v_k_114_){
_start:
{
uint64_t v_k_boxed_115_; uint8_t v_res_116_; lean_object* v_r_117_; 
v_k_boxed_115_ = lean_unbox_uint64(v_k_114_);
lean_dec_ref(v_k_114_);
v_res_116_ = lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_tagOf(v_k_boxed_115_);
v_r_117_ = lean_box(v_res_116_);
return v_r_117_;
}
}
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_foldWordLoop(lean_object* v_b_118_, size_t v_p_119_, size_t v_remaining_120_, uint64_t v_h_121_, uint64_t v_c_122_){
_start:
{
uint64_t v___y_124_; uint64_t v___y_125_; uint8_t v___y_132_; size_t v___x_139_; uint8_t v___x_140_; uint8_t v___y_142_; 
v___x_139_ = ((size_t)0ULL);
v___x_140_ = lean_usize_dec_eq(v_remaining_120_, v___x_139_);
if (v___x_140_ == 0)
{
uint8_t v___x_147_; uint64_t v___x_148_; size_t v___x_149_; size_t v___x_150_; uint8_t v___x_151_; uint64_t v___x_152_; uint64_t v___x_153_; uint64_t v___x_154_; uint64_t v___x_155_; size_t v___x_156_; size_t v___x_157_; uint8_t v___x_158_; uint64_t v___x_159_; uint64_t v___x_160_; uint64_t v___x_161_; uint64_t v___x_162_; size_t v___x_163_; size_t v___x_164_; uint8_t v___x_165_; uint64_t v___x_166_; uint64_t v___x_167_; uint64_t v___x_168_; uint64_t v___x_169_; size_t v___x_170_; size_t v___x_171_; uint8_t v___x_172_; uint64_t v___x_173_; uint64_t v___x_174_; uint64_t v___x_175_; uint64_t v___x_176_; size_t v___x_177_; size_t v___x_178_; uint8_t v___x_179_; uint64_t v___x_180_; uint64_t v___x_181_; uint64_t v___x_182_; uint64_t v___x_183_; size_t v___x_184_; size_t v___x_185_; uint8_t v___x_186_; uint64_t v___x_187_; uint64_t v___x_188_; uint64_t v___x_189_; uint64_t v___x_190_; size_t v___x_191_; size_t v___x_192_; uint8_t v___x_193_; uint64_t v___x_194_; uint64_t v___x_195_; uint64_t v___x_196_; uint64_t v___x_197_; uint64_t v___x_198_; uint64_t v_k_199_; uint64_t v___x_200_; uint8_t v___x_201_; 
v___x_147_ = lean_byte_array_uget(v_b_118_, v_p_119_);
v___x_148_ = lean_uint8_to_uint64(v___x_147_);
v___x_149_ = ((size_t)1ULL);
v___x_150_ = lean_usize_add(v_p_119_, v___x_149_);
v___x_151_ = lean_byte_array_uget(v_b_118_, v___x_150_);
v___x_152_ = lean_uint8_to_uint64(v___x_151_);
v___x_153_ = 8ULL;
v___x_154_ = lean_uint64_shift_left(v___x_152_, v___x_153_);
v___x_155_ = lean_uint64_lor(v___x_148_, v___x_154_);
v___x_156_ = ((size_t)2ULL);
v___x_157_ = lean_usize_add(v_p_119_, v___x_156_);
v___x_158_ = lean_byte_array_uget(v_b_118_, v___x_157_);
v___x_159_ = lean_uint8_to_uint64(v___x_158_);
v___x_160_ = 16ULL;
v___x_161_ = lean_uint64_shift_left(v___x_159_, v___x_160_);
v___x_162_ = lean_uint64_lor(v___x_155_, v___x_161_);
v___x_163_ = ((size_t)3ULL);
v___x_164_ = lean_usize_add(v_p_119_, v___x_163_);
v___x_165_ = lean_byte_array_uget(v_b_118_, v___x_164_);
v___x_166_ = lean_uint8_to_uint64(v___x_165_);
v___x_167_ = 24ULL;
v___x_168_ = lean_uint64_shift_left(v___x_166_, v___x_167_);
v___x_169_ = lean_uint64_lor(v___x_162_, v___x_168_);
v___x_170_ = ((size_t)4ULL);
v___x_171_ = lean_usize_add(v_p_119_, v___x_170_);
v___x_172_ = lean_byte_array_uget(v_b_118_, v___x_171_);
v___x_173_ = lean_uint8_to_uint64(v___x_172_);
v___x_174_ = 32ULL;
v___x_175_ = lean_uint64_shift_left(v___x_173_, v___x_174_);
v___x_176_ = lean_uint64_lor(v___x_169_, v___x_175_);
v___x_177_ = ((size_t)5ULL);
v___x_178_ = lean_usize_add(v_p_119_, v___x_177_);
v___x_179_ = lean_byte_array_uget(v_b_118_, v___x_178_);
v___x_180_ = lean_uint8_to_uint64(v___x_179_);
v___x_181_ = 40ULL;
v___x_182_ = lean_uint64_shift_left(v___x_180_, v___x_181_);
v___x_183_ = lean_uint64_lor(v___x_176_, v___x_182_);
v___x_184_ = ((size_t)6ULL);
v___x_185_ = lean_usize_add(v_p_119_, v___x_184_);
v___x_186_ = lean_byte_array_uget(v_b_118_, v___x_185_);
v___x_187_ = lean_uint8_to_uint64(v___x_186_);
v___x_188_ = 48ULL;
v___x_189_ = lean_uint64_shift_left(v___x_187_, v___x_188_);
v___x_190_ = lean_uint64_lor(v___x_183_, v___x_189_);
v___x_191_ = ((size_t)7ULL);
v___x_192_ = lean_usize_add(v_p_119_, v___x_191_);
v___x_193_ = lean_byte_array_uget(v_b_118_, v___x_192_);
v___x_194_ = lean_uint8_to_uint64(v___x_193_);
v___x_195_ = 56ULL;
v___x_196_ = lean_uint64_shift_left(v___x_194_, v___x_195_);
v___x_197_ = lean_uint64_lor(v___x_190_, v___x_196_);
v___x_198_ = 15ULL;
v_k_199_ = lean_uint64_land(v___x_197_, v___x_198_);
v___x_200_ = 10ULL;
v___x_201_ = lean_uint64_dec_eq(v_k_199_, v___x_200_);
if (v___x_201_ == 0)
{
uint64_t v___x_202_; uint8_t v___x_203_; 
v___x_202_ = 0ULL;
v___x_203_ = lean_uint64_dec_eq(v_k_199_, v___x_202_);
if (v___x_203_ == 0)
{
uint64_t v___x_204_; uint8_t v___x_205_; 
v___x_204_ = 1ULL;
v___x_205_ = lean_uint64_dec_eq(v_k_199_, v___x_204_);
if (v___x_205_ == 0)
{
uint64_t v___x_206_; uint8_t v___x_207_; 
v___x_206_ = 2ULL;
v___x_207_ = lean_uint64_dec_eq(v_k_199_, v___x_206_);
if (v___x_207_ == 0)
{
uint64_t v___x_208_; uint8_t v___x_209_; 
v___x_208_ = 3ULL;
v___x_209_ = lean_uint64_dec_eq(v_k_199_, v___x_208_);
if (v___x_209_ == 0)
{
uint64_t v___x_210_; uint8_t v___x_211_; 
v___x_210_ = 4ULL;
v___x_211_ = lean_uint64_dec_eq(v_k_199_, v___x_210_);
if (v___x_211_ == 0)
{
uint64_t v___x_212_; uint8_t v___x_213_; 
v___x_212_ = 5ULL;
v___x_213_ = lean_uint64_dec_eq(v_k_199_, v___x_212_);
if (v___x_213_ == 0)
{
uint64_t v___x_214_; uint8_t v___x_215_; 
v___x_214_ = 6ULL;
v___x_215_ = lean_uint64_dec_eq(v_k_199_, v___x_214_);
if (v___x_215_ == 0)
{
uint64_t v___x_216_; uint8_t v___x_217_; 
v___x_216_ = 7ULL;
v___x_217_ = lean_uint64_dec_eq(v_k_199_, v___x_216_);
if (v___x_217_ == 0)
{
uint8_t v___x_218_; 
v___x_218_ = lean_uint64_dec_eq(v_k_199_, v___x_153_);
if (v___x_218_ == 0)
{
uint64_t v___x_219_; uint8_t v___x_220_; 
v___x_219_ = 9ULL;
v___x_220_ = lean_uint64_dec_eq(v_k_199_, v___x_219_);
if (v___x_220_ == 0)
{
if (v___x_201_ == 0)
{
uint8_t v___x_221_; 
v___x_221_ = 110;
v___y_142_ = v___x_221_;
goto v___jp_141_;
}
else
{
uint8_t v___x_222_; 
v___x_222_ = 34;
v___y_142_ = v___x_222_;
goto v___jp_141_;
}
}
else
{
uint8_t v___x_223_; 
v___x_223_ = 35;
v___y_142_ = v___x_223_;
goto v___jp_141_;
}
}
else
{
uint8_t v___x_224_; 
v___x_224_ = 102;
v___y_142_ = v___x_224_;
goto v___jp_141_;
}
}
else
{
uint8_t v___x_225_; 
v___x_225_ = 116;
v___y_142_ = v___x_225_;
goto v___jp_141_;
}
}
else
{
uint8_t v___x_226_; 
v___x_226_ = 110;
v___y_142_ = v___x_226_;
goto v___jp_141_;
}
}
else
{
uint8_t v___x_227_; 
v___x_227_ = 0;
v___y_142_ = v___x_227_;
goto v___jp_141_;
}
}
else
{
uint8_t v___x_228_; 
v___x_228_ = 0;
v___y_142_ = v___x_228_;
goto v___jp_141_;
}
}
else
{
uint8_t v___x_229_; 
v___x_229_ = 125;
v___y_142_ = v___x_229_;
goto v___jp_141_;
}
}
else
{
uint8_t v___x_230_; 
v___x_230_ = 123;
v___y_142_ = v___x_230_;
goto v___jp_141_;
}
}
else
{
uint8_t v___x_231_; 
v___x_231_ = 93;
v___y_142_ = v___x_231_;
goto v___jp_141_;
}
}
else
{
uint8_t v___x_232_; 
v___x_232_ = 91;
v___y_142_ = v___x_232_;
goto v___jp_141_;
}
}
else
{
uint8_t v___x_233_; 
v___x_233_ = lean_usize_dec_lt(v___x_149_, v_remaining_120_);
if (v___x_233_ == 0)
{
goto v___jp_145_;
}
else
{
size_t v___x_234_; size_t v___x_235_; uint8_t v___x_236_; uint64_t v___x_237_; size_t v___x_238_; uint8_t v___x_239_; uint64_t v___x_240_; uint64_t v___x_241_; uint64_t v___x_242_; size_t v___x_243_; uint8_t v___x_244_; uint64_t v___x_245_; uint64_t v___x_246_; uint64_t v___x_247_; size_t v___x_248_; uint8_t v___x_249_; uint64_t v___x_250_; uint64_t v___x_251_; uint64_t v___x_252_; size_t v___x_253_; uint8_t v___x_254_; uint64_t v___x_255_; uint64_t v___x_256_; uint64_t v___x_257_; size_t v___x_258_; uint8_t v___x_259_; uint64_t v___x_260_; uint64_t v___x_261_; uint64_t v___x_262_; size_t v___x_263_; uint8_t v___x_264_; uint64_t v___x_265_; uint64_t v___x_266_; uint64_t v___x_267_; size_t v___x_268_; uint8_t v___x_269_; uint64_t v___x_270_; uint64_t v___x_271_; uint64_t v___x_272_; uint64_t v___x_273_; uint64_t v___x_274_; uint8_t v___x_275_; 
v___x_234_ = ((size_t)8ULL);
v___x_235_ = lean_usize_add(v_p_119_, v___x_234_);
v___x_236_ = lean_byte_array_uget(v_b_118_, v___x_235_);
v___x_237_ = lean_uint8_to_uint64(v___x_236_);
v___x_238_ = lean_usize_add(v___x_235_, v___x_149_);
v___x_239_ = lean_byte_array_uget(v_b_118_, v___x_238_);
v___x_240_ = lean_uint8_to_uint64(v___x_239_);
v___x_241_ = lean_uint64_shift_left(v___x_240_, v___x_153_);
v___x_242_ = lean_uint64_lor(v___x_237_, v___x_241_);
v___x_243_ = lean_usize_add(v___x_235_, v___x_156_);
v___x_244_ = lean_byte_array_uget(v_b_118_, v___x_243_);
v___x_245_ = lean_uint8_to_uint64(v___x_244_);
v___x_246_ = lean_uint64_shift_left(v___x_245_, v___x_160_);
v___x_247_ = lean_uint64_lor(v___x_242_, v___x_246_);
v___x_248_ = lean_usize_add(v___x_235_, v___x_163_);
v___x_249_ = lean_byte_array_uget(v_b_118_, v___x_248_);
v___x_250_ = lean_uint8_to_uint64(v___x_249_);
v___x_251_ = lean_uint64_shift_left(v___x_250_, v___x_167_);
v___x_252_ = lean_uint64_lor(v___x_247_, v___x_251_);
v___x_253_ = lean_usize_add(v___x_235_, v___x_170_);
v___x_254_ = lean_byte_array_uget(v_b_118_, v___x_253_);
v___x_255_ = lean_uint8_to_uint64(v___x_254_);
v___x_256_ = lean_uint64_shift_left(v___x_255_, v___x_174_);
v___x_257_ = lean_uint64_lor(v___x_252_, v___x_256_);
v___x_258_ = lean_usize_add(v___x_235_, v___x_177_);
v___x_259_ = lean_byte_array_uget(v_b_118_, v___x_258_);
v___x_260_ = lean_uint8_to_uint64(v___x_259_);
v___x_261_ = lean_uint64_shift_left(v___x_260_, v___x_181_);
v___x_262_ = lean_uint64_lor(v___x_257_, v___x_261_);
v___x_263_ = lean_usize_add(v___x_235_, v___x_184_);
v___x_264_ = lean_byte_array_uget(v_b_118_, v___x_263_);
v___x_265_ = lean_uint8_to_uint64(v___x_264_);
v___x_266_ = lean_uint64_shift_left(v___x_265_, v___x_188_);
v___x_267_ = lean_uint64_lor(v___x_262_, v___x_266_);
v___x_268_ = lean_usize_add(v___x_235_, v___x_191_);
v___x_269_ = lean_byte_array_uget(v_b_118_, v___x_268_);
v___x_270_ = lean_uint8_to_uint64(v___x_269_);
v___x_271_ = lean_uint64_shift_left(v___x_270_, v___x_195_);
v___x_272_ = lean_uint64_lor(v___x_267_, v___x_271_);
v___x_273_ = lean_uint64_land(v___x_272_, v___x_198_);
v___x_274_ = 5ULL;
v___x_275_ = lean_uint64_dec_eq(v___x_273_, v___x_274_);
if (v___x_275_ == 0)
{
goto v___jp_145_;
}
else
{
uint8_t v___x_276_; 
v___x_276_ = 107;
v___y_142_ = v___x_276_;
goto v___jp_141_;
}
}
}
}
else
{
lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; 
v___x_277_ = lean_box_uint64(v_h_121_);
v___x_278_ = lean_box_uint64(v_c_122_);
v___x_279_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_279_, 0, v___x_277_);
lean_ctor_set(v___x_279_, 1, v___x_278_);
return v___x_279_;
}
v___jp_123_:
{
size_t v___x_126_; size_t v___x_127_; size_t v___x_128_; size_t v___x_129_; 
v___x_126_ = ((size_t)8ULL);
v___x_127_ = lean_usize_add(v_p_119_, v___x_126_);
v___x_128_ = ((size_t)1ULL);
v___x_129_ = lean_usize_sub(v_remaining_120_, v___x_128_);
v_p_119_ = v___x_127_;
v_remaining_120_ = v___x_129_;
v_h_121_ = v___y_124_;
v_c_122_ = v___y_125_;
goto _start;
}
v___jp_131_:
{
uint64_t v___x_133_; uint64_t v___x_134_; uint64_t v___x_135_; uint64_t v___x_136_; uint64_t v___x_137_; uint64_t v___x_138_; 
v___x_133_ = lean_uint8_to_uint64(v___y_132_);
v___x_134_ = lean_uint64_xor(v_h_121_, v___x_133_);
v___x_135_ = 1099511628211ULL;
v___x_136_ = lean_uint64_mul(v___x_134_, v___x_135_);
v___x_137_ = 1ULL;
v___x_138_ = lean_uint64_add(v_c_122_, v___x_137_);
v___y_124_ = v___x_136_;
v___y_125_ = v___x_138_;
goto v___jp_123_;
}
v___jp_141_:
{
uint8_t v___x_143_; uint8_t v___x_144_; 
v___x_143_ = 0;
v___x_144_ = lean_uint8_dec_eq(v___y_142_, v___x_143_);
if (v___x_144_ == 0)
{
v___y_132_ = v___y_142_;
goto v___jp_131_;
}
else
{
if (v___x_140_ == 0)
{
v___y_124_ = v_h_121_;
v___y_125_ = v_c_122_;
goto v___jp_123_;
}
else
{
v___y_132_ = v___y_142_;
goto v___jp_131_;
}
}
}
v___jp_145_:
{
uint8_t v___x_146_; 
v___x_146_ = 34;
v___y_142_ = v___x_146_;
goto v___jp_141_;
}
}
}
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_foldWordLoop___boxed(lean_object* v_b_280_, lean_object* v_p_281_, lean_object* v_remaining_282_, lean_object* v_h_283_, lean_object* v_c_284_){
_start:
{
size_t v_p_boxed_285_; size_t v_remaining_boxed_286_; uint64_t v_h_boxed_287_; uint64_t v_c_boxed_288_; lean_object* v_res_289_; 
v_p_boxed_285_ = lean_unbox_usize(v_p_281_);
lean_dec(v_p_281_);
v_remaining_boxed_286_ = lean_unbox_usize(v_remaining_282_);
lean_dec(v_remaining_282_);
v_h_boxed_287_ = lean_unbox_uint64(v_h_283_);
lean_dec_ref(v_h_283_);
v_c_boxed_288_ = lean_unbox_uint64(v_c_284_);
lean_dec_ref(v_c_284_);
v_res_289_ = lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_foldWordLoop(v_b_280_, v_p_boxed_285_, v_remaining_boxed_286_, v_h_boxed_287_, v_c_boxed_288_);
lean_dec_ref(v_b_280_);
return v_res_289_;
}
}
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_summaryOfTapeWordImpl(lean_object* v_t_290_){
_start:
{
lean_object* v_buffer_291_; lean_object* v_count_292_; size_t v___x_293_; size_t v___x_294_; uint64_t v___x_295_; uint64_t v___x_296_; lean_object* v___x_297_; lean_object* v_fst_298_; lean_object* v_snd_299_; uint64_t v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; uint64_t v___x_303_; 
v_buffer_291_ = lean_ctor_get(v_t_290_, 1);
v_count_292_ = lean_ctor_get(v_t_290_, 2);
v___x_293_ = ((size_t)16ULL);
v___x_294_ = lean_usize_of_nat(v_count_292_);
v___x_295_ = 14695981039346656037ULL;
v___x_296_ = 0ULL;
v___x_297_ = lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_foldWordLoop(v_buffer_291_, v___x_293_, v___x_294_, v___x_295_, v___x_296_);
v_fst_298_ = lean_ctor_get(v___x_297_, 0);
lean_inc(v_fst_298_);
v_snd_299_ = lean_ctor_get(v___x_297_, 1);
lean_inc(v_snd_299_);
lean_dec_ref(v___x_297_);
v___x_300_ = lean_unbox_uint64(v_snd_299_);
lean_dec(v_snd_299_);
v___x_301_ = lean_uint64_to_nat(v___x_300_);
v___x_302_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_302_, 0, v___x_301_);
v___x_303_ = lean_unbox_uint64(v_fst_298_);
lean_dec(v_fst_298_);
lean_ctor_set_uint64(v___x_302_, sizeof(void*)*1, v___x_303_);
return v___x_302_;
}
}
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_summaryOfTapeWordImpl___boxed(lean_object* v_t_304_){
_start:
{
lean_object* v_res_305_; 
v_res_305_ = lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_summaryOfTapeWordImpl(v_t_304_);
lean_dec_ref(v_t_304_);
return v_res_305_;
}
}
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_foldKindLoop(lean_object* v_b_306_, size_t v_p_307_, size_t v_remaining_308_, uint64_t v_h_309_, uint64_t v_c_310_){
_start:
{
uint64_t v___y_312_; uint64_t v___y_313_; uint8_t v___y_320_; size_t v___x_327_; uint8_t v___x_328_; uint8_t v___y_330_; 
v___x_327_ = ((size_t)0ULL);
v___x_328_ = lean_usize_dec_eq(v_remaining_308_, v___x_327_);
if (v___x_328_ == 0)
{
uint8_t v___x_335_; uint64_t v___x_336_; uint64_t v___x_337_; uint64_t v_k_338_; uint64_t v___x_339_; uint8_t v___x_340_; 
v___x_335_ = lean_byte_array_uget(v_b_306_, v_p_307_);
v___x_336_ = lean_uint8_to_uint64(v___x_335_);
v___x_337_ = 15ULL;
v_k_338_ = lean_uint64_land(v___x_336_, v___x_337_);
v___x_339_ = 10ULL;
v___x_340_ = lean_uint64_dec_eq(v_k_338_, v___x_339_);
if (v___x_340_ == 0)
{
uint64_t v___x_341_; uint8_t v___x_342_; 
v___x_341_ = 0ULL;
v___x_342_ = lean_uint64_dec_eq(v_k_338_, v___x_341_);
if (v___x_342_ == 0)
{
uint64_t v___x_343_; uint8_t v___x_344_; 
v___x_343_ = 1ULL;
v___x_344_ = lean_uint64_dec_eq(v_k_338_, v___x_343_);
if (v___x_344_ == 0)
{
uint64_t v___x_345_; uint8_t v___x_346_; 
v___x_345_ = 2ULL;
v___x_346_ = lean_uint64_dec_eq(v_k_338_, v___x_345_);
if (v___x_346_ == 0)
{
uint64_t v___x_347_; uint8_t v___x_348_; 
v___x_347_ = 3ULL;
v___x_348_ = lean_uint64_dec_eq(v_k_338_, v___x_347_);
if (v___x_348_ == 0)
{
uint64_t v___x_349_; uint8_t v___x_350_; 
v___x_349_ = 4ULL;
v___x_350_ = lean_uint64_dec_eq(v_k_338_, v___x_349_);
if (v___x_350_ == 0)
{
uint64_t v___x_351_; uint8_t v___x_352_; 
v___x_351_ = 5ULL;
v___x_352_ = lean_uint64_dec_eq(v_k_338_, v___x_351_);
if (v___x_352_ == 0)
{
uint64_t v___x_353_; uint8_t v___x_354_; 
v___x_353_ = 6ULL;
v___x_354_ = lean_uint64_dec_eq(v_k_338_, v___x_353_);
if (v___x_354_ == 0)
{
uint64_t v___x_355_; uint8_t v___x_356_; 
v___x_355_ = 7ULL;
v___x_356_ = lean_uint64_dec_eq(v_k_338_, v___x_355_);
if (v___x_356_ == 0)
{
uint64_t v___x_357_; uint8_t v___x_358_; 
v___x_357_ = 8ULL;
v___x_358_ = lean_uint64_dec_eq(v_k_338_, v___x_357_);
if (v___x_358_ == 0)
{
uint64_t v___x_359_; uint8_t v___x_360_; 
v___x_359_ = 9ULL;
v___x_360_ = lean_uint64_dec_eq(v_k_338_, v___x_359_);
if (v___x_360_ == 0)
{
if (v___x_340_ == 0)
{
uint8_t v___x_361_; 
v___x_361_ = 110;
v___y_330_ = v___x_361_;
goto v___jp_329_;
}
else
{
uint8_t v___x_362_; 
v___x_362_ = 34;
v___y_330_ = v___x_362_;
goto v___jp_329_;
}
}
else
{
uint8_t v___x_363_; 
v___x_363_ = 35;
v___y_330_ = v___x_363_;
goto v___jp_329_;
}
}
else
{
uint8_t v___x_364_; 
v___x_364_ = 102;
v___y_330_ = v___x_364_;
goto v___jp_329_;
}
}
else
{
uint8_t v___x_365_; 
v___x_365_ = 116;
v___y_330_ = v___x_365_;
goto v___jp_329_;
}
}
else
{
uint8_t v___x_366_; 
v___x_366_ = 110;
v___y_330_ = v___x_366_;
goto v___jp_329_;
}
}
else
{
uint8_t v___x_367_; 
v___x_367_ = 0;
v___y_330_ = v___x_367_;
goto v___jp_329_;
}
}
else
{
uint8_t v___x_368_; 
v___x_368_ = 0;
v___y_330_ = v___x_368_;
goto v___jp_329_;
}
}
else
{
uint8_t v___x_369_; 
v___x_369_ = 125;
v___y_330_ = v___x_369_;
goto v___jp_329_;
}
}
else
{
uint8_t v___x_370_; 
v___x_370_ = 123;
v___y_330_ = v___x_370_;
goto v___jp_329_;
}
}
else
{
uint8_t v___x_371_; 
v___x_371_ = 93;
v___y_330_ = v___x_371_;
goto v___jp_329_;
}
}
else
{
uint8_t v___x_372_; 
v___x_372_ = 91;
v___y_330_ = v___x_372_;
goto v___jp_329_;
}
}
else
{
size_t v___x_373_; uint8_t v___x_374_; 
v___x_373_ = ((size_t)1ULL);
v___x_374_ = lean_usize_dec_lt(v___x_373_, v_remaining_308_);
if (v___x_374_ == 0)
{
goto v___jp_333_;
}
else
{
size_t v___x_375_; size_t v___x_376_; uint8_t v___x_377_; uint64_t v___x_378_; uint64_t v___x_379_; uint64_t v___x_380_; uint8_t v___x_381_; 
v___x_375_ = ((size_t)8ULL);
v___x_376_ = lean_usize_add(v_p_307_, v___x_375_);
v___x_377_ = lean_byte_array_uget(v_b_306_, v___x_376_);
v___x_378_ = lean_uint8_to_uint64(v___x_377_);
v___x_379_ = lean_uint64_land(v___x_378_, v___x_337_);
v___x_380_ = 5ULL;
v___x_381_ = lean_uint64_dec_eq(v___x_379_, v___x_380_);
if (v___x_381_ == 0)
{
goto v___jp_333_;
}
else
{
uint8_t v___x_382_; 
v___x_382_ = 107;
v___y_330_ = v___x_382_;
goto v___jp_329_;
}
}
}
}
else
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; 
v___x_383_ = lean_box_uint64(v_h_309_);
v___x_384_ = lean_box_uint64(v_c_310_);
v___x_385_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_385_, 0, v___x_383_);
lean_ctor_set(v___x_385_, 1, v___x_384_);
return v___x_385_;
}
v___jp_311_:
{
size_t v___x_314_; size_t v___x_315_; size_t v___x_316_; size_t v___x_317_; 
v___x_314_ = ((size_t)8ULL);
v___x_315_ = lean_usize_add(v_p_307_, v___x_314_);
v___x_316_ = ((size_t)1ULL);
v___x_317_ = lean_usize_sub(v_remaining_308_, v___x_316_);
v_p_307_ = v___x_315_;
v_remaining_308_ = v___x_317_;
v_h_309_ = v___y_312_;
v_c_310_ = v___y_313_;
goto _start;
}
v___jp_319_:
{
uint64_t v___x_321_; uint64_t v___x_322_; uint64_t v___x_323_; uint64_t v___x_324_; uint64_t v___x_325_; uint64_t v___x_326_; 
v___x_321_ = lean_uint8_to_uint64(v___y_320_);
v___x_322_ = lean_uint64_xor(v_h_309_, v___x_321_);
v___x_323_ = 1099511628211ULL;
v___x_324_ = lean_uint64_mul(v___x_322_, v___x_323_);
v___x_325_ = 1ULL;
v___x_326_ = lean_uint64_add(v_c_310_, v___x_325_);
v___y_312_ = v___x_324_;
v___y_313_ = v___x_326_;
goto v___jp_311_;
}
v___jp_329_:
{
uint8_t v___x_331_; uint8_t v___x_332_; 
v___x_331_ = 0;
v___x_332_ = lean_uint8_dec_eq(v___y_330_, v___x_331_);
if (v___x_332_ == 0)
{
v___y_320_ = v___y_330_;
goto v___jp_319_;
}
else
{
if (v___x_328_ == 0)
{
v___y_312_ = v_h_309_;
v___y_313_ = v_c_310_;
goto v___jp_311_;
}
else
{
v___y_320_ = v___y_330_;
goto v___jp_319_;
}
}
}
v___jp_333_:
{
uint8_t v___x_334_; 
v___x_334_ = 34;
v___y_330_ = v___x_334_;
goto v___jp_329_;
}
}
}
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_foldKindLoop___boxed(lean_object* v_b_386_, lean_object* v_p_387_, lean_object* v_remaining_388_, lean_object* v_h_389_, lean_object* v_c_390_){
_start:
{
size_t v_p_boxed_391_; size_t v_remaining_boxed_392_; uint64_t v_h_boxed_393_; uint64_t v_c_boxed_394_; lean_object* v_res_395_; 
v_p_boxed_391_ = lean_unbox_usize(v_p_387_);
lean_dec(v_p_387_);
v_remaining_boxed_392_ = lean_unbox_usize(v_remaining_388_);
lean_dec(v_remaining_388_);
v_h_boxed_393_ = lean_unbox_uint64(v_h_389_);
lean_dec_ref(v_h_389_);
v_c_boxed_394_ = lean_unbox_uint64(v_c_390_);
lean_dec_ref(v_c_390_);
v_res_395_ = lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_foldKindLoop(v_b_386_, v_p_boxed_391_, v_remaining_boxed_392_, v_h_boxed_393_, v_c_boxed_394_);
lean_dec_ref(v_b_386_);
return v_res_395_;
}
}
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_summaryOfTapeKindImpl(lean_object* v_t_396_){
_start:
{
lean_object* v_buffer_397_; lean_object* v_count_398_; size_t v___x_399_; size_t v___x_400_; uint64_t v___x_401_; uint64_t v___x_402_; lean_object* v___x_403_; lean_object* v_fst_404_; lean_object* v_snd_405_; uint64_t v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; uint64_t v___x_409_; 
v_buffer_397_ = lean_ctor_get(v_t_396_, 1);
v_count_398_ = lean_ctor_get(v_t_396_, 2);
v___x_399_ = ((size_t)16ULL);
v___x_400_ = lean_usize_of_nat(v_count_398_);
v___x_401_ = 14695981039346656037ULL;
v___x_402_ = 0ULL;
v___x_403_ = lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_foldKindLoop(v_buffer_397_, v___x_399_, v___x_400_, v___x_401_, v___x_402_);
v_fst_404_ = lean_ctor_get(v___x_403_, 0);
lean_inc(v_fst_404_);
v_snd_405_ = lean_ctor_get(v___x_403_, 1);
lean_inc(v_snd_405_);
lean_dec_ref(v___x_403_);
v___x_406_ = lean_unbox_uint64(v_snd_405_);
lean_dec(v_snd_405_);
v___x_407_ = lean_uint64_to_nat(v___x_406_);
v___x_408_ = lean_alloc_ctor(0, 1, 8);
lean_ctor_set(v___x_408_, 0, v___x_407_);
v___x_409_ = lean_unbox_uint64(v_fst_404_);
lean_dec(v_fst_404_);
lean_ctor_set_uint64(v___x_408_, sizeof(void*)*1, v___x_409_);
return v___x_408_;
}
}
LEAN_EXPORT lean_object* lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_summaryOfTapeKindImpl___boxed(lean_object* v_t_410_){
_start:
{
lean_object* v_res_411_; 
v_res_411_ = lp_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants_summaryOfTapeKindImpl(v_t_410_);
lean_dec_ref(v_t_410_);
return v_res_411_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_LeanLLVM_LeanLLVM_JSON_ParseNative(uint8_t builtin);
lean_object* initialize_LeanLLVM_LeanLLVM_JSON_StructuralSummary(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LeanLLVM_LeanLLVM_JSON_StructuralFoldVariants(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LeanLLVM_LeanLLVM_JSON_ParseNative(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LeanLLVM_LeanLLVM_JSON_StructuralSummary(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
