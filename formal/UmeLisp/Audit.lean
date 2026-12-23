import UmeLisp.Typing.Examples
import UmeLisp.Safety.Soundness
import UmeLisp.Exhaustive.Sound
/-! 主な定理が依存する公理の確認（propext / Classical.choice / Quot.sound 以外が出ないこと）。 -/
#print axioms UmeLisp.not_sub_option_num_num
#print axioms UmeLisp.not_sub_str_lit
#print axioms UmeLisp.not_sub_fn_num_option
#print axioms UmeLisp.sub_fn_option_num
#print axioms UmeLisp.fact_typed
#print axioms UmeLisp.p5_arm_rejected
#print axioms UmeLisp.Sub.trans
#print axioms UmeLisp.canon
#print axioms UmeLisp.refutes_sound
#print axioms UmeLisp.patTy_sound
#print axioms UmeLisp.type_safety
#print axioms UmeLisp.progress
#print axioms UmeLisp.preservation
#print axioms UmeLisp.covered_sound
#print axioms UmeLisp.covered_exhaustive
#print axioms UmeLisp.checkExhaustive_sound
