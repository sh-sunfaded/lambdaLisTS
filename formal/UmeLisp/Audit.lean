import UmeLisp.Typing.Examples
import UmeLisp.Safety.Soundness
import UmeLisp.Exhaustive.Sound
import UmeLisp.Props.Decimal
import UmeLisp.Effects.Host
import UmeLisp.Props.TailCall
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
#print axioms UmeLisp.Decimal.roundHalfAway_eq
#print axioms UmeLisp.Decimal.roundHalfAway_nearest
#print axioms UmeLisp.Decimal.roundHalfAway_tie
#print axioms UmeLisp.Decimal.roundHalfAway_exact
#print axioms UmeLisp.Decimal.roundHalfAway_mono
#print axioms UmeLisp.Decimal.add_spec
#print axioms UmeLisp.Decimal.sub_spec
#print axioms UmeLisp.Decimal.mul_inRange
#print axioms UmeLisp.Decimal.div_inRange
#print axioms UmeLisp.Decimal.div_divZero_iff
#print axioms UmeLisp.Decimal.mul_comm'
#print axioms UmeLisp.Decimal.mul_one'
#print axioms UmeLisp.Decimal.div_one'
#print axioms UmeLisp.Decimal.mul_neg_left
#print axioms UmeLisp.Decimal.mul_neg_right
#print axioms UmeLisp.Decimal.div_neg_left
#print axioms UmeLisp.Decimal.intermediate_exceeds_i128
#print axioms UmeLisp.pure_no_effect
#print axioms UmeLisp.effect_leak
#print axioms UmeLisp.apply_hostFn
#print axioms UmeLisp.effectCall_eval
#print axioms UmeLisp.do_err_short
#print axioms UmeLisp.do_ok_bind
#print axioms UmeLisp.TailCall.loop_body
#print axioms UmeLisp.TailCall.loop_constant_depth
#print axioms UmeLisp.TailCall.deep_ok
#print axioms UmeLisp.TailCall.deep_exceeded
#print axioms UmeLisp.TailCall.deep_threshold
#print axioms UmeLisp.TailCall.loop_million
