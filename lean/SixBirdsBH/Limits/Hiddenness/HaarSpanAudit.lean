import SixBirdsBH.Limits.Hiddenness.HaarPermutationSpan

/-!
# Rejecting Axiom Audit for A3.3a (`HaarTensorBalance`, `HaarFreshLabel`, `HaarPermutationSpan`)

Enumerates all `54` public declarations across the three substantive A3.3a modules.
Every `#print axioms` line must remain strictly inside
`[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` and zero custom axioms.
-/

-- Module 1: HaarTensorBalance (21 public declarations)
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.CommutesTensorPower
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.commutesTensorPower_zero
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.commutesTensorPower_add
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.commutesTensorPower_sub
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.commutesTensorPower_smul
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.commutesTensorPower_sum
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.tupleMult
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.tupleMult_le
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.Balanced
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.balanced_refl
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.balanced_symm
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.balanced_trans
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.phaseDiagUnitary
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.tensorPower_phaseDiagUnitary
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.primRoot
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.norm_primRoot
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.primRoot_pow_inj
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.commutesTensorPower_eq_zero_of_not_balanced
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.basisPermUnitary
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.tensorPower_basisPermUnitary
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.commutesTensorPower_comp_basisPerm

-- Module 2: HaarFreshLabel (15 public declarations)
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.invSqrt2C
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.invSqrt2C_ne_zero
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.invSqrt2C_star
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.invSqrt2C_mul_self
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.twoLabelHadamardMat
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.twoLabelHadamardMat_conjTranspose
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.twoLabelHadamard
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.twoLabelHadamard_support
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.tupleMult_eq_zero_iff
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.tupleMult_update_fresh
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.tensorPower_twoLabelHadamard_update
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.fresh_label_splitting
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.control_four_copy_three_one
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.control_four_copy_two_two
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.control_four_copy_all_equal

-- Module 3: HaarPermutationSpan (18 public declarations)
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.copyPermMatrix
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.copyPermMatrix_one
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.copyPermMatrix_mul
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.copyPermMatrix_conjTranspose
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.copyPermMatrix_commutesTensorPower
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.exists_basisPerm_of_injective
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.balanced_injective_exists_perm
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.copyPermMatrix_injective_eval
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.card_image_update_fresh
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.commutesTensorPower_eq_zero_of_vanishes_on_injective
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.commutesTensorPower_eq_sum_copyPerm
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.haarInvariant_toMatrix_commutesTensorPower
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.haarAverage_toMatrix_eq_sum_copyPerm
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.haarAverage_two_toMatrix_eq_sum_copyPerm
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.haarAverage_four_toMatrix_eq_sum_copyPerm
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.toMatrix_densityPower4s_one
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.haarAverage_densityPower4s_one_toMatrix_eq_sum_copyPerm
#print axioms SixBirdsBH.Limits.Hiddenness.HaarCommutant.haarAverage_density_two_toMatrix_eq_sum_copyPerm
