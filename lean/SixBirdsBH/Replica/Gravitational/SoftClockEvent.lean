import SixBirdsBH.Replica.Gravitational.SoftClockTail

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

variable {W : Type*} [MeasurableSpace W] {D : ℕ} (μ : Measure W) [IsProbabilityMeasure μ]

def probabilityFloor (D : ℕ) :=
  ENNReal.ofReal (1-2/(D:ℝ) - ((D:ℝ)-1)/(D:ℝ)^2)

theorem simultaneous (hD : 0 < D) (A : Set W) (ha : MeasurableSet A)
    (hp : ENNReal.ofReal (1 - 1/(D:ℝ)) ≤ μ A)
    (B : W → Coupling D) (hB : ∀ i j, Measurable fun w => B w i j)
    (i : Fin D) {M : ℝ} (ht : Tail μ B M) :
    ∃ G : Set (W × ℝ), MeasurableSet G ∧ probabilityFloor D ≤ (μ.prod softBohrUniform) G ∧
      ∀ p ∈ G, p.1 ∈ A ∧ p.2 ∈ Icc (1:ℝ) 2 ∧
        ‖B p.1‖ ≤ M*Real.sqrt (D:ℝ) ∧
        ∀ j, j ≠ i → softBohrSmallBallRadius D ≤ ‖softBohrCoupling (B p.1) p.2 i j‖ := by
  letI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  let ν := μ.prod softBohrUniform
  let N := {w | M * Real.sqrt (D:ℝ) < ‖B w‖}
  let E := A ×ˢ Icc (1:ℝ) 2
  let H := softBohrBadCoupling B i
  have hm : MeasurableSet H := by
    have hh : H = ⋃ j : {j : Fin D // j ≠ i},
        {p : W × ℝ | ‖softBohrCoupling (B p.1) p.2 i j.val‖ < softBohrSmallBallRadius D} := by
      ext p
      simp [H,softBohrBadCoupling]
    rw [hh]
    refine MeasurableSet.iUnion fun j => ?_
    simp only [softBohrCoupling,if_neg (Ne.symm j.property)]
    exact measurableSet_lt (((hB i j.val).comp measurable_fst).add
      (Complex.measurable_ofReal.comp (measurable_const.mul measurable_snd))).norm measurable_const
  have hn : MeasurableSet N := measurableSet_lt measurable_const (measured_norm B hB)
  have he : MeasurableSet E := ha.prod measurableSet_Icc
  let bad := Eᶜ ∪ (N ×ˢ (univ : Set ℝ)) ∪ H
  have hb : MeasurableSet bad := (he.compl.union (hn.prod MeasurableSet.univ)).union hm
  refine ⟨badᶜ,hb.compl,?_,?_⟩
  · have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
    have h1 : 0 ≤ (1:ℝ)/D := by positivity
    have h2 : 0 ≤ ((D:ℝ)-1)/(D:ℝ)^2 := div_nonneg (sub_nonneg.mpr hd) (sq_nonneg _)
    have hE : ν Eᶜ ≤ ENNReal.ofReal (1/(D:ℝ)) := by
      have hu : softBohrUniform (Icc (1:ℝ) 2) = 1 := by
        norm_num [softBohrUniform,Measure.restrict_apply,Real.volume_Icc]
      rw [measure_compl he (measure_ne_top _ _), measure_univ]
      unfold E ν
      rw [Measure.prod_prod,hu,mul_one,tsub_le_iff_right]
      rw [ENNReal.ofReal_sub 1 h1,ENNReal.ofReal_one] at hp
      exact tsub_le_iff_left.mp hp
    have hN : ν (N ×ˢ (univ : Set ℝ)) ≤ ENNReal.ofReal (1/(D:ℝ)) := by
      rw [show ν = μ.prod softBohrUniform from rfl, Measure.prod_prod,measure_univ,mul_one]
      exact ht
    rw [measure_compl hb (measure_ne_top _ _),measure_univ,probabilityFloor,
      ENNReal.ofReal_sub _ h2,ENNReal.ofReal_sub _ (by positivity),ENNReal.ofReal_one,
      tsub_tsub]
    apply tsub_le_tsub_left
    have hH := soft_bohr_joint_ground_small_ball μ hD B i (hB i)
    rw [show (2:ℝ)/D = 1/D + 1/D by ring, ENNReal.ofReal_add h1 h1]
    exact (measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add hE hN)) hH)
  · intro p h
    change p ∉ bad at h
    have he' : p ∈ E := Classical.byContradiction fun hp => h (.inl (.inl hp))
    exact ⟨he'.1,he'.2, le_of_not_gt fun hv => h (.inl (.inr ⟨hv,mem_univ _⟩)),
      fun j hj => le_of_not_gt fun hv => h (.inr ⟨j,hj,hv⟩)⟩

#print axioms simultaneous
end SixBirdsBH.Replica.Gravitational.SoftClock
