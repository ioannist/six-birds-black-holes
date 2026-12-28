import SixBirdsBH.Replica.Gravitational.WallArcRaw

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)

def rankNumber (i : Fin D) := min (i.val+1) (D+1-(i.val+1))
def radius (i : Fin D) := (D:ℝ)^(-5/8:ℝ) * (rankNumber i:ℝ)^(-(1/3):ℝ)

theorem rank_one (i : Fin D) : 1 ≤ (rankNumber i:ℝ) := by
  unfold rankNumber
  exact_mod_cast le_min (show 1 ≤ i.val+1 by omega)
    (show 1 ≤ D+1-(i.val+1) by omega)

theorem radius_le (i : Fin D) : radius i ≤ (D:ℝ)^(-5/8:ℝ) :=
  mul_le_of_le_one_right (by positivity)
    (Real.rpow_le_one_of_one_le_of_nonpos (rank_one i) (by norm_num))

/-- Keep the published boundary-rank factor through the same conditioning step
as ward_uniform_rank_rigidity_tail. -/
theorem ranked_tail (bey : BeyTheorem24)
    {lam : ℝ} (hlam : 0 < lam) (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n)
    (hDlim : Tendsto D atTop atTop) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let μ (n : ℕ) := bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (μ n).real {s | ∃ i,
      radius i < |s i - classicalLocation hlam i|} ≤
      2 * ((D n : ℝ)*Real.exp (-(D n : ℝ)^c)) := by
  intro q b μ
  let a := bohrRawRadius lam
  obtain ⟨c,hc,_,_,M,hM,hfin,hmin⟩ := BohrBeyEquilibrium.selected_unique_equilibrium hlam
  let V := bohrC4GlobalPotential q c
  have hreg := raw_regular hlam hc hM hfin hmin
  have hγ (d : ℕ) (i : Fin d) : classicalLocation hlam i ∈ Icc (-a) a ∧
      (BohrBeyEquilibrium.qLaw hlam : Measure ℝ).real (Iic (classicalLocation hlam i)) =
        (i.val+1:ℝ)/d := ⟨abs_le.mp (raw_locations hlam i).1,
          BohrBeyEquilibrium.qLaw_classical_rank hlam i⟩
  obtain ⟨cRig,hcRig,N₀,hN₀⟩ := bey 2 (by norm_num) V _ _ _ _ hreg _ hγ
    (1/24 : ℝ) (by norm_num)
  let σ (n : ℕ) := bohrGlobalRawLaw (D n) V
  have hz (n : ℕ) := selected_global_raw_partition (Nat.zero_lt_two.trans_le (hD n)) hlam hc
  haveI (n : ℕ) : IsProbabilityMeasure (σ n) :=
    bohr_global_raw_probability _ _ (hz n).1 (hz n).2
  haveI (n : ℕ) : IsProbabilityMeasure (μ n) :=
    (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1
  let B (n : ℕ) := bohrRawWall (D n) (-b) b
  let bad (n : ℕ) : Set (Fin (D n) → ℝ) :=
    {s | ∃ i, radius i < |s i - classicalLocation hlam i|}
  have hB (n : ℕ) : MeasurableSet (B n) := bohr_raw_wall_measurable _ _ _
  have hCond (n : ℕ) : μ n = ProbabilityTheory.cond (σ n) (B n) :=
    (bohr_global_raw_condition_on_wall (D n) V (bohrRawPotential q) (-b) b
      (bohr_c4_global_potential_properties hlam hc).2.2.1 (hz n).1 (hz n).2).symm
  have hdlim : Tendsto (fun n => (D n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hDlim
  have htail : Tendsto (fun n => (D n : ℝ)*Real.exp (-(D n : ℝ)^cRig)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using ward_rank_exponential_tail_tendsto hcRig 1 hDlim
  have hbad : ∀ᶠ n in atTop, (σ n).real (bad n) ≤ (D n : ℝ)*Real.exp (-(D n : ℝ)^cRig) := by
    filter_upwards [hDlim.eventually_ge_atTop N₀] with n hn
    let slots (i : Fin (D n)) : Set (Fin (D n) → ℝ) :=
      {s | radius i < |s i - classicalLocation hlam i|}
    have hslot (i : Fin (D n)) : (σ n).real (slots i) ≤ Real.exp (-(D n : ℝ)^cRig) := by
      have h := hN₀ (D n) hn i
      change (orderedGibbsLaw 2 V (D n)).real _ ≤ _ at h
      have hLaw : orderedGibbsLaw 2 V (D n) = σ n :=
        BohrBeyOrdered.eq22_law (Nat.zero_lt_of_lt i.isLt) V
      rw [hLaw] at h
      rw [show -(2/3:ℝ)+1/24 = -5/8 by norm_num] at h
      exact h
    have he : bad n = ⋃ i, slots i := by
      ext s
      simp [bad, slots]
    calc
      (σ n).real (bad n) = (σ n).real (⋃ i, slots i) := by rw [he]
      _ ≤ ∑ i, (σ n).real (slots i) := measureReal_iUnion_fintype_le slots
      _ ≤ ∑ _ : Fin (D n), Real.exp (-(D n : ℝ)^cRig) := Finset.sum_le_sum fun i _ => hslot i
      _ = _ := by simp
  have hmargin : 0 < b-a := sub_pos.mpr (bohr_raw_radius_lt_wall hlam).2.1
  have hsmall : Tendsto (fun n => (D n : ℝ)^(-5/8 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5/8)).comp hdlim
  have hwall : ∀ᶠ n in atTop, (B n)ᶜ ⊆ bad n := by
    filter_upwards [hsmall.eventually_lt_const hmargin] with n hn s hs
    have hnot : ¬ ∀ i, s i ∈ Icc (-b) b := hs
    obtain ⟨i,hi⟩ := not_forall.mp hnot
    have hab : b < |s i| := lt_of_not_ge (fun h => hi (abs_le.mp h))
    have ht : |s i| ≤ |s i-classicalLocation hlam i| + |classicalLocation hlam i| := by
      simpa only [sub_add_cancel] using abs_add_le (s i-classicalLocation hlam i)
        (classicalLocation hlam i)
    exact ⟨i,(radius_le i).trans_lt (by linarith [(raw_locations hlam i).1])⟩
  refine ⟨cRig,hcRig,?_⟩
  filter_upwards [hbad,hwall,htail.eventually_le_const (by norm_num : (0 : ℝ)<1/2)] with n hn hw ht
  have hhalf : (1/2 : ℝ) ≤ (σ n).real (B n) := by
    have hsum := probReal_add_probReal_compl (μ := σ n) (hB n)
    have hle := (measureReal_mono (μ := σ n) hw).trans (hn.trans ht)
    linarith
  have hinv : ((σ n).real (B n))⁻¹ ≤ 2 := by
    apply (inv_le_comm₀ (by linarith : 0 < (σ n).real (B n)) (by norm_num : (0 : ℝ) < 2)).mpr
    norm_num
    exact hhalf
  change (μ n).real (bad n) ≤ _
  rw [hCond, Measure.real,
    ProbabilityTheory.cond_apply (hB n), ENNReal.toReal_mul, ENNReal.toReal_inv]
  exact mul_le_mul hinv ((measureReal_mono (μ := σ n) inter_subset_right).trans hn)
    measureReal_nonneg (by norm_num)

#print axioms rankNumber
#print axioms radius
#print axioms rank_one
#print axioms radius_le
#print axioms ranked_tail
end SixBirdsBH.Replica.Gravitational.WallInverse
