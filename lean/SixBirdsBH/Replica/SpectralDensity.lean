import SixBirdsBH.Replica.SpectralMass
import SixBirdsQGGR.Entropy.VonNeumann
import Mathlib.Analysis.Convex.Jensen

/-! Connect the finite spectral readouts to the actual matrix trace and
von Neumann entropy, including the finite entropy ceiling on the retained
and outside weights of a chosen projection. -/
noncomputable section
open Matrix Finset Real SixBirdsQGGR
open scoped BigOperators Matrix MatrixOrder ComplexOrder

namespace SixBirdsBH.Replica

variable {I : Type*} [Fintype I] [DecidableEq I]

def spectralDensityEigenvalues (ρ : Density I) : I → ℝ :=
  ρ.positive.isHermitian.eigenvalues

theorem spectral_density_power_trace (ρ : Density I) (k : ℕ) :
    spectralPowerSum (spectralDensityEigenvalues ρ) k = (Matrix.trace (ρ.matrix^k)).re := by
  let e := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) ρ.positive.isHermitian.eigenvectorUnitary
  let d : I → ℂ := Complex.ofReal ∘ spectralDensityEigenvalues ρ
  have h : ρ.matrix = e (diagonal d) := ρ.positive.isHermitian.spectral_theorem
  rw [h, ← map_pow]
  change _ = (Matrix.trace (e ((diagonal d)^k))).re
  unfold e
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp [d, spectralPowerSum, Complex.re_sum, ← Complex.ofReal_pow]

theorem spectral_density_entropy (ρ : Density I) :
    spectralOrdinaryEntropy (spectralDensityEigenvalues ρ) = vonNeumannEntropy ρ.matrix := by
  rw [vonNeumannEntropy_hermitian ρ.matrix ρ.positive.isHermitian]
  simp [spectralOrdinaryEntropy, spectralDensityEigenvalues, Finset.sum_neg_distrib]

/-- A substochastic block of mass `m` has entropy at most
`-m log m + m log card`, with the same formula also covering zero mass. -/
theorem spectral_entropy_block (p : I → ℝ) (s : Finset I) (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, Real.negMulLog (p i)) ≤
      Real.negMulLog (∑ i ∈ s, p i) + (∑ i ∈ s, p i) * Real.log (s.card : ℝ) := by
  by_cases h : s.Nonempty
  · let c : ℝ := s.card
    let m : ℝ := ∑ i ∈ s, p i
    have hc : 0 < c := by change 0 < (s.card : ℝ); exact_mod_cast h.card_pos
    have hw : (∑ _i ∈ s, c⁻¹) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hc.ne'
    have hJ := Real.strictConcaveOn_negMulLog.concaveOn.le_map_sum
      (w := fun _ : I => c⁻¹) (p := p) (t := s) (fun _ _ => inv_nonneg.mpr hc.le) hw hp
    simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
    change c⁻¹ * (∑ i ∈ s, Real.negMulLog (p i)) ≤ Real.negMulLog (c⁻¹*m) at hJ
    have hJ' := mul_le_mul_of_nonneg_left hJ hc.le
    have hlog : Real.negMulLog c⁻¹ = c⁻¹ * Real.log c := by
      rw [Real.negMulLog, Real.log_inv, neg_mul_neg]
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, Real.negMulLog_mul, hlog] at hJ'
    change (∑ i ∈ s, Real.negMulLog (p i)) ≤ Real.negMulLog m + m * Real.log c
    refine hJ'.trans_eq ?_
    field_simp [hc.ne']
    ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

/-- A stochastic change of basis cannot decrease the diagonal entropy
when its transition matrix has both unit row and unit column sums. -/
theorem spectral_stochastic_entropy (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (w : I → I → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hrow : ∀ i, ∑ j, w i j = 1) (hcol : ∀ j, ∑ i, w i j = 1) :
    spectralOrdinaryEntropy p ≤ spectralOrdinaryEntropy (fun i => ∑ j, w i j*p j) := by
  have hJ (i : I) := Real.strictConcaveOn_negMulLog.concaveOn.le_map_sum
    (w := w i) (p := p) (t := Finset.univ) (fun j _ => hw i j) (hrow i) (fun j _ => hp j)
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hJ i)
  simp only [smul_eq_mul] at h
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.sum_mul, hcol, one_mul] at h
  simpa only [Real.negMulLog, neg_mul, spectralOrdinaryEntropy] using h

#print axioms spectral_density_power_trace
#print axioms spectral_density_entropy
#print axioms spectral_entropy_block
#print axioms spectral_stochastic_entropy

set_option maxHeartbeats 1000000 in
/-- The diagonal of an actual density in the chosen orthonormal chart has
entropy at least its intrinsic finite von Neumann entropy. -/
theorem spectral_diagonal_entropy_bound (ρ : Density I) :
    vonNeumannEntropy ρ.matrix ≤ spectralOrdinaryEntropy (fun i => (ρ.matrix i i).re) := by
  let U := ρ.positive.isHermitian.eigenvectorUnitary
  let p := spectralDensityEigenvalues ρ
  let w (i j : I) := Complex.normSq (U.val i j)
  have hr : U.val * U.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.property
  have hc : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
  have hrow (i : I) : ∑ j, w i j = 1 := by
    have h := congrArg (fun M : Matrix I I ℂ => M i i) hr
    change (U.val * U.valᴴ) i i = (1 : Matrix I I ℂ) i i at h
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [Matrix.conjTranspose_apply] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    simpa only [w, ← Complex.mul_conj] using h
  have hcol (j : I) : ∑ i, w i j = 1 := by
    have h := congrArg (fun M : Matrix I I ℂ => M j j) hc
    change (U.valᴴ * U.val) j j = (1 : Matrix I I ℂ) j j at h
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [Matrix.conjTranspose_apply] at h
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_one]
    simpa only [w, Complex.normSq_eq_conj_mul_self] using h
  have hdiag (i : I) : (ρ.matrix i i).re = ∑ j, w i j * p j := by
    have h : ρ.matrix = U.val * diagonal (fun j => (p j : ℂ)) * U.valᴴ :=
      ρ.positive.isHermitian.spectral_theorem
    rw [h, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, mul_right_comm]
    change (U.val i j * (starRingEnd ℂ) (U.val i j) * (p j : ℂ)).re = w i j * p j
    rw [Complex.mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← spectral_density_entropy ρ]
  simp_rw [hdiag]
  exact spectral_stochastic_entropy p (fun i => (density_eigenvalues_mem_unit ρ i).1) w
    (fun _ _ => Complex.normSq_nonneg _) hrow hcol

#print axioms spectral_diagonal_entropy_bound

private theorem spectral_log_card_mono (a b : ℕ) (hb : 1 ≤ b) (h : a ≤ b) :
    Real.log (a : ℝ) ≤ Real.log (b : ℝ) := by
  by_cases ha : a = 0
  · subst a
    rw [Nat.cast_zero, Real.log_zero]
    exact Real.log_nonneg (by exact_mod_cast hb)
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast h)

/-- Positive outside mass is charged against the full dimension only
on the outside part. The head costs the logarithm of its support size. -/
theorem spectral_entropy_partition_ceiling [Nonempty I] (p : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (htrace : ∑ i, p i = 1) (s : Finset I) (R : ℕ)
    (hR : 1 ≤ R) (hs : s.card ≤ R) :
    spectralOrdinaryEntropy p ≤ Real.log (R : ℝ) + Real.log 2 +
      (∑ i ∈ sᶜ, p i) * Real.log (Fintype.card I : ℝ) := by
  let m := ∑ i ∈ s, p i
  let δ := ∑ i ∈ sᶜ, p i
  have hmδ : m+δ=1 := (Finset.sum_add_sum_compl s p).trans htrace
  have hm : 0 ≤ m := Finset.sum_nonneg fun i _ => hp i
  have hδ : 0 ≤ δ := Finset.sum_nonneg fun i _ => hp i
  have hbinary : Real.negMulLog m + Real.negMulLog δ ≤ Real.log 2 := by
    let b (i : Fin 2) := if i=0 then m else δ
    have h := spectral_entropy_block b Finset.univ (fun i _ => by
      dsimp [b]; split_ifs; exact hm; exact hδ)
    simpa [b, Fin.sum_univ_two, hmδ] using h
  have hhead : m*Real.log (s.card : ℝ) ≤ Real.log (R : ℝ) :=
    (mul_le_mul_of_nonneg_left (spectral_log_card_mono s.card R hR hs) hm).trans
      (mul_le_of_le_one_left (Real.log_nonneg (by exact_mod_cast hR)) (by linarith))
  have ht : sᶜ.card ≤ Fintype.card I := Finset.card_le_univ _
  have htail : δ * Real.log (sᶜ.card : ℝ) ≤ δ * Real.log (Fintype.card I : ℝ) :=
    mul_le_mul_of_nonneg_left (spectral_log_card_mono _ _ Fintype.card_pos ht) hδ
  have h₀ := spectral_entropy_block p s (fun i _ => hp i)
  have h₁ := spectral_entropy_block p sᶜ (fun i _ => hp i)
  have hsum : spectralOrdinaryEntropy p =
      (∑ i ∈ s, Real.negMulLog (p i)) + ∑ i ∈ sᶜ, Real.negMulLog (p i) := by
    rw [Finset.sum_add_sum_compl]
    simp only [spectralOrdinaryEntropy, Real.negMulLog, neg_mul]
  rw [hsum]
  change _ ≤ Real.log (R : ℝ) + Real.log 2 + δ * Real.log (Fintype.card I : ℝ)
  change _ ≤ Real.negMulLog m + m * Real.log (s.card : ℝ) at h₀
  change _ ≤ Real.negMulLog δ + δ * Real.log (sᶜ.card : ℝ) at h₁
  linarith

/-- The projection onto a specified coordinate subspace gives an upper
entropy bound from the actual outside diagonal mass. -/
theorem spectral_density_projection_ceiling [Nonempty I] (ρ : Density I) (s : Finset I) (R : ℕ)
    (hR : 1 ≤ R) (hs : s.card ≤ R) :
    vonNeumannEntropy ρ.matrix ≤ Real.log (R : ℝ) + Real.log 2 +
      (∑ i ∈ sᶜ, (ρ.matrix i i).re) * Real.log (Fintype.card I : ℝ) := by
  refine (spectral_diagonal_entropy_bound ρ).trans
    (spectral_entropy_partition_ceiling _ ?_ ?_ s R hR hs)
  · intro i
    have h : 0 ≤ ρ.matrix i i := ρ.positive.diag_nonneg
    exact h.1
  · simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.one_re]
      using congrArg Complex.re ρ.trace_one

#print axioms spectral_entropy_partition_ceiling
#print axioms spectral_density_projection_ceiling

end SixBirdsBH.Replica
