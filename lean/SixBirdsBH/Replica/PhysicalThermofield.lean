import SixBirdsBH.Replica.PhysicalCycles
import SixBirdsBH.Replica.SpectralDensity
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! The physical two-bank vectorized thermal amplitude and its reduced
density use the same Gibbs normalization at each retained draw. -/
noncomputable section
open Matrix Finset NormedSpace SixBirdsQGGR
open scoped BigOperators Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica

variable {A B : Type*} [Fintype A] [Fintype B]

def physicalTFDNormSq (K : Matrix (A × B) (A × B) ℂ) : ℝ :=
  ∑ u, ∑ v, Complex.normSq (K u v)

def physicalVectorizedCut (K : Matrix (A × B) (A × B) ℂ) : Matrix (A × A) (B × B) ℂ :=
  fun u v => K (u.1,v.1) (u.2,v.2)

omit [Fintype A] in
private theorem physical_gram_cut (K : Matrix (A × B) (A × B) ℂ) :
    physicalTFDGram K = physicalVectorizedCut K * (physicalVectorizedCut K)ᴴ := by
  ext i j
  simp only [physicalTFDGram, Matrix.mul_apply, Matrix.conjTranspose_apply, physicalVectorizedCut]

private def physical_thermal_pair_chart (A B : Type*) :
    ((A × A) × (B × B)) ≃ ((A × B) × (A × B)) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem physical_tfd_gram_trace (K : Matrix (A × B) (A × B) ℂ) :
    (physicalTFDGram K).trace = (physicalTFDNormSq K : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, physicalTFDGram, physicalTFDNormSq,
    Complex.ofReal_sum, ← Complex.mul_conj]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← (physical_thermal_pair_chart A B).sum_comp]
  rfl

theorem physical_tfd_gibbs_norm (K : Matrix (A × B) (A × B) ℂ) :
    (K * Kᴴ).trace = (physicalTFDNormSq K : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    physicalTFDNormSq, Complex.ofReal_sum, ← Complex.mul_conj]
  rfl

variable [DecidableEq A] [DecidableEq B]

/-- Trace-one reduced density of the same physically normalized vector. -/
def physicalTFDReducedDensity (K : Matrix (A × B) (A × B) ℂ) (hK : 0 < physicalTFDNormSq K) :
    Density (A × A) where
  matrix := (physicalTFDNormSq K)⁻¹ • physicalTFDGram K
  positive := by
    rw [physical_gram_cut]
    exact (Matrix.posSemidef_self_mul_conjTranspose (physicalVectorizedCut K)).smul (inv_nonneg.mpr hK.le)
  trace_one := by
    rw [Matrix.trace_smul, physical_tfd_gram_trace, Complex.real_smul, Complex.ofReal_inv, inv_mul_cancel₀]
    exact Complex.ofReal_ne_zero.mpr hK.ne'

def physicalThermalAmplitude (H : Matrix (A × B) (A × B) ℂ) (β t : ℝ) :
    Matrix (A × B) (A × B) ℂ :=
  exp ((Complex.ofReal (-β/2) - Complex.I * (t : ℂ)) • H)

/-- The imaginary-time and real-time factors commute because they use
the same Hamiltonian. Right evolution leaves the squared vector norm
equal to the original interacting Gibbs trace. -/
theorem physical_thermal_amplitude_gibbs (H : Matrix (A × B) (A × B) ℂ) (hH : H.IsHermitian)
    (β t : ℝ) :
    (physicalTFDNormSq (physicalThermalAmplitude H β t) : ℂ) =
      (exp ((Complex.ofReal (-β)) • H)).trace := by
  letI : NormedAlgebra ℚ (Matrix (A × B) (A × B) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let z := Complex.ofReal (-β/2) - Complex.I * (t : ℂ)
  have hz : z + star z = Complex.ofReal (-β) := by
    simp [z]
  have hcomm : Commute (z • H) (star z • H) := by
    show (z • H) * (star z • H) = (star z • H) * (z • H)
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [mul_comm z]
  rw [← physical_tfd_gibbs_norm]
  change (exp (z • H) * (exp (z • H))ᴴ).trace = _
  change (exp (z • H) * star (exp (z • H))).trace = _
  rw [NormedSpace.star_exp, star_smul, (show star H = H from hH), ← NormedSpace.exp_add_of_commute hcomm,
    ← add_smul, hz]

private theorem physical_gibbs_eigenvalue_sum (H : Matrix (A × B) (A × B) ℂ)
    (hH : H.IsHermitian) (β : ℝ) :
    (exp ((Complex.ofReal (-β)) • H)).trace =
      ∑ i, Complex.ofReal (Real.exp (-β * hH.eigenvalues i)) := by
  let e := Unitary.conjStarAlgAut ℂ (Matrix (A × B) (A × B) ℂ) hH.eigenvectorUnitary
  let d : A × B → ℂ := fun i => Complex.ofReal (hH.eigenvalues i)
  letI : NormedAlgebra ℚ (Matrix (A × B) (A × B) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h : H = e (diagonal d) := hH.spectral_theorem
  have hc : Continuous e := by
    change Continuous (fun X => e X)
    unfold e
    simp only [Unitary.conjStarAlgAut_apply]
    fun_prop
  conv_lhs => rw [h]
  rw [← map_smul e, ← NormedSpace.map_exp e hc, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  unfold e
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    Matrix.trace_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.coe_exp]
  change exp ((Complex.ofReal (-β)) * Complex.ofReal (hH.eigenvalues i)) = _
  rw [← Complex.ofReal_mul, ← NormedSpace.ofReal_exp_ℝ_ℝ, ← Real.exp_eq_exp_ℝ]

/-- Every traceless finite source has normalized Gibbs trace at least one.
The comparison uses the interacting Hamiltonian for the chosen draw. -/
theorem physical_thermal_normalization_ge_dimension (H : Matrix (A × B) (A × B) ℂ)
    (hH : H.IsHermitian) (htr : H.trace = 0) (β t : ℝ) :
    (Fintype.card (A × B) : ℝ) ≤ physicalTFDNormSq (physicalThermalAmplitude H β t) := by
  have hz : (physicalTFDNormSq (physicalThermalAmplitude H β t) : ℂ) =
      ∑ i, Complex.ofReal (Real.exp (-β * hH.eigenvalues i)) :=
    (physical_thermal_amplitude_gibbs H hH β t).trans (physical_gibbs_eigenvalue_sum H hH β)
  have hz' := congrArg Complex.re hz
  simp only [Complex.ofReal_re, Complex.re_sum] at hz'
  have ht := congrArg Complex.re (htr.symm.trans hH.trace_eq_sum_eigenvalues)
  change (0 : ℂ).re = (∑ i, Complex.ofReal (hH.eigenvalues i)).re at ht
  simp only [Complex.zero_re, Complex.re_sum, Complex.ofReal_re] at ht
  rw [hz']
  calc
    (Fintype.card (A × B) : ℝ) = ∑ i, (1 + (-β) * hH.eigenvalues i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ht, mul_zero, add_zero]
      simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by linarith [Real.add_one_le_exp (-β * hH.eigenvalues i)]

def physicalThermalDensity [Nonempty A] [Nonempty B] (H : Matrix (A × B) (A × B) ℂ)
    (hH : H.IsHermitian) (htr : H.trace = 0) (β t : ℝ) : Density (A × A) :=
  physicalTFDReducedDensity (physicalThermalAmplitude H β t)
    ((by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card (A × B)).trans_le
      (physical_thermal_normalization_ge_dimension H hH htr β t))

/-- The fold and the density use the actual interacting Gibbs trace. -/
theorem physical_thermal_density_fold [Nonempty A] [Nonempty B] (H : Matrix (A × B) (A × B) ℂ)
    (hH : H.IsHermitian) (htr : H.trace = 0) (β t : ℝ) (n : ℕ) :
    (((physicalThermalDensity H hH htr β t).matrix)^(n+1)).trace =
      ((exp ((Complex.ofReal (-β)) • H)).trace⁻¹)^(n+1) *
        (physicalReplicaTensor (n+1) (physicalThermalAmplitude H β t) *
          (physicalReplicaTensor (n+1) (physicalThermalAmplitude H β t))ᴴ.submatrix
            (physicalPartialCycle A B (n+1)) (physicalPartialCycle A B (n+1))).trace := by
  rw [← physical_thermal_amplitude_gibbs H hH β t]
  simp only [physicalThermalDensity, physicalTFDReducedDensity, ← Complex.ofReal_inv]
  simpa only [Complex.real_smul, ← Complex.ofReal_inv] using
    physical_tfd_replica_fold (physicalThermalAmplitude H β t)
      ((physicalTFDNormSq (physicalThermalAmplitude H β t)) : ℂ) n

#print axioms physical_tfd_gram_trace
#print axioms physicalTFDReducedDensity
#print axioms physical_thermal_amplitude_gibbs
#print axioms physical_thermal_normalization_ge_dimension
#print axioms physical_thermal_density_fold

omit [DecidableEq A] [DecidableEq B] in
private theorem physical_tfd_coordinate_mass (K : Matrix (A × B) (A × B) ℂ)
    (hK : 0 < physicalTFDNormSq K) (u : A × A) :
    ((physicalTFDReducedDensity K hK).matrix u u).re = (physicalTFDNormSq K)⁻¹ *
      ∑ v : B × B, Complex.normSq (physicalVectorizedCut K u v) := by
  simp only [physicalTFDReducedDensity, Matrix.smul_apply, Complex.real_smul, physicalTFDGram,
    Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re,
    physicalVectorizedCut]

omit [DecidableEq A] [DecidableEq B] in
private theorem physical_tfd_cut_normSq (K : Matrix (A × B) (A × B) ℂ) :
    (∑ u : A × A, ∑ v : B × B, Complex.normSq (physicalVectorizedCut K u v)) = physicalTFDNormSq K := by
  unfold physicalTFDNormSq
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type',
    ← (physical_thermal_pair_chart A B).sum_comp]
  rfl

omit [DecidableEq B] in
/-- The same normalization divides the true and approximating
amplitudes. The true outside probability is bounded by the squared
unnormalized approximation error divided by that normalization. -/
theorem physical_tfd_supported_approximation_entropy [Nonempty A]
    (K P : Matrix (A × B) (A × B) ℂ) (hK : 0 < physicalTFDNormSq K)
    (s : Finset (A × A)) (R : ℕ) (hR : 1 ≤ R) (hs : s.card ≤ R)
    (hP : ∀ u ∉ s, ∀ v : B × B, physicalVectorizedCut P u v = 0) :
    vonNeumannEntropy (physicalTFDReducedDensity K hK).matrix ≤ Real.log (R : ℝ) + Real.log 2 +
      (physicalTFDNormSq (K-P)/physicalTFDNormSq K) * Real.log (Fintype.card (A × A) : ℝ) := by
  have ho : (∑ u ∈ sᶜ, ((physicalTFDReducedDensity K hK).matrix u u).re) ≤
      physicalTFDNormSq (K-P)/physicalTFDNormSq K := by
    simp_rw [physical_tfd_coordinate_mass]
    rw [← Finset.mul_sum, div_eq_inv_mul, ← physical_tfd_cut_normSq (K-P)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hK.le)
    have he (u : A × A) (hu : u ∈ sᶜ) :
        (∑ v : B × B, Complex.normSq (physicalVectorizedCut K u v)) =
          ∑ v : B × B, Complex.normSq (physicalVectorizedCut (K-P) u v) := by
      apply Finset.sum_congr rfl
      intro v _
      have hv := hP u (Finset.mem_compl.mp hu) v
      change physicalVectorizedCut P u v = 0 at hv
      change _ = Complex.normSq (physicalVectorizedCut K u v - physicalVectorizedCut P u v)
      rw [hv, sub_zero]
    calc
      _ = ∑ u ∈ sᶜ, ∑ v : B × B, Complex.normSq (physicalVectorizedCut (K-P) u v) :=
        Finset.sum_congr rfl he
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun u _ _ =>
        Finset.sum_nonneg fun v _ => Complex.normSq_nonneg _)
  have hcard : (1 : ℝ) ≤ Fintype.card (A × A) := by exact_mod_cast Fintype.card_pos
  exact (spectral_density_projection_ceiling (physicalTFDReducedDensity K hK) s R hR hs).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right ho (Real.log_nonneg hcard)))

#print axioms physical_tfd_supported_approximation_entropy

private def physicalCutChart (U : Matrix (A × A) (A × A) ℂ)
    (K : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun i j => (U * physicalVectorizedCut K) (i.1,j.1) (i.2,j.2)

private theorem physical_chart_cut (U : Matrix (A × A) (A × A) ℂ)
    (K : Matrix (A × B) (A × B) ℂ) :
    physicalVectorizedCut (physicalCutChart U K) = U * physicalVectorizedCut K := rfl

private theorem physical_chart_sub (U : Matrix (A × A) (A × A) ℂ)
    (K P : Matrix (A × B) (A × B) ℂ) :
    physicalCutChart U K - physicalCutChart U P = physicalCutChart U (K-P) := by
  have h : physicalVectorizedCut (K-P) = physicalVectorizedCut K - physicalVectorizedCut P := rfl
  have hp := Matrix.mul_sub U (physicalVectorizedCut K) (physicalVectorizedCut P)
  ext i j
  exact (congrArg (fun M : Matrix (A × A) (B × B) ℂ => M (i.1,j.1) (i.2,j.2))
    (h ▸ hp)).symm

private theorem physical_chart_gram (U : Matrix (A × A) (A × A) ℂ)
    (K : Matrix (A × B) (A × B) ℂ) :
    physicalTFDGram (physicalCutChart U K) = U * physicalTFDGram K * Uᴴ := by
  rw [physical_gram_cut, physical_gram_cut, physical_chart_cut, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem physical_chart_norm (U : Matrix (A × A) (A × A) ℂ)
    (hU : Uᴴ * U = 1) (K : Matrix (A × B) (A × B) ℂ) :
    physicalTFDNormSq (physicalCutChart U K) = physicalTFDNormSq K := by
  apply Complex.ofReal_injective
  rw [← physical_tfd_gram_trace, ← physical_tfd_gram_trace, physical_chart_gram,
    Matrix.trace_mul_cycle, hU, one_mul]

set_option maxHeartbeats 1400000 in
/-- Rotate the true and approximating amplitudes together into an
orthonormal eigenbasis of the approximant's left Gram matrix. Only its
actual rank is needed to pay for the inside block. -/
theorem physical_tfd_rank_approximation_entropy [Nonempty A] (K P : Matrix (A × B) (A × B) ℂ)
    (hK : 0 < physicalTFDNormSq K) (R : ℕ) (hR : 1 ≤ R)
    (hRank : (physicalVectorizedCut P).rank ≤ R) :
    vonNeumannEntropy (physicalTFDReducedDensity K hK).matrix ≤ Real.log (R : ℝ) + Real.log 2 +
      (physicalTFDNormSq (K-P)/physicalTFDNormSq K) * Real.log (Fintype.card (A × A) : ℝ) := by
  classical
  let G := physicalTFDGram P
  have hG : G.IsHermitian := by
    change (physicalTFDGram P).IsHermitian
    rw [physical_gram_cut]
    exact (Matrix.posSemidef_self_mul_conjTranspose _).isHermitian
  let V := hG.eigenvectorUnitary
  let U : Matrix (A × A) (A × A) ℂ := (↑V : Matrix (A × A) (A × A) ℂ)ᴴ
  have hU : Uᴴ * U = 1 := by
    change (↑V : Matrix (A × A) (A × A) ℂ)ᴴᴴ * _ = _
    rw [Matrix.conjTranspose_conjTranspose]
    exact Unitary.coe_mul_star_self V
  have hV : U * Uᴴ = 1 := by
    change _ * (↑V : Matrix (A × A) (A × A) ℂ)ᴴᴴ = _
    rw [Matrix.conjTranspose_conjTranspose]
    exact Unitary.coe_star_mul_self V
  let K' := physicalCutChart U K
  let P' := physicalCutChart U P
  have hz : physicalTFDNormSq K' = physicalTFDNormSq K := physical_chart_norm U hU K
  have hK' : 0 < physicalTFDNormSq K' := hz.symm ▸ hK
  have hdiag : physicalTFDGram P' = Matrix.diagonal (Complex.ofReal ∘ hG.eigenvalues) := by
    change physicalTFDGram (physicalCutChart U P) = _
    rw [physical_chart_gram]
    have h := hG.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    change G = (↑V : Matrix (A × A) (A × A) ℂ) *
      Matrix.diagonal (Complex.ofReal ∘ hG.eigenvalues) * U at h
    change U * G * Uᴴ = _
    conv_lhs => rw [h]
    rw [← mul_assoc U, ← mul_assoc U, show U * (↑V : Matrix (A × A) (A × A) ℂ) = 1 from
      Unitary.coe_star_mul_self V, one_mul, mul_assoc, hV, mul_one]
  let s : Finset (A × A) := Finset.univ.filter (fun i => hG.eigenvalues i ≠ 0)
  have hs : s.card ≤ R := by
    change (Finset.univ.filter (fun i => hG.eigenvalues i ≠ 0)).card ≤ R
    rw [← Fintype.card_subtype, ← hG.rank_eq_card_non_zero_eigs]
    change (physicalTFDGram P).rank ≤ R
    rwa [physical_gram_cut, Matrix.rank_self_mul_conjTranspose]
  have hP : ∀ u ∉ s, ∀ v, physicalVectorizedCut P' u v = 0 := by
    intro u hu v
    have hzero : hG.eigenvalues u = 0 := by simpa [s] using hu
    have hd := congrArg (fun M : Matrix (A × A) (A × A) ℂ => (M u u).re) hdiag
    simp only [physicalTFDGram, Matrix.diagonal_apply_eq, Function.comp_apply,
      Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, hzero] at hd
    change (∑ j, Complex.normSq (physicalVectorizedCut P' u j)) = 0 at hd
    have hle := Finset.single_le_sum (f := fun j => Complex.normSq (physicalVectorizedCut P' u j))
      (fun j (_ : j ∈ Finset.univ) => Complex.normSq_nonneg _) (Finset.mem_univ v)
    rw [hd] at hle
    exact Complex.normSq_eq_zero.mp (le_antisymm hle (Complex.normSq_nonneg _))
  have hr := physical_tfd_supported_approximation_entropy K' P' hK' s R hR hs hP
  have hdiff : physicalTFDNormSq (K'-P') = physicalTFDNormSq (K-P) := by
    change physicalTFDNormSq (physicalCutChart U K - physicalCutChart U P) = _
    rw [physical_chart_sub, physical_chart_norm U hU]
  have hmat : (physicalTFDReducedDensity K' hK').matrix =
      U * (physicalTFDReducedDensity K hK).matrix * Uᴴ := by
    simp only [physicalTFDReducedDensity, hz, Matrix.mul_smul, Matrix.smul_mul]
    change _ • physicalTFDGram (physicalCutChart U K) = _
    rw [physical_chart_gram]
  rw [hmat, vonNeumannEntropy_unitary U hU _ (physicalTFDReducedDensity K hK).positive.isHermitian,
    hz, hdiff] at hr
  exact hr

#print axioms physical_tfd_rank_approximation_entropy

def physicalSwapBanks (K : Matrix (A × B) (A × B) ℂ) : Matrix (B × A) (B × A) ℂ :=
  K.submatrix Prod.swap Prod.swap

theorem physical_swapped_norm (K : Matrix (A × B) (A × B) ℂ) :
    physicalTFDNormSq (physicalSwapBanks K) = physicalTFDNormSq K := by
  unfold physicalTFDNormSq
  let e := Equiv.prodComm B A
  change (∑ i : B × A, ∑ j : B × A, Complex.normSq (K (e i) (e j))) = _
  calc
    _ = ∑ i : B × A, ∑ j : A × B, Complex.normSq (K (e i) j) :=
      Finset.sum_congr rfl fun i _ => e.sum_comp (fun j => Complex.normSq (K (e i) j))
    _ = _ := e.sum_comp (fun i => ∑ j, Complex.normSq (K i j))

private theorem physical_swapped_cut (K : Matrix (A × B) (A × B) ℂ) :
    physicalVectorizedCut (physicalSwapBanks K) = (physicalVectorizedCut K)ᵀ := rfl

private theorem physical_entropy_roots {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℂ) (hM : M.IsHermitian) :
    vonNeumannEntropy M = -((M.charpoly.roots.map (fun x => x.re * Real.log x.re)).sum) := by
  rw [vonNeumannEntropy_hermitian M hM, hM.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp

/-- The two physical reductions have the same ordinary entropy, because
the padded characteristic polynomials agree and zero roots cost zero. -/
theorem physical_swapped_entropy (K : Matrix (A × B) (A × B) ℂ)
    (hK : 0 < physicalTFDNormSq K) (hK' : 0 < physicalTFDNormSq (physicalSwapBanks K)) :
    vonNeumannEntropy (physicalTFDReducedDensity (physicalSwapBanks K) hK').matrix =
      vonNeumannEntropy (physicalTFDReducedDensity K hK).matrix := by
  classical
  let W := physicalVectorizedCut K
  let V := (physicalTFDNormSq K)⁻¹ • W
  let M := (physicalTFDReducedDensity K hK).matrix
  let N := (physicalTFDReducedDensity (physicalSwapBanks K) hK').matrix
  have hM : M = V * Wᴴ := by
    change (physicalTFDNormSq K)⁻¹ • physicalTFDGram K = _
    rw [physical_gram_cut, Matrix.smul_mul]
  have hN : N = (Wᴴ * V)ᵀ := by
    change (physicalTFDNormSq (physicalSwapBanks K))⁻¹ • physicalTFDGram (physicalSwapBanks K) = _
    rw [physical_swapped_norm, physical_gram_cut, physical_swapped_cut]
    simp only [V, W, Matrix.mul_smul, Matrix.transpose_smul, Matrix.transpose_mul]
    rfl
  have he : (Polynomial.X : Polynomial ℂ)^(Fintype.card (B × B)) * M.charpoly =
      (Polynomial.X : Polynomial ℂ)^(Fintype.card (A × A)) * N.charpoly := by
    rw [hM, hN, Matrix.charpoly_transpose, Matrix.charpoly_mul_comm']
  have hr := congrArg Polynomial.roots he
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic M).ne_zero),
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (Matrix.charpoly_monic N).ne_zero),
    Polynomial.roots_X_pow, Polynomial.roots_X_pow] at hr
  have hs := congrArg (fun r : Multiset ℂ => (r.map (fun x => x.re*Real.log x.re)).sum) hr
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.map_singleton,
    Complex.zero_re, zero_mul, Multiset.sum_nsmul, Multiset.sum_singleton, nsmul_zero, zero_add] at hs
  change vonNeumannEntropy N = vonNeumannEntropy M
  rw [physical_entropy_roots N (physicalTFDReducedDensity (physicalSwapBanks K) hK').positive.isHermitian,
    physical_entropy_roots M (physicalTFDReducedDensity K hK).positive.isHermitian, hs]

/-- The rank-approximation entropy price uses the smaller physical side. -/
theorem physical_tfd_rank_smaller_entropy [Nonempty A] [Nonempty B] (K P : Matrix (A × B) (A × B) ℂ)
    (hK : 0 < physicalTFDNormSq K) (R : ℕ) (hR : 1 ≤ R) (hRank : (physicalVectorizedCut P).rank ≤ R) :
    vonNeumannEntropy (physicalTFDReducedDensity K hK).matrix ≤ Real.log (R : ℝ) + Real.log 2 +
      (physicalTFDNormSq (K-P)/physicalTFDNormSq K) * Real.log (min (Fintype.card (A × A)) (Fintype.card (B × B)) : ℕ) := by
  by_cases h : Fintype.card (A × A) ≤ Fintype.card (B × B)
  · rw [min_eq_left h]
    exact physical_tfd_rank_approximation_entropy K P hK R hR hRank
  · rw [min_eq_right (le_of_not_ge h)]
    have hK' : 0 < physicalTFDNormSq (physicalSwapBanks K) := by rwa [physical_swapped_norm]
    have hRank' : (physicalVectorizedCut (physicalSwapBanks P)).rank ≤ R := by
      rwa [physical_swapped_cut, Matrix.rank_transpose]
    have h := physical_tfd_rank_approximation_entropy (physicalSwapBanks K) (physicalSwapBanks P) hK' R hR hRank'
    have he : physicalSwapBanks K - physicalSwapBanks P = physicalSwapBanks (K-P) := rfl
    rw [physical_swapped_entropy K hK hK', he, physical_swapped_norm, physical_swapped_norm] at h
    exact h

#print axioms physical_swapped_entropy
#print axioms physical_tfd_rank_smaller_entropy

end SixBirdsBH.Replica
