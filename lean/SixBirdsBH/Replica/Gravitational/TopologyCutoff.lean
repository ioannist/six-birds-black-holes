import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Matrix.Basic

/-! Componentwise genus cutoff and the full retained Gram law of the
Poisson–Gaussian representation of the Marolf–Maxfield model. -/
noncomputable section
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.L2Operator
open MeasureTheory ProbabilityTheory Set

namespace SixBirdsBH.Replica.Gravitational

/-- The genus weight at `g`, including the independent closed EOW loop sum. -/
def mmComponentWeight (K : ℕ) (S₀ : ℝ) (g : ℕ) : ℝ :=
  Real.exp (K + 2 * S₀) * Real.exp (-2 * S₀) ^ g

def mmCutoffRate (K : ℕ) (S₀ : ℝ) (G : ℕ) : ℝ≥0 :=
  Real.toNNReal (∑ g ∈ Finset.range (G + 1), mmComponentWeight K S₀ g)

def mmFullRate (K : ℕ) (S₀ : ℝ) : ℝ≥0 :=
  Real.toNNReal (∑' g, mmComponentWeight K S₀ g)

theorem mmCutoffRate_pos (K : ℕ) (S₀ : ℝ) (G : ℕ) : 0 < mmCutoffRate K S₀ G := by
  rw [mmCutoffRate, Real.toNNReal_pos]
  apply Finset.sum_pos (fun g _ => ?_) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ G)⟩
  unfold mmComponentWeight
  positivity

theorem mm_full_rate (K : ℕ) {S₀ : ℝ} (hS : 0 < S₀) :
    (mmFullRate K S₀ : ℝ) = Real.exp (K + 2 * S₀) / (1 - Real.exp (-2 * S₀)) := by
  have hq : Real.exp (-2 * S₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  simp only [mmFullRate, mmComponentWeight]
  rw [tsum_mul_left,
    tsum_geometric_of_lt_one (Real.exp_nonneg _) hq, ← div_eq_mul_inv]
  exact Real.coe_toNNReal _ (div_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr hq.le))

theorem mm_cutoff_omitted_fraction (K G : ℕ) {S₀ : ℝ} (hS : 0 < S₀) :
    ((mmFullRate K S₀ : ℝ) - mmCutoffRate K S₀ G) / mmFullRate K S₀ =
      Real.exp (-2 * S₀) ^ (G + 1) := by
  let q := Real.exp (-2 * S₀)
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he : 0 < Real.exp ((K : ℝ) + 2 * S₀) := Real.exp_pos _
  rw [mm_full_rate K hS, mmCutoffRate, Real.coe_toNNReal _ (by
    apply Finset.sum_nonneg
    intro g _
    unfold mmComponentWeight
    positivity)]
  simp only [mmComponentWeight, ← Finset.mul_sum]
  change (Real.exp (K + 2 * S₀) / (1 - q) - Real.exp (K + 2 * S₀) *
    ∑ i ∈ Finset.range (G + 1), q ^ i) / (Real.exp (K + 2 * S₀) / (1 - q)) = q ^ (G + 1)
  rw [geom_sum_eq hq.ne]
  field_simp [sub_ne_zero.mpr hq.ne, ne_of_gt (sub_pos.mpr hq), he.ne']
  ring

/-- Standard complex Gaussian: its two independent real coordinates have variance `1/2`. -/
def standardEowEntry : Measure ℂ :=
  ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map
    (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

instance : IsProbabilityMeasure standardEowEntry :=
  Measure.isProbabilityMeasure_map (by fun_prop)

variable {I : Type*} [Fintype I] [DecidableEq I]

local instance eowMatrixMeasurable : MeasurableSpace (Matrix I I ℂ) :=
  inferInstanceAs (MeasurableSpace (I → I → ℂ))

/-- A circular chain of `n` boundary segments contributes `trace (T^n) / n`.
Exponentiating the independent chains sums their original symmetry factors. -/
theorem mm_boundary_chain_sum [Nonempty I] (T : Matrix I I ℂ) (hT : T.IsHermitian) (hn : ‖T‖ < 1) :
    Complex.exp (∑' n : ℕ, (T ^ n).trace / (n : ℂ)) = ((1 - T).det)⁻¹ := by
  classical
  let x (i : I) := (hT.eigenvalues i : ℂ)
  let D := Matrix.diagonal x
  let U := hT.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) U
  have hφ : T = φ D := hT.spectral_theorem
  have hspec (i : I) : x i ∈ spectrum ℂ T := by
    rw [hT.spectrum_eq_image_range]
    exact ⟨_, ⟨i, rfl⟩, rfl⟩
  have hx (i : I) : ‖x i‖ < 1 := (spectrum.norm_le_norm_of_mem (hspec i)).trans_lt hn
  have hnonzero (i : I) : 1 - x i ≠ 0 := by
    intro h
    have he : x i = 1 := (sub_eq_zero.mp h).symm
    simpa [he] using hx i
  have ht (n : ℕ) : (T ^ n).trace = ∑ i, x i ^ n := by
    rw [hφ, ← map_pow φ, show φ (D ^ n) = (U : Matrix I I ℂ) * D ^ n *
      (star U : Matrix I I ℂ) from rfl, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]
    simp [D, Matrix.diagonal_pow]
  have hd : (1 - T).det = ∏ i, (1 - x i) := by
    have h : (1 : Matrix I I ℂ) - T = φ (1 - D) := by simp [hφ]
    have hU : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
    rw [h, show φ (1 - D) = (U : Matrix I I ℂ) * (1 - D) *
      (star U : Matrix I I ℂ) from rfl, Matrix.det_mul, Matrix.det_mul, mul_comm (Matrix.det U.val),
      mul_assoc, ← Matrix.det_mul, hU, Matrix.det_one, mul_one]
    rw [show (1 : Matrix I I ℂ) - D = Matrix.diagonal (fun i => 1 - x i) by
      ext i j
      by_cases hij : i = j <;> simp [D, Matrix.one_apply, Matrix.diagonal_apply, hij],
      Matrix.det_diagonal]
  simp_rw [ht, Finset.sum_div]
  rw [Summable.tsum_finsetSum (fun i _ => (Complex.hasSum_taylorSeries_neg_log (hx i)).summable)]
  have hs (i : I) : (∑' n : ℕ, x i ^ n / (n : ℂ)) = -Complex.log (1 - x i) :=
    (Complex.hasSum_taylorSeries_neg_log (hx i)).tsum_eq
  simp_rw [hs]
  rw [Complex.exp_sum, hd, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Complex.exp_neg, Complex.exp_log (hnonzero i)]

/-- The disconnected topology sum with `d!` for interchangeable components
and division by the cutoff's own empty-boundary amplitude. -/
theorem mm_normalized_topology_series (rate : ℝ≥0) (z boundary : ℂ) :
    (∑' d : ℕ, (rate * z * boundary) ^ d / (d.factorial : ℂ)) /
        Complex.exp rate = Complex.exp (rate * (z * boundary - 1)) := by
  have hseries : (∑' d : ℕ, (rate * z * boundary) ^ d / (d.factorial : ℂ)) =
      Complex.exp (rate * z * boundary) := by
    simpa only [Complex.exp_eq_exp_ℂ] using
      (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℂ)) (rate * z * boundary)).symm
  rw [hseries, ← Complex.exp_sub]
  congr 1
  ring

/-- Vacuum-normalized generating function with the cutoff imposed independently
on each connected component and with all circular boundary chains retained. -/
theorem mm_cutoff_topology_generating [Nonempty I] (K G : ℕ) (S₀ : ℝ) (u : ℂ)
    (T : Matrix I I ℂ) (hT : T.IsHermitian) (hn : ‖T‖ < 1) :
    let rate : ℂ := mmCutoffRate K S₀ G
    let boundary := Complex.exp (∑' n : ℕ, (T ^ n).trace / (n : ℂ))
    (∑' d : ℕ, (rate * Complex.exp u * boundary) ^ d / (d.factorial : ℂ)) /
        Complex.exp rate = Complex.exp (rate * (Complex.exp u / (1 - T).det - 1)) := by
  dsimp only
  rw [mm_normalized_topology_series, mm_boundary_chain_sum T hT hn, div_eq_mul_inv]

/-- Every connected label contributes one independent complex row, with the
complete brane Gram matrix retained, including the cross-block entries. -/
def eowFullGram (d : ℕ) (X : Fin d × I → ℂ) : Matrix I I ℂ :=
  fun i j => ∑ a : Fin d, X (a, i) * star (X (a, j))

omit [Fintype I] [DecidableEq I] in
theorem eowFullGram_measurable (d : ℕ) : Measurable (eowFullGram (I := I) d) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  unfold eowFullGram
  fun_prop

def eowWishart (d : ℕ) : Measure (Matrix I I ℂ) :=
  (Measure.pi fun _ : Fin d × I => standardEowEntry).map (eowFullGram d)

private instance (d : ℕ) : IsProbabilityMeasure (eowWishart (I := I) d) :=
  Measure.isProbabilityMeasure_map (eowFullGram_measurable d).aemeasurable

/-- Each disconnected `d`-component term has its own Poisson weight after
division by the vacuum amplitude. The joint state retains `d` and the full Gram matrix. -/
def mmTopologyLaw (rate : ℝ≥0) : Measure (ℕ × Matrix I I ℂ) :=
  Measure.sum fun d : ℕ => poissonPMF rate d • (eowWishart d).map (fun M => (d, M))

omit [DecidableEq I] in
theorem mm_topology_gram_rectangle (rate : ℝ≥0) (d : ℕ)
    {A : Set (Matrix I I ℂ)} (hA : MeasurableSet A) :
    mmTopologyLaw (I := I) rate ({d} ×ˢ A) = poissonPMF rate d * eowWishart d A := by
  have hrect : MeasurableSet ({d} ×ˢ A) := (measurableSet_singleton d).prod hA
  have htag (j : ℕ) : Measurable (fun M : Matrix I I ℂ => (j, M)) :=
    measurable_const.prodMk measurable_id
  rw [mmTopologyLaw, Measure.sum_apply _ hrect, tsum_eq_single d]
  · rw [Measure.smul_apply, Measure.map_apply (htag d) hrect]
    simp
  · intro j hj
    rw [Measure.smul_apply, Measure.map_apply (htag j) hrect]
    have hpre : (fun M : Matrix I I ℂ => (j, M)) ⁻¹' ({d} ×ˢ A) = ∅ := by
      ext M
      simp [hj]
    simp [hpre]

omit [DecidableEq I] in
/-- Conditioning on the declared positive sector cancels the entire cutoff
weight, as an equality of measures on the full retained Gram matrix. -/
theorem mm_conditioned_wishart {rate : ℝ≥0} (hr : 0 < rate) (d : ℕ) :
    (ProbabilityTheory.cond (mmTopologyLaw (I := I) rate) ({d} ×ˢ univ)).map Prod.snd =
      eowWishart (I := I) d := by
  ext A hA
  have hs : MeasurableSet ({d} ×ˢ (univ : Set (Matrix I I ℂ))) :=
    (measurableSet_singleton d).prod MeasurableSet.univ
  rw [Measure.map_apply measurable_snd hA, cond_apply hs]
  have hinter : ({d} ×ˢ (univ : Set (Matrix I I ℂ))) ∩ Prod.snd ⁻¹' A = {d} ×ˢ A := by
    ext p
    simp
  rw [hinter, mm_topology_gram_rectangle rate d MeasurableSet.univ,
    mm_topology_gram_rectangle rate d hA, measure_univ, mul_one, ← mul_assoc]
  have hp : poissonPMF rate d ≠ 0 := by
    change ENNReal.ofReal _ ≠ 0
    exact (ENNReal.ofReal_pos.mpr (poissonPMFReal_pos hr)).ne'
  rw [ENNReal.inv_mul_cancel hp (ne_of_lt ((poissonPMF rate).apply_lt_top d)), one_mul]

/-- Any joint readout of the one full Gram draw has the same law at every
componentwise genus cutoff. Both times can include the same preparation label. -/
theorem mm_cutoff_retained_joint_law {Y : Type*} [MeasurableSpace Y]
    (K G : ℕ) (S₀ : ℝ) (d : ℕ) (readout : Matrix I I ℂ → Y) :
    ((ProbabilityTheory.cond (mmTopologyLaw (I := I) (mmCutoffRate K S₀ G))
      ({d} ×ˢ univ)).map Prod.snd).map readout = (eowWishart d).map readout := by
  rw [mm_conditioned_wishart (mmCutoffRate_pos K S₀ G)]

#print axioms mm_cutoff_omitted_fraction
#print axioms mm_boundary_chain_sum
#print axioms mm_normalized_topology_series
#print axioms mm_cutoff_topology_generating
#print axioms mm_topology_gram_rectangle
#print axioms mm_conditioned_wishart
#print axioms mm_cutoff_retained_joint_law

end SixBirdsBH.Replica.Gravitational
