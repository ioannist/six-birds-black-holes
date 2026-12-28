import SixBirdsBH.Replica.Gravitational.BohrDarkPlusPreservation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! The selected-source kinetic argument controls the row generator applied
to a test in normalized counting L². It does not assert total variation
convergence of each outgoing rate row. Here the evaluation map may go
between two different normed spaces. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrAveragedRows
open NormedSpace Set
open scoped Matrix
universe v
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A bound on the defect only along the continuum orbit suffices. -/
theorem orbit_generator_comparison (A : Y →L[ℝ] Y) (B : X →L[ℝ] X) (R : X →L[ℝ] Y)
    (f : X) {t M e : ℝ} (ht : 0 ≤ t) (hM : 0 ≤ M)
    (hprop : ∀ s ∈ Icc 0 t, ‖exp (s • A)‖ ≤ M)
    (hrows : ∀ s ∈ Icc 0 t, let u := exp (s • B) f; ‖R (B u) - A (R u)‖ ≤ e) :
    ‖exp (t • A) (R f) - R (exp (t • B) f)‖ ≤ M * e * t := by
  let u (s : ℝ) : X := exp (s • B) f
  let P (s : ℝ) := exp ((t-s) • A)
  let path (s : ℝ) := P s (R (u s))
  let v (s : ℝ) := P s (R (B (u s)) - A (R (u s)))
  have hd (s : ℝ) : HasDerivAt path (v s) s := by
    have hu : HasDerivAt u (B (u s)) s := by
      have hb := (hasDerivAt_exp_smul_const B s).clm_apply (hasDerivAt_const s f)
      have hc := (Commute.smul_right (Commute.refl B) s).exp_right.eq
      simpa [u, ← hc, ContinuousLinearMap.mul_apply] using hb
    have hp : HasDerivAt P (-(P s * A)) s := by
      have hs : HasDerivAt (fun x : ℝ => t-x) (-1) s := by
        simpa using (hasDerivAt_const s t).sub (hasDerivAt_id s)
      simpa [P, Function.comp_def] using (hasDerivAt_exp_smul_const A (t-s)).scomp s hs
    have hv := hp.clm_apply (R.hasFDerivAt.comp_hasDerivAt s hu)
    simpa [path, v, Function.comp_def, ContinuousLinearMap.mul_apply, sub_eq_add_neg, add_comm] using hv
  have hb (s : ℝ) (hs : s ∈ Ico 0 t) : ‖v s‖ ≤ M * e := by
    apply ((P s).le_opNorm _).trans
    apply mul_le_mul _ (hrows s ⟨hs.1, hs.2.le⟩) (norm_nonneg _) hM
    exact hprop _ ⟨sub_nonneg.mpr hs.2.le, sub_le_self _ hs.1⟩
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (hd s).hasDerivWithinAt) hb t (right_mem_Icc.mpr ht)
  simpa [path, P, u, norm_sub_rev] using h

/-- The finite list of tests is selected once, before the dimension, source
draw, evaluation map, or physical generator. This is the order needed to
apply an ensemble estimate stated for each fixed test. -/
theorem finite_orbit_tests (B : X →L[ℝ] X) (f : X) (T : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ tests : Finset X, ∀ (Y : Type v) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (A : Y →L[ℝ] Y) (R : X →L[ℝ] Y) {M K e t : ℝ},
      t ∈ Icc 0 T → 0 ≤ M →
      (∀ s ∈ Icc 0 t, ‖exp (s • A)‖ ≤ M) →
      ‖R.comp B - A.comp R‖ ≤ K →
      (∀ v ∈ tests, ‖R (B v) - A (R v)‖ ≤ e) →
      ‖exp (t • A) (R f) - R (exp (t • B) f)‖ ≤ M * (e + K*r) * t := by
  classical
  letI : NormedAlgebra ℚ (X →L[ℝ] X) := NormedAlgebra.restrictScalars ℚ ℝ _
  let u (s : ℝ) : X := exp (s • B) f
  have hc : Continuous u := by
    exact (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const
  obtain ⟨S, _, hS, hcover⟩ := finite_cover_balls_of_compact (isCompact_Icc.image hc) hr
  refine ⟨hS.toFinset, ?_⟩
  intro Y _ _ _ A R M K e t ht hM hprop hK htest
  let D := R.comp B - A.comp R
  apply orbit_generator_comparison A B R f ht.1 hM hprop
  intro s hs
  have hm := hcover (show u s ∈ u '' Icc 0 T from ⟨s, ⟨hs.1, hs.2.trans ht.2⟩, rfl⟩)
  simp only [mem_iUnion, Metric.mem_ball] at hm
  obtain ⟨v, hv, hd⟩ := hm
  have hn : ‖D (u s-v)‖ ≤ K*r :=
    (D.le_opNorm _).trans (mul_le_mul hK (by simpa [dist_eq_norm] using hd.le)
      (norm_nonneg _) ((norm_nonneg D).trans hK))
  change ‖D (u s)‖ ≤ _
  calc ‖D (u s)‖ = ‖D v + D (u s-v)‖ := by rw [map_sub]; abel_nf
       _ ≤ ‖D v‖ + ‖D (u s-v)‖ := norm_add_le _ _
       _ ≤ _ := add_le_add (htest v (hS.mem_toFinset.mpr hv)) hn

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

/-- Divide evaluation by √D so the target norm is precisely the square
root of the averaged square, including for nonuniformly spaced energies. -/
def gridRead {D : ℕ} (z : Fin D → S) : C(S, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  (Real.sqrt D)⁻¹ • (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin D => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => ContinuousMap.evalCLM ℝ (z i)))

def physicalGenerator {D : ℕ} (E : Fin D → ℝ) (O : Matrix (Fin D) (Fin D) ℂ) (g Ω : ℝ) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (bohrGeneratorMatrix E O g Ω)

/-- This is equation (12) in the source kinetic proof on the actual drawn
rate matrix, with no rowwise total variation requirement. -/
theorem grid_defect_sq {D : ℕ} (z : Fin D → S) (E : Fin D → ℝ)
    (O : Matrix (Fin D) (Fin D) ℂ) (g Ω : ℝ) (B : C(S,ℝ) →L[ℝ] C(S,ℝ)) (f : C(S,ℝ)) :
    ‖gridRead z (B f) - physicalGenerator E O g Ω (gridRead z f)‖ ^ 2 =
      (D : ℝ)⁻¹ * ∑ i, ((B f) (z i) -
        (bohrGeneratorMatrix E O g Ω *ᵥ (fun j => f (z j))) i)^2 := by
  let L := bohrGeneratorMatrix E O g Ω
  have coord (i : Fin D) : (gridRead z (B f) - physicalGenerator E O g Ω (gridRead z f)) i =
      (Real.sqrt D)⁻¹ * ((B f) (z i) - (L *ᵥ (fun j => f (z j))) i) := by
    change (Real.sqrt D)⁻¹ * (B f) (z i) -
      (L *ᵥ ((Real.sqrt D)⁻¹ • (fun j => f (z j)))) i = _
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_sub]
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [coord, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
  rw [Finset.mul_sum]

/-- The diagonal entry defect confined to one row has normalized squared
size 1/D and maximum one. Thus normalized L² consistency cannot be used as
the uniform row-ℓ¹ premise of the stronger public interface. -/
theorem single_row_control (D : ℕ) (i : Fin D) :
    (∑ j : Fin D, (if j = i then (1:ℝ) else 0)^2) / D = 1 / D ∧
    (if i = i then (1:ℝ) else 0) = 1 := by simp

/-- The paper's effective scale Θ=u/(4πΦ). Eliminating u from
E=u²/(4Φ) gives a positive heat capacity at each strictly positive Θ. -/
theorem effective_heat_capacity {Φ u : ℝ} (hΦ : 0 < Φ) (hu : 0 < u) :
    let Θ := u/(4*Real.pi*Φ)
    u^2/(4*Φ) = 4*Real.pi^2*Φ*Θ^2 ∧
    HasDerivAt (fun x : ℝ => 4*Real.pi^2*Φ*x^2) (8*Real.pi^2*Φ*Θ) Θ ∧
    0 < 8*Real.pi^2*Φ*Θ := by
  dsimp only
  refine ⟨?_, ?_, by positivity⟩
  · field_simp [Real.pi_ne_zero, hΦ.ne']
  · convert ((hasDerivAt_pow 2 _).const_mul (4*Real.pi^2*Φ)) using 1 <;> ring

#print axioms effective_heat_capacity
#print axioms orbit_generator_comparison
#print axioms finite_orbit_tests
#print axioms grid_defect_sq
#print axioms single_row_control
end SixBirdsBH.Replica.Gravitational.BohrAveragedRows
