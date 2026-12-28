import SixBirdsBH.Replica.Gravitational.CenteredEditRank

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


/-- A common spectral interval, including the actual PLUS upper
endpoint. Complex time may vary arbitrarily inside a compact set. -/
structure Window (f : ℝ → ℂ) (U M : ℝ) : Prop where
  cont : Continuous f
  nonneg : 0 ≤ M
  size : ∀ x ∈ Icc 0 U, ‖f x‖ ≤ M
  lip : ∀ x ∈ Icc 0 U, ∀ y ∈ Icc 0 U, ‖f x-f y‖ ≤ M*|x-y|

def flow (z : ℂ) (x : ℝ) := Complex.exp (z * x)
def flowCost (U L : ℝ) := Real.exp (L * U) * (1+L)

theorem flow_window {z : ℂ} (hz : ‖z‖ ≤ L) (U : ℝ) :
    Window (flow z) U (flowCost U L) := by
  have hl := (norm_nonneg _).trans hz
  have ht (x : ℝ) (hx : x ∈ Icc 0 U) : ‖flow z x‖ ≤ Real.exp (L*U) := by
    rw [flow,Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx.1]
    exact mul_le_mul hz hx.2 hx.1 hl
  have hd (x : ℝ) : HasDerivAt (flow z) (flow z x * z) x := by
    simpa [flow] using ((Complex.ofRealCLM.hasDerivAt (x:=x)).const_mul z).cexp
  refine ⟨by unfold flow;fun_prop,by unfold flowCost;positivity,fun x hx =>
    (ht x hx).trans (le_mul_of_one_le_right (Real.exp_pos _).le
      (le_add_of_nonneg_right hl)),fun x hx y hy => ?_⟩
  rw [←Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt)
    (fun x h => by
      rw [norm_mul]
      exact mul_le_mul (ht _ h) (hz.trans (le_add_of_nonneg_left zero_le_one))
        (norm_nonneg _) (Real.exp_pos _).le)
    (convex_Icc 0 U) hy hx

theorem Window.linear (hu : 0 ≤ U) : Window Complex.ofReal U (1+U) := by
  refine ⟨Complex.continuous_ofReal,by positivity,fun x h => ?_,fun x _ y _ => ?_⟩
  · rw [Complex.norm_real,Real.norm_of_nonneg h.1]
    exact h.2.trans (le_add_of_nonneg_left zero_le_one)
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right hu)

theorem Window.constant {z : ℂ} (hz : ‖z‖ ≤ M) (U : ℝ) : Window (fun _ => z) U M := by
  have hm := (norm_nonneg _).trans hz
  exact ⟨continuous_const,hm,fun _ _ => hz,fun x _ y _ => by
    rw [sub_self,norm_zero];positivity⟩

def diagOf (f : ℝ → ℂ) (E : ListOf D) : Coupling D := diagonal (fun i => f (E i))

theorem Window.diag {f : ℝ → ℂ} (hf : Window f U M)
    {E : ListOf D} (he : ∀ i, E i ∈ Icc 0 U) : ‖diagOf f E‖ ≤ M := by
  rw [diagOf,Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg hf.nonneg]
  exact fun i => hf.size _ (he i)

theorem Window.diff {f : ℝ → ℂ} (hf : Window f U M) {E G : ListOf D}
    (he : ∀ i, E i ∈ Icc 0 U) (hg : ∀ i, G i ∈ Icc 0 U)
    (hx : 0 ≤ δ) (hd : ∀ i, |E i - G i| ≤ δ) :
    ‖diagOf f E - diagOf f G‖ ≤ M*δ := by
  rw [diagOf,diagOf,diagonal_sub,Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (mul_nonneg hf.nonneg hx)]
  exact fun i => (hf.lip _ (he i) _ (hg i)).trans (mul_le_mul_of_nonneg_left (hd i) hf.nonneg)

#print axioms Window
#print axioms flow
#print axioms flowCost
#print axioms flow_window
#print axioms Window.linear
#print axioms Window.constant
#print axioms diagOf
#print axioms Window.diag
#print axioms Window.diff
end SixBirdsBH.Replica.Gravitational.CenteredEdit
