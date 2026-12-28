import SixBirdsBH.Replica.Gravitational.FrozenOuter

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

/-- The frozen source grammar, independent of the later radiation instrument.
The field is in the original ordered basis. -/
inductive Probe (l : ℝ)
  | scalar : SingleTest l → Probe l
  | field : Probe l
  | times : Probe l → Probe l → Probe l
  | minus : Probe l → Probe l → Probe l
  | scale : ℝ → Probe l → Probe l
  | adj : Probe l → Probe l

def Sslot (h : 0 < l) (R : Reference D) (i : Fin D) : Cell l :=
  point h (oldLevel l R.r i)

def Probe.eval (h : 0 < l) (R : Reference D) : Probe l → Coupling D
  | .scalar f => diagonal (fun i => (f (Sslot h R i) : ℂ))
  | .field => bare l R
  | .times X Y => X.eval h R * Y.eval h R
  | .minus X Y => X.eval h R - Y.eval h R
  | .scale c X => (c:ℂ) • X.eval h R
  | .adj X => (X.eval h R)ᴴ

def squaredHS (X : Coupling D) := (D : ℝ)⁻¹ * ∑ i, ∑ j, ‖X i j‖^2
def diagonalMass (X : Coupling D) := (D : ℝ)⁻¹ * ∑ i, ‖X i i‖^2

/-- All fixed continuous words, including sums and products, on one
frozen sequence. τ(p) denotes the probability-state value of p* p. -/
def SourceWords (h : 0 < l) (R : ∀ d, Reference d) (n : ℕ → ℕ) (τ : Probe l → ℝ) :=
  ∀ p : Probe l, Tendsto (fun j => squaredHS (p.eval h (R (n j)))) atTop (𝓝 (τ p))

namespace Probe
def coordinate (l : ℝ) : Probe l := scalar ⟨Subtype.val,continuous_subtype_val⟩
def comm (X : Probe l) := minus (times (coordinate l) X) (times X (coordinate l))
def attenuate (X : Probe l) :=
  minus X (scale (1 / (1 + 4*(bohrRawRadius l)^2)) X.comm.comm)
def repeatFilter (X : Probe l) : ℕ → Probe l
  | 0 => X
  | m+1 => (X.repeatFilter m).attenuate

variable (h : 0 < l) (R : Reference D) (X : Probe l)

theorem comm_eval (i j : Fin D) :
    X.comm.eval h R i j =
      ((Sslot h R i).val - (Sslot h R j).val : ℂ) * X.eval h R i j := by
  simp only [comm,coordinate,eval,Matrix.sub_apply,diagonal_mul,mul_diagonal,ContinuousMap.coe_mk]
  ring

theorem attenuate_eval (i j : Fin D) :
    X.attenuate.eval h R i j =
      (damp l ((Sslot h R i).val,(Sslot h R j).val) : ℂ) * X.eval h R i j := by
  rw [attenuate,eval,Matrix.sub_apply,eval,Matrix.smul_apply,smul_eq_mul,comm_eval,comm_eval]
  simp only [damp,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_one]
  ring

theorem fixed_diag (m : ℕ) (i : Fin D) :
    (X.repeatFilter m).eval h R i i = X.eval h R i i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repeatFilter,attenuate_eval,ih]; simp [damp]

theorem pinch (m : ℕ) :
    diagonalMass (X.eval h R) ≤ squaredHS ((X.repeatFilter m).eval h R) := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [← fixed_diag h R X m i]
  exact Finset.single_le_sum (f := fun j => ‖(X.repeatFilter m).eval h R i j‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

end Probe

#print axioms Probe.comm_eval
#print axioms Probe.attenuate_eval
#print axioms Probe.fixed_diag
#print axioms Probe.pinch
end SixBirdsBH.Replica.Gravitational.SourceLimit
