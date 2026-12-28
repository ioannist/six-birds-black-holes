import SixBirdsBH.Replica.Gravitational.QuenchedSections

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles SourceLimit Fermion BohrThermalEmissionContinuumReturn
set_option maxHeartbeats 560000
variable {n m k d D : ℕ} {l a b c r : ℝ} {h : 0 < l}


open scoped ENNReal
attribute [local instance] nonzero_dim
variable {N p : ℕ → ℕ} {F : ∀ i, Fin 2 → Mat (N i)}
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
variable [StarRing B] [StarModule ℝ B]
variable (hl : 0 < l) (H : Frozen N p (mixed l) F) (V : Vacuum l B)

theorem real_scalar (f : SingleTest l) :
    star (encode hl H V (.scalar f)) = encode hl H V (.scalar f) := by
  apply Prod.ext
  · refine lp.ext <| funext fun j => ?_
    change ((encode hl H V (.scalar f)).1 j)ᴴ = _
    rw [first]
    exact herm _
  · rw [Prod.snd_star,second,Vacuum.apply,V.real]

theorem real_field : star (encode hl H V .field) = encode hl H V .field := by
  apply Prod.ext
  · refine lp.ext <| funext fun j => ?_
    exact clipped_star (slot H j) (l := l) 1
  · exact V.hermitian

theorem in_algebra (x : Probe l) :
    encode hl H V x ∈ jointly (gen hl H V) ∧ star (encode hl H V x) ∈ jointly (gen hl H V) := by
  induction x with
  | scalar f =>
    rw [real_scalar]
    exact ⟨calculus hl H V f,calculus hl H V f⟩
  | field =>
    rw [real_field]
    exact ⟨member hl H V 1,member hl H V 1⟩
  | times x y hx hy =>
    rw [encode];erw [StarMul.star_mul (encode hl H V x) (encode hl H V y)];exact ⟨mul_mem hx.1 hy.1,mul_mem hy.2 hx.2⟩
  | minus x y hx hy =>
    rw [encode,star_sub];exact ⟨sub_mem hx.1 hy.1,sub_mem hx.2 hy.2⟩
  | scale c x hx =>
    rw [encode,star_smul,star_trivial]
    exact ⟨Subalgebra.smul_mem _ hx.1 c,Subalgebra.smul_mem _ hx.2 c⟩
  | adj x hx =>
    rw [encode,star_star];exact hx.symm

#print axioms real_scalar
#print axioms real_field
#print axioms in_algebra
end SixBirdsBH.Replica.Gravitational.Quenched
