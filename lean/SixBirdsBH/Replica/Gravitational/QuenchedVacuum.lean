import SixBirdsBH.Replica.Gravitational.QuenchedPassage
import SixBirdsBH.Replica.Gravitational.QuenchedSequence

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
variable [StarRing B]

def position (l : ℝ) : SingleTest l := ⟨Subtype.val,continuous_subtype_val⟩

/-- Operator-algebra input only. These are the continuous calculus of
the first operator and the real vacuum state on the mixed-Q GNS model.
There are no finite matrices, fitted observables or limits in the input. -/
structure Vacuum (l : ℝ) (B : Type*) [NormedRing B] [NormedAlgebra ℝ B] [StarRing B] where
  spectrum : SingleTest l →ₐ[ℝ] B
  bounded : Continuous spectrum
  real : ∀ f, star (spectrum f) = spectrum f
  matter : B
  hermitian : star matter = matter
  state : B →L[ℝ] ℝ
  core : ∀ w : List (Fin 2),
    state (w.map (fun i => if i=0 then spectrum (position l) else matter)).prod =
      target (mixed l) w

def Vacuum.apply (V : Vacuum l B) : Probe l → B
  | .scalar f => V.spectrum f
  | .field => V.matter
  | .times X Y => V.apply X * V.apply Y
  | .minus X Y => V.apply X - V.apply Y
  | .scale c X => c • V.apply X
  | .adj X => star (V.apply X)

def gen (hl : 0 < l) (H : Frozen N p (mixed l) F) (V : Vacuum l B) (i : Fin 2) :
    Pairing N B :=
  (⟨fun j => clipped l (slot H j) i,memℓp_infty_iff.mpr
    ⟨boundary l i,by rintro _ ⟨j,rfl⟩;exact clip_norm _ hl _⟩⟩,
    if i=0 then V.spectrum (position l) else V.matter)

theorem gen_pass (hl : 0 < l) (H : Frozen N p (mixed l) F) (V : Vacuum l B)
    (w : List (Fin 2)) : Passing V.state (w.map (gen hl H V)).prod := by
  let G := gen hl H V
  have he (j) : (w.map G).prod.1 j = prod (clipped l (slot H j)) w := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      rw [List.map_cons,List.prod_cons]
      change _ * (w.map G).prod.1 j = _
      rw [ih];rfl
  have hu : (w.map G).prod.2 = (w.map (fun i => if i=0 then V.spectrum (position l)
      else V.matter)).prod := by
    clear he
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.map_cons,List.prod_cons,Prod.snd_mul,ih];rfl
  change Tendsto (fun j => avg ((w.map G).prod.1 j)) atTop (𝓝 (V.state (w.map G).prod.2))
  simp_rw [he,hu,V.core]
  exact clip_limit w hl H

#print axioms Vacuum.apply
#print axioms gen_pass
end SixBirdsBH.Replica.Gravitational.Quenched
