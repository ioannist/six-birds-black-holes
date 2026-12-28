import SixBirdsBH.Replica.Gravitational.LaunchColumns
import SixBirdsBH.Closure.NativeEvolution

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Launch
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Replica.Gravitational.LogicalEmission NativePurityCone
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open Filter Set
open scoped Matrix Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {N : ℕ} {ε : ℝ}

open SixBirdsBH.Closure.NativeEvolution
variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {order : W ≃ Fin (n+1)}
    {B : Marks (n+1) → Type*} [∀ j, NormedAddCommGroup (B j)]
    [∀ j, InnerProductSpace ℂ (B j)]

/-- Named wires are held at their original positions. At stage k
the first k positions are actual photon polarization coordinates. -/
def prefixChart (S : NativeSchedule order) : Chart (n+1) (Basis W) :=
  fun j => S.prefixMatrix j.val

def edges (S : NativeSchedule order) : Gates (n+1) (Basis W) :=
  fun j k => if j = k then 1
    else if e : j.val = k.val + 1 then
      tickMatrix S ⟨k.val, by have := j.isLt; omega⟩
    else if e : k.val = j.val + 1 then
      (tickMatrix S ⟨j.val, by have := k.isLt; omega⟩)ᴴ
    else 0

def nearest (h : Blocks B) : Blocks B :=
  fun j k => if (j.val ≤ k.val + 1 ∧ k.val ≤ j.val + 1) then h j k else 0

theorem chart_local (S : NativeSchedule order) (h : Blocks B) :
    Local (nearest h) (prefixChart S) (edges S) := by
  intro j k
  unfold edges prefixChart
  split
  · subst k
    exact .inr (Matrix.one_mul _)
  · split
    · rename_i e
      right
      have hh := prefixMatrix_step S ⟨k.val, by have := j.isLt; omega⟩
      exact hh.trans (congrArg S.prefixMatrix e.symm)
    · split
      · rename_i e
        right
        let t : Fin (n+1) := ⟨j.val, by have := k.isLt; omega⟩
        have hp : S.prefixMatrix k.val = tickMatrix S t * S.prefixMatrix j.val :=
          (congrArg S.prefixMatrix e).trans (prefixMatrix_step S t).symm
        rw [hp, ← Matrix.mul_assoc, show (tickMatrix S t)ᴴ * tickMatrix S t = 1 from
          tick_isometry S t, Matrix.one_mul]
      · left
        exact if_neg (by have he : j.val ≠ k.val := fun h => by
                           have := Fin.ext h
                           contradiction
                         omega)

/-- Literal incoming column, before any scheduled letter. -/
def incoming {I : Type*} [DecidableEq I] (v : ∀ j, B j) (i : I)
    (j : Marks (n+1)) (a : I) := if a = i then v j else 0

theorem zero_once (S : NativeSchedule order) (v : ∀ j, B j)
    (hv : ∀ j, j ≠ 0 → v j = 0) (i : Basis W) :
    liftCol (prefixChart S) i v = incoming v i := by
  funext j a
  by_cases hj : j = 0
  · subst j
    simp [prefixChart, liftCol, incoming, S.zero_prefix, Matrix.one_apply, ite_smul]
  · simp [incoming,liftCol,hv j hj]

/-- Every input matrix unit, with both directions retained at
all orders, for the same scalar solution and the original tick. -/
theorem native_series (S : NativeSchedule order) (h : Blocks B) (v : ∀ j, B j)
    (hv : ∀ j, j ≠ 0 → v j = 0) (c : ℕ → ℂ) (z : ∀ j, B j)
    (hc : ∀ j, HasSum (fun m => c m • (scalar (nearest h))^[m] v j) (z j))
    (i : Basis W) (j : Marks (n+1)) (a : Basis W) :
    HasSum (fun m => c m • (physical (nearest h) (edges S))^[m] (incoming v i) j a)
      (S.prefixMatrix j.val a i • z j) := by
  rw [← zero_once S v hv i]
  exact full_series (chart_local S h) i v c z hc j a

#print axioms prefixChart
#print axioms edges
#print axioms nearest
#print axioms chart_local
#print axioms incoming
#print axioms zero_once
#print axioms native_series
end SixBirdsBH.Replica.Gravitational.Launch
