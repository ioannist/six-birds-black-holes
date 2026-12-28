import SixBirdsBH.Closure.Smoothness.RetimedInstalledReturn

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart
open TaggedRadiationContact OccupiedContact
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 1500
variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
variable {D S : Type}
namespace Live

attribute [local instance] Stroke.finite Stroke.decidable Menu.finite
variable {P : Type} {c : Cauchy S D I} {w v : List (Command S)} {x y z u : Sheet D}
    {b d : List ℂ} {l l' : List Balance} {f : List (P × Menu)}

open scoped Matrix.Norms.L2Operator

/-- Fix the spare work allowance from the menu, before the
setting and input. This is separate from the instantaneous debit. -/
def provision {K : Type} [Fintype K] (a : K → Stroke) : Menu :=
  ⟨K,inferInstance,a,∑ k, ‖(a k).gain‖ * ‖(a k).H‖⟩

theorem provision_room {K : Type} [Fintype K] (a : K → Stroke) (k : K) (q : unitInterval) :
    |(a k).gain q| * ‖(a k).H‖ ≤ (provision a).work ∧
    |(provision a).work| < (provision a).reserve := by
  refine ⟨?_,(provision a).room⟩
  have hg : |(a k).gain q| ≤ ‖(a k).gain‖ := by
    simpa only [Real.norm_eq_abs] using (a k).gain.norm_coe_le_norm q
  exact (mul_le_mul_of_nonneg_right hg (norm_nonneg (a k).H)).trans
    (Finset.single_le_sum (f:=fun i => ‖(a i).gain‖ * ‖(a i).H‖)
      (fun i _ => mul_nonneg (norm_nonneg (a i).gain) (norm_nonneg (a i).H)) (Finset.mem_univ k))

/-- The suffix really starts at the reached joint record. Held
charges are stored in reverse order, motor charges in forward order. -/
def Mounted.append (r : Mounted c w x y b l) (t : Mounted c v y z d l') :
    Mounted c (w++v) x z (d++b) (l++l') := by
  induction r with
  | finish x => simpa using t
  | normal s ρ X r ih => exact .normal s ρ X (ih t)
  | basis ρ V hV hu Y rest ih => exact .basis ρ V hV hu Y (ih t)
  | supply ρ η X r ih => exact .supply ρ η X (ih t)
  | power a w₀ k q ρ X rest ih => exact .power a w₀ k q ρ X (ih t)
  | write s n f θ ρ X F hf hk rest ih => exact .write s n f θ ρ X F hf hk (ih t)
  | collect s ρ X m rest ih =>
    rw [← List.append_assoc d]
    exact .collect s ρ X m (ih t)
end Live
end Source

#print axioms Source.Live.provision
#print axioms Source.Live.provision_room
#print axioms Source.Live.Mounted.append
end SixBirdsBH.Closure.Smoothness.NarrowStation
