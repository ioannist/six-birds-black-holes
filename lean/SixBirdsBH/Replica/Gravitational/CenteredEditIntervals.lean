import SixBirdsBH.Replica.Gravitational.CenteredEditSign
import SixBirdsBH.Replica.Gravitational.CenteredEditCompact
import SixBirdsBH.Replica.Gravitational.CenteredEditSchedules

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


variable {s : Setup} {I U : Type*} {F G : U → I → RV} {K : U → I → I → ℂ}

variable {f : U → I → Action}

def moving (f : U → I → Action) (u : ℕ → U) (i : I) := along (fun t => f t i) u

theorem path_joint (s : Setup) (f : U → I → Action) (v : Edited.Side)
    (u : ℕ → U) (i : I × Bool) :
    path (fun t => joint s (f t) v) u i = joint s (moving f u) v i := by
  rcases i with ⟨i,_|_⟩ <;> rfl

theorem compact_preservation (h : ∀ i, AllTimes s (fun t => f t i))
    (bey : BeyTheorem24) (p : Bool) (C : U → I × Bool → I × Bool → ℂ)
    (hn : Tendsto n atTop atTop) (hd : ∀ j, 2 ≤ n j) :
    CompactData s (fun t => joint s (f t) .base) n C ↔
      CompactData s (fun t => joint s (f t) (side p)) n C := by
  refine compact_iff (fun u i => ?_) hn hd
  rw [path_joint,path_joint]
  exact sign_link (f:=moving f u) (fun i => h i u) bey p i

theorem compact_centered (h : ∀ i, AllTimes s (fun t => f t i))
    (bey : BeyTheorem24) (p : Bool) (i : I × Bool) :
    ∀ ε > 0, ∀ᶠ d in (atTop : Filter ℕ), ∀ t,
      (∫ w, ‖center (μ s d) (joint s (f t) (side p) i d) w -
        center (μ s d) (joint s (f t) .base i d) w‖^2 ∂μ s d) < ε := by
  classical
  intro ε hε
  let R (d : ℕ) (t : U) := ∫ w,
    ‖center (μ s d) (joint s (f t) (side p) i d) w -
      center (μ s d) (joint s (f t) .base i d) w‖^2 ∂μ s d
  by_cases hu : Nonempty U
  · let u (d : ℕ) := if he : ∃ t, ¬ R d t < ε then he.choose else Classical.choice hu
    have hz := sign_link (f:=moving f u) (fun j => h j u) bey p i
    rw [←path_joint,←path_joint] at hz
    have ht : Tendsto (fun d => R d (u d)) atTop (𝓝 0) := hz.near
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with d hd
    intro t
    by_contra hb
    have he : ∃ t, ¬ R d t < ε := ⟨t,hb⟩
    exact he.choose_spec (by simpa only [u,dif_pos he] using hd)
  exact .of_forall fun _ x => False.elim (hu ⟨x⟩)

#print axioms moving
#print axioms path_joint
#print axioms compact_preservation
#print axioms compact_centered
end SixBirdsBH.Replica.Gravitational.CenteredEdit
