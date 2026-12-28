import SixBirdsBH.Replica.Gravitational.CenteredEditLink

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

def path (F : U → I → RV) (u : ℕ → U) (i : I) : RV :=
  fun d => F (u d) i d

/-- Schedules are indexed by actual dimension. Even if the size
sequence repeats a dimension it suffices to select one offending
time per dimension. -/
theorem uniformly {J : ℕ → U → ℂ} {b : U → ℂ} :
    TendstoUniformly (fun i => J (n i)) b atTop ↔
      ∀ u : ℕ → U, Tendsto (fun i => J (n i) (u (n i)) - b (u (n i))) atTop (𝓝 0) := by
  classical
  rw [Metric.tendstoUniformly_iff]
  constructor
  · intro h u
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h ε hε] with i hi
    rw [dist_zero_right,←dist_eq_norm,dist_comm]
    exact hi _
  intro h ε hε
  by_cases hu : Nonempty U
  · let u (d : ℕ) := if he : ∃ t, ¬ dist (b t) (J d t) < ε then
      he.choose else Classical.choice hu
    filter_upwards [Metric.tendsto_nhds.mp (h u) ε hε] with i hi
    rw [dist_zero_right,←dist_eq_norm,dist_comm] at hi
    intro x
    by_contra hb
    have he : ∃ t, ¬ dist (b t) (J (n i) t) < ε := ⟨x,hb⟩
    exact he.choose_spec (by simpa only [u,dif_pos he] using hi)
  exact .of_forall fun _ x => False.elim (hu ⟨x⟩)

#print axioms path
#print axioms uniformly
end SixBirdsBH.Replica.Gravitational.CenteredEdit
