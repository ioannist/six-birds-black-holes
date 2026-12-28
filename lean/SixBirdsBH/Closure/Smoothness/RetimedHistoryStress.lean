import SixBirdsBH.Closure.Smoothness.RetimedHistoryTransfer
import SixBirdsBH.Closure.Smoothness.RetimedWard

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsBH.Singularity.MatchedSource MeasureTheory
variable {X S W V : Type*} {D I : Type} [Fintype I] [DecidableEq I]

/-- At each chart cutoff use both orders on the finite list of
    pulled-back rows, not just the null or trace-free components.
    c includes the same subtraction, rest, clock and support pieces. -/
def stress {K : Type} [Fintype K] (r : K → D) (c : Form)
    (a : K → Fin 4 → Fin 4 → ℂ) (b : K → K → Fin 4 → Fin 4 → ℂ)
    (m : Moments D) : Form := fun i j =>
  c i j + (∑ e, a e i j * m.one (r e)).re +
          (∑ e, ∑ u, b e u i j * m.two (r e) (r u)).re

variable {K : Type} [Fintype K]
theorem finite_stress
    (l : X → List (Moments D → Moments D)) (m : X → Moments D)
    (v : W → X → Moments D) (h : ∀ w x, History D I (l x) (m x) (v w x))
    (r : X → K → D) (c : X → Form) (a : X → K → Fin 4 → Fin 4 → ℂ)
    (b : X → K → K → Fin 4 → Fin 4 → ℂ) (j k : W) :
    (fun x => stress (r x) (c x) (a x) (b x) (v j x)) =
    fun x => stress (r x) (c x) (a x) (b x) (v k x) :=
  contracted l m v h (fun x => stress (r x) (c x) (a x) (b x)) j k

/-- The regulator sizes may vary. Only the common graph-moment
    limits on the actual field are needed, entry by entry. -/
theorem remove_charts (l : Filter S) [NeBot l] (v : S → W → X → Form)
    (h : ∀ s j k, v s j = v s k) (T : W → X → Form)
    (ht : ∀ j x i t, Tendsto (fun s => v s j x i t) l (𝓝 (T j x i t)))
    (j k : W) : T j = T k := by
  funext x
  ext i t
  have he : (fun s => v s j x i t) = (fun s => v s k x i t) := by
    funext s
    rw [h s j k]
  have ha := ht j x i t
  rw [he] at ha
  exact tendsto_nhds_unique ha (ht k x i t)

theorem all_forces [MeasurableSpace X] {μ : Measure X}
    (T : W → X → Form) (same_tensor : ∀ j k, T j = T k)
    {g j R : X → Form} {p w : X → ℝ} {κ : ℝ} (δ : V → X → Form)
    (hi : ∀ x, j x * g x = 1) (hk : κ ≠ 0) (b : W)
    (ht : ∀ v, Integrable (fun x => pairs (w x) (δ v x) (T b x)) μ)
    (hs : ∀ v, Integrable (fun x => pairs (w x) (δ v x)
      (tensor g j R (T b) κ p x)) μ)
    (hb : ∀ v, weak μ w (δ v) (ein g j R) = 0)
    (J : W → V → ℝ)
    (hw : ∀ k v, weak μ w (δ v) (T k) = J k v) :
    ∀ k, J k = J b ∧ ∀ v, weak μ w (δ v) (tensor g j R (T b) κ p) = -J k v := by
  have hh := forces (T:=T b) δ hi hk ht hs hb (J b) (hw b)
  intro k
  have he : J k = J b := by
    funext v
    rw [← hw k,← hw b,same_tensor k b]
  exact ⟨he,by rw [he]; exact hh⟩
end Source

#print axioms Source.finite_stress
#print axioms Source.remove_charts
#print axioms Source.all_forces
end SixBirdsBH.Closure.Smoothness.NarrowStation
