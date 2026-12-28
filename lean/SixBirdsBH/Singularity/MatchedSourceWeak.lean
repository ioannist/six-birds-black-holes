import SixBirdsBH.Singularity.MatchedSourceVariation

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

open MeasureTheory
variable {D : Type*} [MeasurableSpace D] {μ : Measure D}
variable {g j R T : D → Form} {p w : D → ℝ} {κ : ℝ}

def weak (μ : Measure D) (w : D → ℝ) (δ T : D → Form) :=
  ∫ x, pairs (w x) (δ x) (T x) ∂μ
def tensor (g j R T : D → Form) (κ : ℝ) (p : D → ℝ) :=
  fun x => support (g x) (j x) (R x) (T x) κ (p x)
def ein (g j R : D → Form) := fun x => rev (g x) (j x) (R x)

/-- Compact test density and all metric and Lie test directions.
The two integrability premises concern the actual two tensors. -/
theorem weak_equation (hi : ∀ x, j x * g x = 1) (hk : κ ≠ 0) (δ : D → Form)
    (ht : Integrable (fun x => pairs (w x) (δ x) (T x)) μ)
    (hs : Integrable (fun x => pairs (w x) (δ x) (tensor g j R T κ p x)) μ) :
    weak μ w δ (ein g j R) =
      κ * (weak μ w δ T + weak μ w δ (tensor g j R T κ p)) := by
  unfold weak
  rw [← integral_add ht hs,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [ein, tensor]
  rw [pointwise (hi x) (R x) (T x) (p x) hk,adds]

/-- Ward and Bianchi are the physical inputs on the same inverse
label chart. The force returned is on every original test variation. -/
theorem forces {V : Type*} (δ : V → D → Form)
    (hi : ∀ x, j x * g x = 1) (hk : κ ≠ 0)
    (ht : ∀ v, Integrable (fun x => pairs (w x) (δ v x) (T x)) μ)
    (hs : ∀ v, Integrable (fun x => pairs (w x) (δ v x) (tensor g j R T κ p x)) μ)
    (hb : ∀ v, weak μ w (δ v) (ein g j R) = 0)
    (J : V → ℝ) (hw : ∀ v, weak μ w (δ v) T = J v) :
    ∀ v, weak μ w (δ v) (tensor g j R T κ p) = - J v := by
  intro v
  have he := weak_equation hi hk (δ v) (ht v) (hs v)
  rw [hb,hw] at he
  linarith only [((mul_eq_zero.mp he.symm).resolve_left hk)]

#print axioms weak_equation
#print axioms forces
end SixBirdsBH.Singularity.MatchedSource
