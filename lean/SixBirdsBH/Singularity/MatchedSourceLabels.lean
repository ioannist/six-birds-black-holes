import SixBirdsBH.Singularity.MatchedSourceSites

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

variable {D : Type*} [TopologicalSpace D]
structure Physical (D : Type*) [TopologicalSpace D] (g j R T : D → Form) (κ : ℝ) where
  inverse : ∀ x, j x * g x = 1
  coupling : κ ≠ 0
  regular : Continuous g
  dual : Continuous j
  curvature : Continuous R
  known : Continuous T
  J : D → Form
  U : D → Form
  chart : Continuous J
  back : Continuous U
  left : ∀ x, U x * J x = 1
  right : ∀ x, J x * U x = 1
  regions : ∀ x, Regions (g x) (R x) (rev (g x) (j x) (κ • T x))
  weighted : ∀ i, Continuous fun x => (regions x).w i * (regions x).p i

namespace Physical
variable {g j R T : D → Form} {κ : ℝ} (a : Physical D g j R T κ)
def P (x : D) := (a.regions x).shift
def K (x : D) := kinetic (g x) (remainder (g x) (j x) (R x) (T x) κ) (a.P x)
def coeff (x : D) := (a.U x)ᵀ * a.K x * a.U x
def pull (x : D) := (a.J x)ᵀ*a.coeff x*a.J x

theorem shift : Continuous a.P := by
  unfold P Regions.shift
  exact continuous_finset_sum _ fun i _ => a.weighted i

theorem physical : Continuous a.K := by
  have ht : Continuous (fun x => κ • T x) := continuous_const.smul a.known
  have hz : Continuous (fun x => (j x*(κ • T x)).trace/2) :=
    (a.dual.matrix_mul ht).matrix_trace.div_const _
  exact (a.curvature.sub (ht.sub (hz.smul a.regular))).add (a.shift.smul a.regular)

theorem labels_cont : Continuous a.coeff :=
  (a.back.matrix_transpose.matrix_mul a.physical).matrix_mul a.back

theorem original (x : D) : a.pull x = a.K x := fixed_labels _ _ _ (a.left x)

theorem returned (id : Shoulder.Contract) (x : D) :
    Positive (a.coeff x) ∧ a.pull x = a.K x ∧
    rev (g x) (j x) (R x) =
      κ • (T x + κ⁻¹ • material (g x) (j x) (a.pull x) (a.P x)) := by
  refine ⟨labels ((a.regions x).paid id) _ _ (a.right x),a.original x,?_⟩
  rw [a.original]
  exact pointwise (a.inverse x) _ _ (a.P x) a.coupling

theorem pulled : Continuous a.pull := by
  simp_rw [funext a.original]
  exact a.physical
end Physical

#print axioms Physical.shift
#print axioms Physical.physical
#print axioms Physical.labels_cont
#print axioms Physical.original
#print axioms Physical.returned
#print axioms Physical.pulled
end SixBirdsBH.Singularity.MatchedSource
