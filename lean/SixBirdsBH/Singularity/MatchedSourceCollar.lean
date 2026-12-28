import SixBirdsBH.Singularity.MatchedSourceNorm

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

variable {c t x y r s q p : ℝ} {g R E : Form}

/-- Distinct normalized rows, including physical cross terms. -/
structure Charges (E : Form) (c : ℝ) where
  n : ℕ
  fields : Fin n → Form
  radii : Fin n → ℝ
  actual : E = ∑ i, fields i
  norm : ∀ i, ∑ j, ∑ k, fields i j k ^ 2 ≤ radii i ^ 2
  nonneg : ∀ i, 0 ≤ radii i
  total : ∑ i, radii i ≤ c

theorem Charges.debit (a : Charges E c) : Price E c := by
  have hh := Cost.finite a.fields a.radii (fun i => ⟨a.nonneg i,a.norm i⟩) a.total
  exact Eq.mp (congrArg (fun T => Price T c) a.actual.symm) hh

theorem compact_pad (hc : 0 < c)
    (floor : ∀ v, c*dotProduct v v ≤ test (kinetic g R p) v)
    (a : Charges E (c/2)) : Positive (kinetic g (R-E) p) :=
  compact _ _ _ _ _ hc floor a.debit

/-- Only geometric hypotheses enter on the right. The same full
E is charged at the same rate on each active side of the collar. -/
theorem train_pad (hc : 0 < c) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (radial : c/4 ≤ (r+s)/2-c/2-|y|)
    (flux : y^2/((r+s)/2-c/2) ≤ c/4)
    (angular : 15*c/8-c/4 ≤ r+x)
    (bg : t < 1 → ∀ v, c/2*dotProduct v v ≤ test (kinetic eta (spherical r y s x) p) v)
    (a : Charges E (c/4)) :
    Positive (kinetic eta (spherical r y s x-E) (t*upper r y s c + (1-t)*p)) := by
  have h : 0 < (r+s)/2-c/2 := by linarith [abs_nonneg y]
  apply shared ht ht'
  · intro _
    apply charged_train hc (by linarith) _ (by linarith) a.debit
    linarith only [(div_le_iff₀ h).mp flux]
  · intro h'
    exact compact_pad (by positivity : 0 < c/2) (bg h') (by rwa [show c/2/2=c/4 by ring])

/-- On a diagonal static background both the time and spatial
signs have to hold for the very same potential. -/
theorem static_floor (ha : c ≤ r-p) (hb : c ≤ s+p) (hx : c ≤ x+p) (v : Vec) :
    c*dotProduct v v ≤ test (kinetic eta (spherical r 0 s x) p) v := by
  simp [kinetic,test,eta,spherical,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg (v 0)),
    mul_le_mul_of_nonneg_right hb (sq_nonneg (v 1)),
    mul_le_mul_of_nonneg_right hx (sq_nonneg (v 2)),
    mul_le_mul_of_nonneg_right hx (sq_nonneg (v 3))]

#print axioms Charges.debit
#print axioms compact_pad
#print axioms train_pad
#print axioms static_floor
end SixBirdsBH.Singularity.MatchedSource
