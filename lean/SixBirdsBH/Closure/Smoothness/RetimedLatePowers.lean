import SixBirdsBH.Closure.Smoothness.RetimedRankCharges

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsBH.Singularity.MatchedSource SixBirdsBH.Singularity.MatchedSource.Sphere
open SixBirdsBH.Singularity.MatchedHistory SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
open Retimed SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R]
namespace Scale
variable {W D M a c γ C r k z H ℓ : ℝ} {T : Form} {N : ℕ}

namespace Late
variable {p σ : ℝ}

def window (k σ p : ℝ) :=
  max (3/2+σ) (max (1+2*k) (4/3+k)) < p ∧ p < 2

theorem choose (hσ : 0 < σ) (ha : σ < a) (hak : a < k) (hk : k < 1/2) :
    ∃ p, window k σ p := by
  have hh : max (3/2+σ) (max (1+2*k) (4/3+k)) < 2 := by
    simp only [max_lt_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  exact exists_between hh

def top (k σ p : ℝ) :=
  let β := (3:ℝ)/4
  max (7/2+β*(5/2+k)) (max (7-β*(p-k)) (max (6-β*(p-1-k))
    (max (6-β*(p-1-(k+σ)/2)) (max (11/2) (6-β/2)))))

theorem room (hs : 0 < σ) (hl : σ < k) (hk : k < 1/2) (h : window k σ p) :
    top k σ p ∈ Set.Ico (0:ℝ) 6 := by
  unfold window at h
  simp only [max_lt_iff] at h
  obtain ⟨⟨h₁,h₂,h₃⟩,hp⟩ := h
  constructor
  · exact le_trans (by linarith : 0 ≤ 7/2+(3:ℝ)/4*(5/2+k)) (le_max_left _ _)
  simp only [top,max_lt_iff]
  exact ⟨by linarith,by linarith,by linarith,by linarith,by norm_num,by norm_num⟩

theorem late_cost (hs : 0 < σ) (hl : σ < k) (hk : k < 1/2) (h : window k σ p)
    (hm : 0 < M) (hh : 0 < H) (hu : 0 ≤ a) (ha : a ≤ H*M^(1/3:ℝ)) :
    0 < (6-top k σ p)/3 ∧ a^(top k σ p)/M^2 ≤
      H^(top k σ p)/M^((6-top k σ p)/3) := by
  have he := room hs hl hk h
  exact ⟨by linarith [he.2], (Piece.late _ he).normalize
    (show k ∈ Set.Ioo (0:ℝ) 1 from ⟨hs.trans hl,by linarith⟩) hm hh hu ha⟩

/-- True late affine and compact powers, and both outer age exponents. -/
theorem ages (hs : 0 < σ) (hl : σ < k) (hk : k < 1/2) (h : window k σ p)
    {t : ℝ} (ht : 1 ≤ t) :
    t^(3/2+σ-p) ≤ 1 ∧ t^(σ-p/2) ≤ 1 ∧
    t^(1+(k+σ)/2-p) ≤ 1 ∧ t^(1+k-p) ≤ 1 := by
  unfold window at h
  simp only [max_lt_iff] at h
  obtain ⟨⟨h₁,h₂,h₃⟩,hp⟩ := h
  exact ⟨Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith),
    Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith),
    Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith),
    Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)⟩

theorem critical (hm : 0 < M) :
    (M^(1/3:ℝ))^(6:ℝ)/M^2 = 1 := by
  rw [← Real.rpow_mul hm.le,show (1:ℝ)/3*6=2 by norm_num,Real.rpow_two,div_self (by positivity)]
end Late
end Scale
end Source

#print axioms Source.Scale.Late.choose
#print axioms Source.Scale.Late.top
#print axioms Source.Scale.Late.room
#print axioms Source.Scale.Late.late_cost
#print axioms Source.Scale.Late.ages
#print axioms Source.Scale.Late.critical
end SixBirdsBH.Closure.Smoothness.NarrowStation
