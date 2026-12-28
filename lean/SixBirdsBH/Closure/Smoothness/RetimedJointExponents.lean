import SixBirdsBH.Closure.Smoothness.RetimedPhysicalDilation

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
/-- Simultaneous (2344), (1417) and (AP.1). B, D and K in this
    declaration are fixed graph orders and are not dilation variables. -/
structure Window (B D K a k : ℝ) where
  η : ℝ
  γ : ℝ
  δ : ℝ
  σ : ℝ
  ζ : ℝ
  p : ℝ
  e : 0 < η
  g : 0 < γ
  d : 0 < δ
  s : 0 < σ
  slow : σ < a
  strict : σ < a*γ
  first : σ+4*γ+4*δ < η
  second : σ+4*γ+B*γ+D*η+K*δ < 1/2
  third : σ+7*γ < p
  fourth : 4*δ+4*γ < 1/2
  overlap : σ/a < ζ ∧ ζ < γ
  band : window k σ p

def joint (B D K : ℝ) (ha : 0 < a) (hak : a < k) (hk : k < 1/2) :
    Window B D K a k := by
  let η := 1/(16*(|D| + 1))
  have he : 0 < η := by unfold η; positivity
  have he' : (|D| + 1)*η = 1/16 := by unfold η; field_simp
  have he₀ := mul_nonneg (abs_nonneg D) he.le
  let γ := η/(32 + |B| + |K|)
  have hg : 0 < γ := by unfold γ; positivity
  have hg' : (32 + |B| + |K|)*γ = η := by unfold γ; field_simp
  have hb := mul_nonneg (abs_nonneg B) hg.le
  have hc := mul_nonneg (abs_nonneg K) hg.le
  have hγ : γ < 1 := by linarith
  let σ := a*γ/2
  have hs : 0 < σ := by unfold σ; positivity
  have hsa : σ < a := by
    unfold σ
    linarith [mul_lt_mul_of_pos_left hγ ha]
  have hsg : σ < γ := by
    unfold σ
    linarith [mul_lt_mul_of_pos_right (show a < 1 by linarith) hg]
  let hw := choose hs hsa hak hk
  let p := Classical.choose hw
  have hp : window k σ p := Classical.choose_spec hw
  have hple := (lt_max_of_lt_left (show 1 < 3/2+σ by linarith) :
    1 < max (3/2+σ) (max (1+2*k) (4/3+k))).trans hp.1
  refine ⟨η,γ,γ,σ,3*γ/4,p,he,hg,hg,hs,hsa,?_,?_,?_,?_,?_,?_,hp⟩
  · unfold σ
    linarith [mul_pos ha hg]
  · linarith
  · linarith [mul_le_mul_of_nonneg_right (le_abs_self B) hg.le,
      mul_le_mul_of_nonneg_right (le_abs_self K) hg.le,
      mul_le_mul_of_nonneg_right (le_abs_self D) he.le]
  · linarith
  · linarith
  · rw [div_lt_iff₀ ha]
    unfold σ
    constructor <;> linarith [mul_pos ha hg]

theorem overlap_test {σ γ : ℝ} (ha : 0 < a) (h : a*γ ≤ σ) :
    ¬ ∃ ζ, σ/a < ζ ∧ ζ < γ := by
  rintro ⟨ζ,hs,hg⟩
  rw [div_lt_iff₀ ha] at hs
  linarith [mul_lt_mul_of_pos_left hg ha]
end Late
end Scale
end Source

#print axioms Source.Scale.Late.Window
#print axioms Source.Scale.Late.joint
#print axioms Source.Scale.Late.overlap_test
end SixBirdsBH.Closure.Smoothness.NarrowStation
