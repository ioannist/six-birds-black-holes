import SixBirdsBH.Closure.Smoothness.RetimedInstalledReserves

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
variable {u v w d σ p h Y : ℝ}

/-- The fixed graph degree d in (3084) is chosen before the
clock. Inflate all three graph constants before using joint,
so even signed normalizations cannot mask the new charge. -/
structure Loaded (u v w D₀ a k : ℝ) extends Window u v w a k where
  degree : 0 ≤ D₀
  exponent : D₀*σ/p < 2

def together (u v w : ℝ) (hd : 0 ≤ d) (ha : 0 < a) (hak : a < k) (hk : k < 1/2) :
    Loaded u v w d a k := by
  let t := joint (|u|+d) |v| |w| ha hak hk
  have hh : t.σ+4*t.γ+u*t.γ+v*t.η+w*t.δ < 1/2 := by
    have hu := mul_le_mul_of_nonneg_right ((le_abs_self u).trans
      (le_add_of_nonneg_right hd)) t.g.le
    linarith [t.second,mul_le_mul_of_nonneg_right (le_abs_self v) t.e.le,
      mul_le_mul_of_nonneg_right (le_abs_self w) t.d.le]
  let r : Window u v w a k :=
    ⟨t.η,t.γ,t.δ,t.σ,t.ζ,t.p,t.e,t.g,t.d,t.s,t.slow,t.strict,
      t.first,hh,t.third,t.fourth,t.overlap,t.band⟩
  refine ⟨r,hd,?_⟩
  have hp := (le_max_left _ _).trans_lt t.band.1
  have hs : t.σ < t.γ := t.strict.trans (mul_lt_of_lt_one_left t.g (by linarith))
  change d*t.σ/t.p < 2
  rw [div_lt_iff₀ (by linarith [t.s] : 0 < t.p)]
  linarith [t.second,t.g,t.s,mul_le_mul_of_nonneg_left hs.le hd,
    mul_nonneg (abs_nonneg u) t.g.le,mul_nonneg (abs_nonneg v) t.e.le,
    mul_nonneg (abs_nonneg w) t.d.le]

def weight (h d σ p Y : ℝ) := Y^σ * min 1 (h^d*Y^(-p))

theorem crossing (hh : 0 < h) (hp : 0 < p) (d σ : ℝ) :
    weight h d σ p (h^(d/p)) = h^(d*σ/p) := by
  have he : h^d * (h^(d/p))^(-p) = 1 := by
    rw [← Real.rpow_mul hh.le,← Real.rpow_add hh,
      show d+d/p*(-p)=0 by field_simp; ring,Real.rpow_zero]
  rw [weight,he,min_self,mul_one,← Real.rpow_mul hh.le,
    show d/p*σ=d*σ/p by ring]

theorem all_ages (hh : 0 < h) (hy : 0 < Y) (hs : 0 < σ) (hp : σ < p) (d : ℝ) :
    weight h d σ p Y ≤ h^(d*σ/p) := by
  rcases le_total Y (h^(d/p)) with h₁ | h₂
  · have he := Real.rpow_le_rpow hy.le h₁ hs.le
    rw [← Real.rpow_mul hh.le,show d/p*σ=d*σ/p by ring] at he
    exact (mul_le_of_le_one_right (by positivity) (min_le_left _ _)).trans he
  · unfold weight
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
    have he := Real.rpow_le_rpow_of_nonpos (by positivity) h₂ (sub_nonpos.mpr hp.le)
    rw [← Real.rpow_mul hh.le] at he
    rw [mul_left_comm,← Real.rpow_add hy,← sub_eq_add_neg]
    refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ h^d)).trans_eq ?_
    rw [← Real.rpow_add hh]
    congr 1
    have hp' : 0 < p := hs.trans hp
    field_simp
    <;> ring

variable (t : Loaded u v w d a k)

theorem load_room : 4+d*t.σ/t.p ∈ Set.Ico (0:ℝ) 6 := by
  have hp := (le_max_left _ _).trans_lt t.band.1
  have hp' : 0 < t.p := by linarith [t.s]
  have hs := t.s
  have hd := t.degree
  exact ⟨by positivity,by linarith [t.exponent]⟩

def loadedList : Fin 8 → Piece :=
  Function.update (innerList true) 1 (.late _ (load_room t))

theorem correct : (loadedList t 1).power k = 4+d*t.σ/t.p ∧
    (loadedList t 1).decay k = 2/3-d*t.σ/(3*t.p) ∧
    0 < (loadedList t 1).decay k ∧
    ∀ i, i ≠ 1 → loadedList t i = innerList true i := by
  simp only [loadedList,Function.update_self,Piece.power,Piece.decay]
  exact ⟨trivial,by ring,by linarith [t.exponent],fun i hi => Function.update_of_ne hi _ _⟩
end Late
end Scale
end Source

#print axioms Source.Scale.Late.Loaded
#print axioms Source.Scale.Late.together
#print axioms Source.Scale.Late.weight
#print axioms Source.Scale.Late.crossing
#print axioms Source.Scale.Late.all_ages
#print axioms Source.Scale.Late.load_room
#print axioms Source.Scale.Late.loadedList
#print axioms Source.Scale.Late.correct
end SixBirdsBH.Closure.Smoothness.NarrowStation
