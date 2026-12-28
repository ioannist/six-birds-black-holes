import SixBirdsBH.Closure.Smoothness.RetimedScaleApplied
import SixBirdsBH.Closure.Smoothness.RetimedScaleShield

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

/-- Rates of the actual evaluated source terms in the common width chart. -/
inductive Piece
  | absolute | smoothSwitch | rank | affine | active | aged | oldMixed
  | compactSwitch | lateAffine | late (d : ℝ) (hd : d ∈ Set.Ico (0:ℝ) 6)

def Piece.power (k : ℝ) : Piece → ℝ
  | .absolute => 0
  | .smoothSwitch => 9/2
  | .rank => (11+k)/2
  | .affine => 5
  | .active => 4
  | .aged => 7/2
  | .oldMixed => 1
  | .compactSwitch => 2
  | .lateAffine => 11/2
  | .late d _ => d

def Piece.decay (k : ℝ) : Piece → ℝ
  | .absolute => 2
  | .smoothSwitch => 1/2
  | .rank => (1-k)/6
  | .affine => 1/3
  | .active => 2/3
  | .aged => 5/6
  | .oldMixed => 5/3
  | .compactSwitch => 4/3
  | .lateAffine => 1/6
  | .late d _ => (6-d)/3

theorem Piece.rates (i : Piece) (hk : k ∈ Set.Ioo (0:ℝ) 1) :
    0 ≤ i.power k ∧ 0 < i.decay k ∧ (1/3)*i.power k+i.decay k=2 := by
  cases i <;> simp only [power,decay]
  case late d hd =>
    exact ⟨hd.1,by linarith [hd.2],by ring⟩
  all_goals exact ⟨by linarith [hk.1],by linarith [hk.2],by ring⟩

theorem Piece.normalize (i : Piece) (hk : k ∈ Set.Ioo (0:ℝ) 1)
    (hm : 0 < M) (hh : 0 < H) (h : 0 ≤ a) (ha : a ≤ H*M^(1/3:ℝ)) :
    a ^ i.power k / M^2 ≤ H ^ i.power k / M ^ i.decay k := by
  have ht := Real.rpow_le_rpow h ha (i.rates hk).1
  rw [Real.mul_rpow hh.le (by positivity),← Real.rpow_mul hm.le] at ht
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ M^i.decay k)).trans_eq ?_
  rw [mul_assoc,← Real.rpow_add hm,(i.rates hk).2.2,Real.rpow_two]

structure Envelope where
  term : Piece
  logpower : ℝ
  longScale : ℝ
  high : ℝ
  hm : 0 ≤ longScale
  hh : 0 ≤ high

namespace Envelope
variable (e : Envelope)

def bill (hk : k ∈ Set.Ioo (0:ℝ) 1) (hh : 0 < H) : Charge :=
  ⟨e.logpower,e.longScale,0,e.high*H^e.term.power k,e.term.decay k,(e.term.rates hk).2.1,
    e.hm,le_rfl,mul_nonneg e.hh (Real.rpow_nonneg hh.le _)⟩

def raw (k ℓ M B : ℝ) :=
  (e.longScale+e.high*(M/B)^e.term.power k)*L ℓ M^e.logpower/M^2

theorem convert (hk : k ∈ Set.Ioo (0:ℝ) 1) (hm : 0 < M) (hh : 0 < H)
    (B : ℝ → ℝ) (hb : 0 < B M) (hw : M/B M ≤ H*M^(1/3:ℝ))
    {t : ℝ} (ht : t ≤ share N c) :
    t+e.raw k ℓ M (B M) ≤ (e.bill hk hh).price N c ℓ (fun m => m/B m) M := by
  have hf := e.term.normalize hk hm hh (div_nonneg hm.le hb.le) hw
  have hu := mul_le_mul_of_nonneg_left hf
    (mul_nonneg e.hh (show 0 ≤ L ℓ M^e.logpower by unfold L; positivity))
  rw [Charge.unfold_price]
  simp only [raw,bill,zero_mul,add_zero]
  have hc := add_le_add (add_le_add_left ht
    (e.longScale*L ℓ M^e.logpower/M^2)) hu
  convert hc using 1 <;> ring
end Envelope

/-- Exact conversion of the compact active collars and the late
    square-root loss in (AI.5), with delta = B/M. -/
theorem compact_power {B : ℝ} (hb : 0 < B) (hm : 0 < M) (k : ℝ) :
    M^2/B^4 = (M/B)^Piece.active.power k/M^2 ∧
    M^2/B^4 * Real.sqrt (B/M) = (M/B)^Piece.aged.power k/M^2 := by
  have he : (M/B)^Piece.active.power k = (M/B)^4 := by
    change (M/B)^(4:ℝ) = _
    norm_cast
  have hi : B/M = (M/B)⁻¹ := by rw [inv_div]
  have hw : M^2/B^4 = (M/B)^Piece.active.power k/M^2 := by
    rw [he]; field_simp
  refine ⟨hw,?_⟩
  rw [hw,Real.sqrt_eq_rpow,hi,Real.inv_rpow (by positivity),← Real.rpow_neg (by positivity),
    div_mul_eq_mul_div,← Real.rpow_add (by positivity)]
  norm_num [Piece.power]

theorem rank_endpoint : Piece.rank.decay 1 = 0 := by norm_num [Piece.decay]
end Scale
end Source

#print axioms Source.Scale.Piece.power
#print axioms Source.Scale.Piece.decay
#print axioms Source.Scale.Piece.rates
#print axioms Source.Scale.Piece.normalize
#print axioms Source.Scale.Envelope.bill
#print axioms Source.Scale.Envelope.raw
#print axioms Source.Scale.Envelope.convert
#print axioms Source.Scale.compact_power
#print axioms Source.Scale.rank_endpoint
end SixBirdsBH.Closure.Smoothness.NarrowStation
