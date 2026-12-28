import SixBirdsBH.Closure.Smoothness.TrainRows
import SixBirdsBH.Closure.Smoothness.FourDHistoryReadouts

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

open FourDReadouts

def pitch (a : ℝ) := a ^ k13BetaTr
def radius (a : ℝ) := a ^ k13GammaTr
def scale (a : ℝ) := a ^ (4*k13GammaTr-k13BetaTr)

theorem power {a : ℝ} (ha : 0 < a) : scale a = (radius a)^4 / pitch a := by
  rw [scale,radius,pitch,Real.rpow_sub ha,mul_comm,show k13GammaTr*4 =
    k13GammaTr*(↑(4:ℕ):ℝ) by norm_num,Real.rpow_mul_natCast ha.le]

theorem radii {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) :
    0 < pitch a ∧ pitch a ≤ radius a ∧ radius a ≤ 1 := by
  have hp := ha.1
  refine ⟨Real.rpow_pos_of_pos hp _,Real.rpow_le_rpow_of_exponent_ge hp ha.2 ?_,
    Real.rpow_le_one hp.le ha.2 ?_⟩ <;> norm_num [k13BetaTr,k13GammaTr]

theorem small : Tendsto pitch (𝓝[>] 0) (𝓝 0) := by
  have h := (Real.continuous_rpow_const (by norm_num [k13BetaTr] : 0 ≤ k13BetaTr)).continuousAt
    (x:=(0:ℝ))
  have h' := h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simpa only [pitch,Real.zero_rpow (by norm_num [k13BetaTr] : k13BetaTr ≠ 0)] using h'

theorem grows {c : ℝ} (hc : 0 < c) : Tendsto (fun a => c*scale a) (𝓝[>] 0) atTop :=
  (fourD_tied_exponents_k13_and_asymptotics 1 c 1 zero_lt_one hc zero_lt_one).2.2.2.1

structure Prices where
  A : ℝ
  l : ℝ
  u : ℝ
  η : ℝ
  C : ℝ
  k : ℕ
  length : 0 < A
  lo : 0 < l
  wide : l ≤ u
  born : 0 < η
  price : 1 ≤ C

namespace Prices
variable (p : Prices)
def width := 2*(p.A+1)*(p.u+1)
def cost := 8*p.C + 8*p.C*(1+p.C)+4*(p.k:ℝ)*p.C
def c₄ := p.A*p.l*p.η/64
def star := p.c₄/p.C

theorem signs : 0 < p.C ∧ 0 < p.width ∧ 0 < p.c₄ ∧ 0 < p.star := by
  have hC := zero_lt_one.trans_le p.price
  have hl := p.lo
  have hu := hl.trans_le p.wide
  have hA := p.length
  have hb := p.born
  unfold star c₄ width
  exact ⟨hC,by positivity,by positivity,by positivity⟩

def Fits (a : ℝ) :=
  a ∈ Ioc (0:ℝ) 1 ∧ p.C*pitch a ≤ 1/8 ∧
  2*p.width*(p.C*pitch a) ≤ 1 ∧
  p.cost ≤ 8*(p.c₄*scale a) ∧ 4 ≤ p.c₄*scale a ∧ p.width*p.C^2 ≤ p.c₄*scale a

theorem fits : ∀ᶠ a in 𝓝[>] (0:ℝ), p.Fits a := by
  have h := grows p.signs.2.2.1
  have hp := small.const_mul p.C
  rw [mul_zero] at hp
  have hd := hp.const_mul (2*p.width)
  rw [mul_zero] at hd
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
    hp.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)),
    hd.eventually (gt_mem_nhds zero_lt_one),
    h.eventually (eventually_ge_atTop (p.cost/8)),
    h.eventually (eventually_ge_atTop 4),
    h.eventually (eventually_ge_atTop (p.width*p.C^2))] with a ha hb hc hd he hf
  exact ⟨⟨ha.1,ha.2.le⟩,hb.le,hc.le,by linarith,he,hf⟩
end Prices

#print axioms power
#print axioms radii
#print axioms small
#print axioms grows
#print axioms Prices.signs
#print axioms Prices.fits
end SixBirdsBH.Closure.Smoothness.CompactReader
