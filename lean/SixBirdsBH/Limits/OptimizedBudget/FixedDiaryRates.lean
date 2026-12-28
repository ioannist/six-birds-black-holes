import SixBirdsBH.Limits.OptimizedBudget.MeanGrowth
import SixBirdsBH.Limits.OptimizedBudget.VolumeRate

/-! Direct scalar rates for FIXED finite diary-row count at extensive formation.
The lower entropy and upper Chebyshev envelopes are explicit finite formulas.
Their limits are earned from the size/time/blank/budget regimes, without any
probability, counting, variance or optimized-budget convergence premise. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget.FixedDiaryRates

/-- Fixed Gram-carrier penalty, independent of physical size. -/
def carrierPenalty (ell : ℕ) : ℝ := (2 : ℝ)^(ell*(ell+1)/2)

def lowerEntropyEnvelope (ell h z b : ℕ) : ℝ :=
  carrierPenalty ell*(2 : ℝ)^(ell*z)/((4 : ℝ)^ell)^h*((h : ℝ)+1)*
    Real.exp ((h : ℝ)*Real.qaryEntropy (4^ell) ((b : ℝ)/h))

def chebyshevEnvelope (ell N h : ℕ) (epsilon : ℝ) : ℝ :=
  carrierPenalty ell*((h : ℝ)*((4 : ℝ)^ell-1)/((4 : ℝ)^ell)^2)/(epsilon*(N : ℝ))^2

/-- Actual qary entropy maximum, derived for every finite alphabet q>=2.
This is scalar normalization, not a supplied entropy or profile law. -/
private theorem qary_peak (q : ℕ) (hq : 2≤q) :
    Real.qaryEntropy q (1-1/(q : ℝ))=Real.log (q : ℝ) := by
  have hqpos : (0 : ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hqge : (2 : ℝ)≤q := by exact_mod_cast hq
  have hqm : (0 : ℝ)<(q : ℝ)-1 := by linarith
  have hcast : ((q-1 : ℤ) : ℝ)=(q : ℝ)-1 := by
    push_cast <;> rfl
  have hx : (1-1/(q : ℝ))=((q : ℝ)-1)/q := by
    field_simp [ne_of_gt hqpos]
  have hc : 1-(1-1/(q : ℝ))=1/(q : ℝ) := by ring
  have hl : Real.log (1-1/(q : ℝ))=Real.log ((q : ℝ)-1)-Real.log (q : ℝ) := by
    rw [hx,Real.log_div (ne_of_gt hqm) (ne_of_gt hqpos)]
  have hi : Real.log (1-(1-1/(q : ℝ)))= -Real.log (q : ℝ) := by
    rw [hc]
    simp
  simp only [Real.qaryEntropy,Real.binEntropy,Real.log_inv]
  rw [hcast,hl,hi]
  field_simp [ne_of_gt hqpos]
  <;> ring

private theorem qary_before_peak (ell : ℕ) (hell : 0<ell) (x : ℝ)
    (hx : 0<x) (hxTop : x<1-1/(4 : ℝ)^ell) :
    Real.qaryEntropy (4^ell) x<Real.log ((4 : ℝ)^ell) := by
  have hq : 2≤(4 : ℕ)^ell := by
    have hh : (4 : ℕ)≤4^ell := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1≤(4 : ℕ)) (by omega : 1≤ell)
    omega
  have hcap : (0 : ℝ)≤1-1/((4^ell : ℕ) : ℝ) := by
    have hq' : (2 : ℝ)≤((4^ell : ℕ) : ℝ) := by exact_mod_cast hq
    have hd : 0<((4^ell : ℕ) : ℝ) := by linarith
    have hi : 1/((4^ell : ℕ) : ℝ)≤1 := (div_le_one hd).mpr (by linarith)
    linarith
  have ht : x<1-1/((4^ell : ℕ) : ℝ) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hxTop
  have he := (Real.qaryEntropy_strictMonoOn (q:=4^ell) hq)
    ⟨hx.le,ht.le⟩ ⟨hcap,le_rfl⟩ ht
  rw [qary_peak (4^ell) hq] at he
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using he

private theorem lower_envelope_pos (ell h z b : ℕ) : 0<lowerEntropyEnvelope ell h z b := by
  unfold lowerEntropyEnvelope carrierPenalty
  positivity

private theorem lower_log_identity (ell h z b : ℕ) :
    Real.log (lowerEntropyEnvelope ell h z b)=
      Real.log (carrierPenalty ell)+(ell : ℝ)*(z : ℝ)*Real.log 2-
        (h : ℝ)*Real.log ((4 : ℝ)^ell)+Real.log ((h : ℝ)+1)+
        (h : ℝ)*Real.qaryEntropy (4^ell) ((b : ℝ)/h) := by
  have hcarrier : 0<carrierPenalty ell := by unfold carrierPenalty; positivity
  unfold lowerEntropyEnvelope
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by unfold carrierPenalty; positivity) (by positivity)]
  simp only [Real.log_exp,Real.log_pow,Nat.cast_mul]
  <;> ring

/-- Fixed-row entropy envelope vanishes below its actual qary support peak.
Only regimes of the original integer parameters are inputs. The logarithmic
rate and its strictly negative sign are both derived. -/
theorem lower_entropy_envelope_limit (ell : ℕ) (hell : 0<ell)
    (N h z b : ℕ→ℕ) (tau beta : ℝ)
    (hN : Tendsto N atTop atTop) (hle : ∀j,h j≤N j) (htau : tau<1)
    (hh : Tendsto (fun j=>(h j : ℝ)/(N j : ℝ)) atTop (𝓝 (1-tau)))
    (hz : Tendsto (fun j=>(z j : ℝ)/(N j : ℝ)) atTop (𝓝 0))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta))
    (hbeta : 0<beta) (hbetaTop : beta<(1-1/(4 : ℝ)^ell)*(1-tau)) :
    Tendsto (fun j=>lowerEntropyEnvelope ell (h j) (z j) (b j)) atTop (𝓝 0) := by
  have ha : 0<1-tau := sub_pos.mpr htau
  have hhp : ∀ᶠ j in atTop,0<h j := by
    filter_upwards [hh.eventually (lt_mem_nhds ha)] with j hj
    by_contra hn
    have he : h j=0 := Nat.eq_zero_of_not_pos hn
    simp [he] at hj
  have hratio : Tendsto (fun j=>(b j : ℝ)/(h j : ℝ)) atTop (𝓝 (beta/(1-tau))) := by
    have hr := hb.div hh (ne_of_gt ha)
    apply hr.congr'
    filter_upwards [hN.eventually_ge_atTop 1,hhp] with j hj hph
    have hn : (N j : ℝ)≠0 := by exact_mod_cast (show N j≠0 by omega)
    have hhj : (h j : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hph
    change ((b j : ℝ)/(N j : ℝ))/((h j : ℝ)/(N j : ℝ))=(b j : ℝ)/(h j : ℝ)
    field_simp [hn,hhj]
  have hent := ((Real.qaryEntropy_continuous (q:=4^ell)).tendsto (beta/(1-tau))).comp hratio
  have hpoly := polynomial_log_rate N h hN hle
  have hinv : Tendsto (fun j=>(N j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hc : Tendsto (fun j=>Real.log (carrierPenalty ell)/(N j : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hinv.const_mul (Real.log (carrierPenalty ell))
  let gamma : ℝ := (1-tau)*(Real.qaryEntropy (4^ell) (beta/(1-tau))-Real.log ((4 : ℝ)^ell))
  have hraw := (((hc.add ((hz.const_mul (ell : ℝ)).mul_const (Real.log 2))).sub
    (hh.mul_const (Real.log ((4 : ℝ)^ell)))).add hpoly).add (hh.mul hent)
  have hlim : Tendsto (fun j=>Real.log (lowerEntropyEnvelope ell (h j) (z j) (b j))/(N j : ℝ))
      atTop (𝓝 gamma) := by
    have hvalue : 0+(ell : ℝ)*0*Real.log 2-(1-tau)*Real.log ((4 : ℝ)^ell)+0+
        (1-tau)*Real.qaryEntropy (4^ell) (beta/(1-tau))=gamma := by unfold gamma; ring
    rw [hvalue] at hraw
    apply hraw.congr
    intro j
    rw [lower_log_identity]
    simp only [Function.comp_apply]
    ring
  have hg : gamma<0 := by
    unfold gamma
    apply mul_neg_of_pos_of_neg ha
    exact sub_neg.mpr (qary_before_peak ell hell (beta/(1-tau))
      (div_pos hbeta ha) ((div_lt_iff₀ ha).mpr hbetaTop))
  exact mean_zero_of_negative_log_rate N _ gamma hN (fun j=>lower_envelope_pos _ _ _ _) hlim hg

private def chebyshevConstant (ell : ℕ) (epsilon : ℝ) : ℝ :=
  carrierPenalty ell*((4 : ℝ)^ell-1)/(((4 : ℝ)^ell)^2*epsilon^2)

private theorem chebyshev_le_inverse (ell N h : ℕ) (epsilon : ℝ)
    (he : 0<epsilon) (hle : h≤N) :
    0≤chebyshevEnvelope ell N h epsilon ∧
      chebyshevEnvelope ell N h epsilon≤chebyshevConstant ell epsilon/(N : ℝ) := by
  have hQ : (1 : ℝ)≤(4 : ℝ)^ell := by
    exact_mod_cast (Nat.one_le_pow ell (4 : ℕ) (by decide))
  have hQm : 0≤(4 : ℝ)^ell-1 := sub_nonneg.mpr hQ
  have hQpos : 0<(4 : ℝ)^ell := by positivity
  have hC : 0≤chebyshevConstant ell epsilon := by
    unfold chebyshevConstant carrierPenalty
    positivity
  constructor
  · unfold chebyshevEnvelope carrierPenalty
    positivity
  · by_cases hz : N=0
    · have hh : h=0 := by omega
      simp [hz,hh,chebyshevEnvelope]
    · have hn : (0 : ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hh : (h : ℝ)≤N := by exact_mod_cast hle
      have hid : chebyshevEnvelope ell N h epsilon=
          chebyshevConstant ell epsilon*(h : ℝ)/(N : ℝ)^2 := by
        unfold chebyshevEnvelope chebyshevConstant
        field_simp [ne_of_gt he,ne_of_gt hn,ne_of_gt hQpos]
        <;> ring
      rw [hid]
      apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
      calc
        chebyshevConstant ell epsilon*(h : ℝ)≤chebyshevConstant ell epsilon*(N : ℝ) :=
          mul_le_mul_of_nonneg_left hh hC
        _=(chebyshevConstant ell epsilon/(N : ℝ))*(N : ℝ)^2 := by
          field_simp [ne_of_gt hn]
          <;> ring

/-- Exact upper support-Chebyshev envelope is O(1/N), for every fixed ell.
No concentration/variance limit is supplied; only h<=N and epsilon>0. -/
theorem chebyshev_envelope_limit (ell : ℕ) (N h : ℕ→ℕ) (epsilon : ℝ)
    (hN : Tendsto N atTop atTop) (hle : ∀j,h j≤N j) (he : 0<epsilon) :
    Tendsto (fun j=>chebyshevEnvelope ell (N j) (h j) epsilon) atTop (𝓝 0) := by
  have hi : Tendsto (fun j=>(N j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  have hd : Tendsto (fun j=>chebyshevConstant ell epsilon/(N j : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using hi.const_mul (chebyshevConstant ell epsilon)
  exact squeeze_zero (fun j=>(chebyshev_le_inverse ell (N j) (h j) epsilon he (hle j)).1)
    (fun j=>(chebyshev_le_inverse ell (N j) (h j) epsilon he (hle j)).2) hd

end SixBirdsBH.Limits.OptimizedBudget.FixedDiaryRates
