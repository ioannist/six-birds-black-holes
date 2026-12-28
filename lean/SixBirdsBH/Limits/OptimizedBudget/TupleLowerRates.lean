import SixBirdsBH.Limits.OptimizedBudget.FixedDiaryRates
import SixBirdsBH.Limits.OptimizedBudget.TupleProfileRoot

/-! The actual finite lower-CDF envelope at arbitrary formation fraction.
Its logarithmic rate is the constructed tuple entropy exponent. Integer
budgets with limiting ratio zero are retained; no rate or probability
limit is assumed. The physical finite return is FixedDiaryFinite. -/
noncomputable section
open scoped Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget.TupleLowerRates
open FixedDiaryRates

theorem lower_envelope_positive (ell h z b : ℕ) :
    0 < lowerEntropyEnvelope ell h z b := by
  unfold lowerEntropyEnvelope carrierPenalty
  positivity

private theorem lower_log_identity (ell h z b : ℕ) :
    Real.log (lowerEntropyEnvelope ell h z b)=
      Real.log (carrierPenalty ell)+(ell : ℝ)*(z : ℝ)*Real.log 2-
        (h : ℝ)*Real.log ((4 : ℝ)^ell)+Real.log ((h : ℝ)+1)+
        (h : ℝ)*Real.qaryEntropy (4^ell) ((b : ℝ)/h) := by
  have hcarrier : 0 < carrierPenalty ell := by unfold carrierPenalty; positivity
  unfold lowerEntropyEnvelope
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
    Real.log_mul (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by unfold carrierPenalty; positivity) (by positivity)]
  simp only [Real.log_exp,Real.log_pow,Nat.cast_mul]
  <;> ring

/-- All scalar rates are earned from the original integer size ratios,
including the logarithmic polynomial factor in the finite entropy bound. -/
theorem lower_entropy_log_rate (ell : ℕ) (N h z b : ℕ → ℕ)
    (tau kappa beta : ℝ) (hN : Tendsto N atTop atTop)
    (hle : ∀j,h j ≤ N j) (htau : tau < 1)
    (hh : Tendsto (fun j=>(h j : ℝ)/(N j : ℝ)) atTop (𝓝 (1-tau)))
    (hz : Tendsto (fun j=>(z j : ℝ)/(N j : ℝ)) atTop (𝓝 (1-kappa)))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta)) :
    Tendsto (fun j=>Real.log (lowerEntropyEnvelope ell (h j) (z j) (b j))/(N j : ℝ))
      atTop (𝓝 (tupleProfileExponent ell tau kappa beta)) := by
  have ha : 0 < 1-tau := sub_pos.mpr htau
  have hhp : ∀ᶠ j in atTop,0 < h j := by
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
  have hlog4 : Real.log (4 : ℝ)=2*Real.log 2 := by
    rw [show (4 : ℝ)=(2 : ℝ)^2 by norm_num,Real.log_pow]
    norm_num
  have hraw := (((hc.add ((hz.const_mul (ell : ℝ)).mul_const (Real.log 2))).sub
    (hh.mul_const (Real.log ((4 : ℝ)^ell)))).add hpoly).add (hh.mul hent)
  have hvalue : 0+(ell : ℝ)*(1-kappa)*Real.log 2-(1-tau)*Real.log ((4 : ℝ)^ell)+0+
      (1-tau)*Real.qaryEntropy (4^ell) (beta/(1-tau))=tupleProfileExponent ell tau kappa beta := by
    rw [Real.log_pow,hlog4]
    unfold tupleProfileExponent
    ring
  rw [hvalue] at hraw
  apply hraw.congr
  intro j
  rw [lower_log_identity]
  simp only [Function.comp_apply]
  ring

/-- The explicit finite failure envelope vanishes whenever its earned
entropy exponent is strictly negative. -/
theorem lower_entropy_envelope_limit (ell : ℕ) (N h z b : ℕ → ℕ)
    (tau kappa beta : ℝ) (hN : Tendsto N atTop atTop)
    (hle : ∀j,h j ≤ N j) (htau : tau < 1)
    (hh : Tendsto (fun j=>(h j : ℝ)/(N j : ℝ)) atTop (𝓝 (1-tau)))
    (hz : Tendsto (fun j=>(z j : ℝ)/(N j : ℝ)) atTop (𝓝 (1-kappa)))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta))
    (hgap : tupleProfileExponent ell tau kappa beta < 0) :
    Tendsto (fun j=>lowerEntropyEnvelope ell (h j) (z j) (b j)) atTop (𝓝 0) :=
  mean_zero_of_negative_log_rate N _ _ hN (fun j=>lower_envelope_positive _ _ _ _)
    (lower_entropy_log_rate ell N h z b tau kappa beta hN hle htau hh hz hb) hgap

/-- A threshold below the actual constructed profile pays the negative
rate. beta=0 is included without changing the finite budget sequence. -/
theorem below_profile_envelope_limit (ell : ℕ) (hell : 0 < ell)
    (N h z b : ℕ → ℕ) (tau kappa beta : ℝ)
    (hN : Tendsto N atTop atTop) (hle : ∀j,h j ≤ N j)
    (htau : tau < 1) (hkappa : kappa < 1)
    (hh : Tendsto (fun j=>(h j : ℝ)/(N j : ℝ)) atTop (𝓝 (1-tau)))
    (hz : Tendsto (fun j=>(z j : ℝ)/(N j : ℝ)) atTop (𝓝 (1-kappa)))
    (hb : Tendsto (fun j=>(b j : ℝ)/(N j : ℝ)) atTop (𝓝 beta))
    (hbeta : 0 ≤ beta) (hlt : beta < tupleProfile ell tau kappa) :
    Tendsto (fun j=>lowerEntropyEnvelope ell (h j) (z j) (b j)) atTop (𝓝 0) :=
  lower_entropy_envelope_limit ell N h z b tau kappa beta hN hle htau hh hz hb
    (tuple_exponent_below_profile ell hell tau kappa beta htau hkappa hbeta hlt)

end SixBirdsBH.Limits.OptimizedBudget.TupleLowerRates
