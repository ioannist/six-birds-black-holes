import SixBirdsBH.Replica.Gravitational.SoftClockReadout
import SixBirdsBH.Replica.Gravitational.SoftClockPopulation

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open SixBirdsQGGR SixBirdsBH.Decoding SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling

variable {W : Type*} [MeasurableSpace W]

/-- Supply a single upper tail, from any source-law argument. In
particular, the coupling need not be independent of the raw spectrum. -/
theorem of_tail {lam b₀ Φ g Ω δ ε : ℝ} (h : 0 < lam) (hb : 0 < b₀)
    (hΦ : 0 < Φ) (hg : 0 < g) (hΩ : 0 < Ω) (hδ : 0 < δ)
    (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      let D := 2 ^ d
      ∀ (μ : Measure W) [IsProbabilityMeasure μ] (raw : W → Fin D → ℝ),
      Measurable raw → μ.map raw = wallLaw lam D →
      ∀ (B : W → Coupling D), (∀ i j, Measurable fun w => B w i j) →
      ∀ M : ℝ, 0 < M → Tail μ B M →
      Ready C lam b₀ Φ g Ω ε hδ μ raw B := by
  obtain ⟨C,hC,hcomp⟩ := bohr_streaming_compiled_hstcx_receiver
  refine ⟨C,hC,?_⟩
  have hp : Tendsto (fun d : ℕ => 2^d) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b,fun d hd => hd.trans Nat.lt_two_pow_self.le⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),
    hp.eventually (bohr_native_soft_spectral_gap (W := W) h hb hΦ)] with d hd hs
  intro D μ _ raw hraw hL B hB M hM ht
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨_,gap,A,hgap,ha,hA,hw⟩ := hs μ raw hraw hL
  let i : Fin D := ⟨D-1, by omega⟩
  obtain ⟨G,hm,hG,hr⟩ := simultaneous μ hD A ha hA B hB i ht
  let q := canonicalHeatQ lam
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
  let cap := 1 / (Φ * (-Real.log q) ^ 2)
  have hc : 0 < cap := by
    have := neg_pos.mpr (Real.log_neg hq₀ hq₁)
    unfold cap
    positivity
  let R := g^2*(|selectedBohrCouplingScale q| * (M*Real.sqrt (D:ℝ)+2*plusBohrEpsilon D))^2
  obtain ⟨N,hN⟩ := population hD hq₀ hq₁ hg hΩ hδ hgap hc.le (show 0 ≤ R by
    unfold R; positivity) (half_pos hε)
  refine ⟨N,G,hm,hG,?_⟩
  intro p hG' n hn
  obtain ⟨hA',hη,hNorm,hB'⟩ := hr p hG'
  let E := bohrNativeSoftEnergy μ raw lam b₀ Φ p.1
  let O := selectedBohrCoupling q (softBohrCoupling (B p.1) p.2)
  have hinj : Function.Injective E := StrictAnti.injective (show StrictAnti E from
    fun a b hab => sub_pos.mp (hgap.trans_le (hw p.1 hA' a b hab)))
  have he (k) : E k ∈ Ioo 0 cap := soft_bohr_energy_range
    (by unfold plusBohrEpsilon; positivity : 0 < (1/(4*Φ))*plusBohrEpsilon D) hc _
  have hg' (j : Fin D) (hne : j ≠ i) : E j - E i ∈ Icc gap cap := by
    have hji : j < i := by
      have hh := j.isLt
      have h' : j.val ≠ D-1 := fun hh => hne (Fin.ext hh)
      show j.val < D-1
      omega
    exact ⟨hw p.1 hA' j i hji, (sub_le_self _ (he i).1.le).trans (he j).2.le⟩
  have ho : ‖O‖ ≤ |selectedBohrCouplingScale q| * (M*Real.sqrt (D:ℝ)+2*plusBohrEpsilon D) := by
    unfold O
    rw [selectedBohrCoupling,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((soft_bohr_perturbation_norm hD (B p.1) hη).trans
      (add_le_add_left hNorm _)) (abs_nonneg _)
  obtain ⟨η,h₀,h₁,hη',hpol,hpop⟩ := hN (B := B p.1) (ξ := p.2) i n hn hinj
    (fun j hj => ⟨hg' j hj,hB' j hj⟩)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ho 2) (sq_nonneg _))
  obtain ⟨w,hlen,hT,herr⟩ :=
    hcomp hd E O g Ω hδ.le hinj i n h₀ h₁ hε hε' hpol (fun j => hpop (basisState j))
  have hb' := bohr_total_layout_wire_bill hd n E
  refine ⟨⟨i,fun ρ => (hpop ρ).trans (by linarith)⟩,
    w,hb'.1,by simpa [show d+2*d=3*d by omega] using hb'.2.1,
    by simpa [show d+2*d=3*d by omega] using hb'.2.2,hlen,hT,herr⟩

#print axioms of_tail
end SixBirdsBH.Replica.Gravitational.SoftClock
