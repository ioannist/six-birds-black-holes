import SixBirdsBH.Replica.Gravitational.FrozenThreshold

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable {n : ℕ → ℕ} {s t : ∀ d, ListOf d}

structure OrderedLaw (h : 0 < l) (n : ℕ → ℕ) (s : ∀ d, ListOf d) : Prop where
  band : ∀ j, UnitBand l (s (n j))
  sorted : ∀ j, Monotone (s (n j))
  weak : ∀ f : ℝ → ℝ, Continuous f →
    Tendsto (fun j => (n j : ℝ)⁻¹ * ∑ i, f (s (n j) i)) atTop
      (𝓝 (∫ x, f x ∂(qLaw h : Measure ℝ)))

theorem quant_ordered (h : 0 < l) (hn : Tendsto n atTop atTop) :
    OrderedLaw h n (quant h) := by
  refine ⟨fun _ => quant_band h _,fun j i k hik => ?_,fun f hf =>
    (q_classical_locations_weak h f hf).comp hn⟩
  by_contra! hki
  have he := (cumulative_geometry h).2.1 (band_slot h (quant_band h _) k)
    (band_slot h (quant_band h _) i) hki
  unfold quant at he
  rw [(raw_locations h k).2.1,(raw_locations h i).2.1] at he
  have hi : (i.val:ℝ) ≤ k.val := by exact_mod_cast hik
  exact he.not_ge (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

variable {h : 0 < l}
theorem OrderedLaw.no_gap (hs : OrderedLaw h n s) (ht : OrderedLaw h n t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ i, t (n j) i < s (n j) i + ε := by
  let A := Icc (-bohrRawRadius l) (bohrRawRadius l)
  let S := (A ×ˢ A) ∩ {p : ℝ × ℝ | p.1 + ε ≤ p.2}
  let P (U : Set (ℝ × ℝ)) := ∀ᶠ j in atTop, ∀ i, (s (n j) i,t (n j) i) ∉ U
  have hc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le (continuous_fst.add continuous_const) continuous_snd)
  suffices hh : P S by
    filter_upwards [hh] with j hj i
    exact lt_of_not_ge (fun hu => hj i
      ⟨⟨band_slot h (hs.band j) i,band_slot h (ht.band j) i⟩,hu⟩)
  refine hc.induction_on (p := P) (by simp [P]) ?_ ?_ ?_
  · intro U V huv hv
    filter_upwards [hv] with j hj i
    exact fun hm => hj i (huv hm)
  · intro U V hu hv
    filter_upwards [hu,hv] with j hj hk i
    exact fun hm => hm.elim (hj i) (hk i)
  · intro p hp
    let c := ε/6
    let x := p.1 + c
    have hc' : 0 < c := by unfold c; positivity
    have ha : -bohrRawRadius l ≤ p.1 := hp.1.1.1
    have hb : p.2 ≤ bohrRawRadius l := hp.1.2.2
    have hd : p.1 + ε ≤ p.2 := hp.2
    have he : x+3*c < p.2 := by unfold x c; linarith
    have hx : p.1 < x := by unfold x; linarith
    have hg := cut_gap h hc' (show -bohrRawRadius l < x+c by linarith)
      (show x+c < bohrRawRadius l by linarith)
    refine ⟨{q : ℝ × ℝ | q.1 < x ∧ x+3*c < q.2},mem_nhdsWithin_of_mem_nhds ?_,?_⟩
    · exact ((isOpen_lt continuous_fst continuous_const).inter
        (isOpen_lt continuous_const continuous_snd)).mem_nhds ⟨hx,he⟩
    · obtain ⟨r,hr,hr'⟩ := exists_between hg
      filter_upwards [(ht.weak _ (cut_cont (x+2*c) c)).eventually_lt_const hr,
        (hs.weak _ (cut_cont x c)).eventually_const_lt hr'] with j hj hk i hi
      obtain ⟨hu,hv⟩ := hi
      exact (hj.trans hk).not_ge (cut_order hc'.le (hs.sorted j) (ht.sorted j) i hu.le hv.le)

theorem aligned (hs : OrderedLaw h n s) (ht : OrderedLaw h n t) :
    Tendsto (fun j => ‖s (n j) - t (n j)‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs.no_gap ht (half_pos hε),ht.no_gap hs (half_pos hε)] with j h₁ h₂
  rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr
  intro i
  rw [Pi.sub_apply,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [h₁ i],by linarith [h₂ i]⟩

#print axioms quant_ordered
#print axioms OrderedLaw.no_gap
#print axioms aligned
end SixBirdsBH.Replica.Gravitational.SourceLimit
