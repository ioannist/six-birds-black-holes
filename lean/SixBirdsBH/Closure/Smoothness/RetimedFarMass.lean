import SixBirdsBH.Closure.Smoothness.RetimedSaturated

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open SixBirdsBH.Singularity.Retirement Filter Set Real
open scoped Topology
namespace Shield

open SixBirdsBH.Singularity MeasureTheory Readout
variable {p : Frozen} {b a r : ℝ} (tube : Tube p b) (w : Clock)
include tube

theorem far (ha : 0 < a) {A B : ℝ} (hab : A ≤ B) :
    ∀ᶠ r in atTop, ∀ u ∈ Icc A B,
      enclosed p b a w u r = bondi p b a w u - w.lam u * ∫ s in Ioi r, p.density s := by
  have hc : Continuous w.q := continuous_iff_continuousAt.mpr fun x =>
    (w.q_rate x).continuousAt
  obtain ⟨v,hv,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc.continuousOn
  filter_upwards [saturated tube ha (w.q_pos v),eventually_ge_atTop b] with r hr hbr
  intro u hu
  have hi := bounded (a:=a) tube (w.q_pos u)
  have he : (∫ x in Ioi b, edited p b a (w.q u) x) =
      (∫ x in Ioc b r, edited p b a (w.q u) x) + ∫ x in Ioi r, p.density x := by
    rw [← Ioc_union_Ioi_eq_Ioi hbr,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hbr)),hr _ (h hu)]
  unfold enclosed bondi fractionalEnclosedMass fractionalBondiMass
  unfold edited Wide.W at he
  rw [he]
  ring

theorem asymptotic (ha : 0 < a) (hk : a < p.k) (hw : w.Fits) :
    0 < total p b a ∧ ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ u, bondi p b a w u = w.star * total p b a * w.q u * (1+δ u) := by
  obtain ⟨hp,hl,_⟩ := retires tube ha hk hw zero_lt_one
  rw [one_mul] at hp
  simp only [one_mul] at hl
  have hh : 0 < total p b a := pos_of_mul_pos_right hp (final_level hw).le
  refine ⟨hh,fun u => (bondi p b a w u/w.q u)/(w.star*total p b a)-1,?_,?_⟩
  · simpa only [div_self hp.ne',sub_self] using (hl.div_const (w.star*total p b a)).sub_const 1
  intro u
  have h₀ := w.q_pos u
  have hs := final_level hw
  field_simp
  <;> ring

omit tube in
theorem envelope :
    ∃ c C U : ℝ, 0 < c ∧ c ≤ C ∧ 0 < U ∧ w.u₀ ≤ U ∧
      ∀ u ∈ Ici U, c*u^(-w.σ) ≤ w.q u ∧ w.q u ≤ C*u^(-w.σ) := by
  let z := (w.L⁻¹)^(-w.σ)
  have hp : 0 < z := Real.rpow_pos_of_pos (inv_pos.mpr w.scale) _
  have hh := (Readout.power w).eventually
    (Ioo_mem_nhds (show z/2 < z by linarith) (show z < 2*z by linarith))
  obtain ⟨U,hU⟩ := eventually_atTop.1
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop w.u₀).and hh))
  refine ⟨z/2,2*z,U,by linarith,by linarith,(hU U le_rfl).1,(hU U le_rfl).2.1,?_⟩
  intro u hu
  obtain ⟨hs,_,h₁,h₂⟩ := hU u hu
  have hpos := Real.rpow_pos_of_pos hs (-w.σ)
  exact ⟨(le_div_iff₀ hpos).mp h₁.le,(div_le_iff₀ hpos).mp h₂.le⟩

end Shield

#print axioms Shield.far
#print axioms Shield.asymptotic
#print axioms Shield.envelope
end SixBirdsBH.Closure.Smoothness.NarrowStation
