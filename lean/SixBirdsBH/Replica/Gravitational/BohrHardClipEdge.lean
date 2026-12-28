import SixBirdsBH.Replica.Gravitational.BohrHardClip
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Return from the raw edge law to the fixed, ordered hard-clipping event.
The weak limit is taken in the analysis scale and leaves the physical
energy and clock unchanged. -/
noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace SixBirdsBH.Replica.Gravitational

def hardBohrAnalysisScale (κ : ℝ) (D : ℕ) : ℝ := κ * (D : ℝ) ^ (2 / 3 : ℝ)

theorem hard_bohr_scaled_displacement {κ S₀ x y : ℝ} (hκ : 0 < κ)
    {D : ℕ} (hD : 0 < D) (hclose : |y - x| ≤ S₀ * (D : ℝ) ^ (-(7 / 8) : ℝ)) :
    |hardBohrAnalysisScale κ D * (y - x)| ≤ κ * S₀ * (D : ℝ) ^ (-(5 / 24) : ℝ) := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  unfold hardBohrAnalysisScale
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ κ * (D : ℝ) ^ (2 / 3 : ℝ))]
  refine (mul_le_mul_of_nonneg_left hclose (by positivity)).trans_eq ?_
  calc
    _ = κ * S₀ * ((D : ℝ) ^ (2 / 3 : ℝ) * (D : ℝ) ^ (-(7 / 8) : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hd]; norm_num

/-- The strict negative raw edge event lies inside the actual clipping event
after the native (D^{-7/8}) displacement. Portmanteau thus transfers its
lower mass along the physical dimensions, without an atomlessness assumption. -/
theorem hard_bohr_clipping_liminf {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
    (μ : ∀ n, ProbabilityMeasure (S n)) (ν : ProbabilityMeasure ℝ)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (x y : ∀ n, S n → Fin (D n) → ℝ) (a κ S₀ : ℝ) (hκ : 0 < κ)
    (hclose : ∀ n s, |y n s (bohrTopDiary (hD n) 0) - x n s (bohrTopDiary (hD n) 0)| ≤
      S₀ * (D n : ℝ) ^ (-(7 / 8) : ℝ))
    (hraw : ∀ n, AEMeasurable (fun s => hardBohrAnalysisScale κ (D n) *
      (a - x n s (bohrTopDiary (hD n) 0))) (μ n : Measure (S n)))
    (hlim : Tendsto (fun n => (μ n).map (hraw n)) atTop (𝓝 ν)) :
    (ν : Measure ℝ) (Iio (-1 : ℝ)) ≤
      atTop.liminf (fun n => (μ n : Measure (S n)) {s | a ≤ y n s (bohrTopDiary (hD n) 0)}) := by
  have hn : Tendsto (fun n => (D n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hDlim
  have hscale : Tendsto (fun n => κ * S₀ * (D n : ℝ) ^ (-(5 / 24) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5 / 24)).comp hn)
  have hsmall : ∀ᶠ n in atTop, κ * S₀ * (D n : ℝ) ^ (-(5 / 24) : ℝ) < 1 :=
    hscale (gt_mem_nhds zero_lt_one)
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim isOpen_Iio).trans ?_
  have hv : IsBoundedUnder (· ≤ ·) atTop
      (fun n => (μ n : Measure (S n)) {s | a ≤ y n s (bohrTopDiary (hD n) 0)}) :=
    isBoundedUnder_of ⟨1, fun _ => prob_le_one⟩
  refine liminf_le_liminf ?_ (isBoundedUnder_of ⟨0, fun _ => bot_le⟩) hv.isCoboundedUnder_ge
  filter_upwards [hsmall] with n hn
  rw [(μ n).map_apply' (hraw n) isOpen_Iio.measurableSet]
  apply measure_mono
  intro s hs
  let j := bohrTopDiary (hD n) 0
  let χ := hardBohrAnalysisScale κ (D n)
  have hd : 0 < D n := by have := hD n; omega
  have hχ : 0 < χ := by
    have hd' : (0 : ℝ) < D n := by exact_mod_cast hd
    unfold χ hardBohrAnalysisScale
    positivity
  have hgap := (hard_bohr_scaled_displacement hκ hd (hclose n s)).trans_lt hn
  have hraw' : χ * (a - x n s j) < -1 := hs
  have hshift : χ * (a - y n s j) = χ * (a - x n s j) - χ * (y n s j - x n s j) := by ring
  have hneg : χ * (a - y n s j) < 0 := by
    rw [hshift]
    have hbound : -1 < χ * (y n s j - x n s j) := (abs_lt.mp hgap).1
    linarith
  change a ≤ y n s j
  by_contra! h
  exact (not_lt_of_ge (mul_nonneg hχ.le (sub_nonneg.mpr h.le))) hneg

/-- The clipping-event mass (exp(-430)/9) produces precisely the
averaged late-fidelity loss (exp(-430)/12) on the same sequence. -/
theorem hard_bohr_fidelity_limsup (F : ℕ → ℝ) (p : ℕ → ℝ≥0∞)
    (hp : ∀ n, p n ≤ 1) (hF : ∀ n, 0 ≤ F n)
    (hmix : ∀ n, F n ≤ 1 - (3 / 4) * (p n).toReal)
    (hlim : ENNReal.ofReal (Real.exp (-430) / 9) ≤ atTop.liminf p) :
    atTop.limsup F ≤ 1 - Real.exp (-430) / 12 := by
  let c := Real.exp (-430) / 9
  have hc : 0 < c := div_pos (Real.exp_pos _) (by norm_num)
  have hup : IsBoundedUnder (· ≤ ·) atTop F :=
    isBoundedUnder_of ⟨1, fun n => (hmix n).trans (sub_le_self _ (by positivity))⟩
  have hlo : IsBoundedUnder (· ≥ ·) atTop F := isBoundedUnder_of ⟨0, hF⟩
  rw [limsup_le_iff' hlo.isCoboundedUnder_le hup]
  intro b hb
  let e := min (c / 2) ((b - (1 - Real.exp (-430) / 12)) / 2)
  have he : 0 < e := lt_min (div_pos hc (by norm_num))
    (div_pos (sub_pos.mpr hb) (by norm_num))
  have he₁ : e ≤ c / 2 := min_le_left _ _
  have he₂ : e ≤ (b - (1 - Real.exp (-430) / 12)) / 2 := min_le_right _ _
  have hce : 0 ≤ c - e := by linarith
  have hev : ∀ᶠ n in atTop, ENNReal.ofReal (c - e) < p n := by
    exact eventually_lt_of_lt_liminf
      (((ENNReal.ofReal_lt_ofReal_iff hc).mpr (sub_lt_self _ he)).trans_le hlim)
      (isBoundedUnder_of ⟨0, fun _ => bot_le⟩)
  filter_upwards [hev] with n hn
  have hpn := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top ((hp n).trans_lt (by simp)).ne).mpr hn
  rw [ENNReal.toReal_ofReal hce] at hpn
  have hid : (3 / 4 : ℝ) * c = Real.exp (-430) / 12 := by unfold c; ring
  linarith only [hmix n, hpn, he₂, he, hid, hb]

#print axioms hard_bohr_scaled_displacement
#print axioms hard_bohr_clipping_liminf
#print axioms hard_bohr_fidelity_limsup

end SixBirdsBH.Replica.Gravitational
