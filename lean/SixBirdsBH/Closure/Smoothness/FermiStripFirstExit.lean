import SixBirdsBH.Closure.Smoothness.UnifiedFourDMatchedHistory

/-! The finite-displacement Fermi comparison uses the physical shell
coordinate for its stopping condition and the radial Fermi coordinate
for its differential inequality. -/

open Set MeasureTheory

namespace SixBirdsBH.Closure.Smoothness.UnifiedFourD

/-- The strip edge is the first hit of the physical shell coordinate.
The source's exact hyperbolic-cosine duration suffices even when that
coordinate differs from radial Fermi distance. -/
theorem fermi_strip_first_exit {T x₀ δ m k : ℝ} (hT : 0 ≤ T) (hk : 0 < k) (hm : 0 < m)
    (x velocity acceleration shell : ℝ → ℝ)
    (hshell : ContinuousOn shell (Icc 0 T)) (hstart : shell 0 < δ)
    (hx : x 0 = x₀) (hv : velocity 0 = 0)
    (hxd : ∀ t ∈ Icc 0 T, HasDerivAt x (velocity t) t)
    (hvd : ∀ t ∈ Icc 0 T, HasDerivAt velocity (acceleration t) t)
    (hbefore : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, shell s < δ) →
      k * x t ≤ acceleration t ∧ m * x t ≤ shell t)
    (hduration : δ / m ≤ x₀ * Real.cosh (Real.sqrt k * T)) :
    ∃ t ∈ Icc 0 T, shell t = δ ∧ (∀ s ∈ Ico 0 t, shell s < δ) ∧
      ∀ s ∈ Icc 0 t, x₀ * Real.cosh (Real.sqrt k * s) ≤ x s := by
  let hits := Icc 0 T ∩ shell ⁻¹' Ici δ
  have hnonempty : hits.Nonempty := by
    by_contra hnone
    have hstay (t : ℝ) (ht : t ∈ Icc 0 T) : shell t < δ :=
      lt_of_not_ge (fun h => hnone ⟨t,ht,h⟩)
    have hin (t : ℝ) (ht : t ∈ Icc 0 T) : ∀ s ∈ Icc 0 t, shell s < δ :=
      fun s hs => hstay s ⟨hs.1,hs.2.trans ht.2⟩
    have hcompare := hyperbolic_comparison_on_Icc x velocity acceleration x₀ k T hk hT hx hv
      hxd hvd (fun t ht => (hbefore t ⟨ht.1.le,ht.2.le⟩ (hin t ⟨ht.1.le,ht.2.le⟩)).1)
      T ⟨hT,le_rfl⟩
    have hreach := (div_le_iff₀ hm).mp (hduration.trans hcompare)
    have hmap := (hbefore T ⟨hT,le_rfl⟩ (hin T ⟨hT,le_rfl⟩)).2
    rw [mul_comm] at hreach
    exact (hstay T ⟨hT,le_rfl⟩).not_ge (hreach.trans hmap)
  have hclosed : IsClosed hits := hshell.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcompact : IsCompact hits := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨t,ht⟩ := hcompact.exists_isLeast hnonempty
  have htI : t ∈ Icc 0 T := ht.1.1
  have hhit : δ ≤ shell t := ht.1.2
  have htpos : 0 < t := by
    refine lt_of_le_of_ne htI.1 ?_
    intro ht0
    exact hstart.not_ge (ht0.symm ▸ hhit)
  have hstay (s : ℝ) (hs : s ∈ Ico 0 t) : shell s < δ := by
    apply lt_of_not_ge
    intro h
    exact hs.2.not_ge (ht.2 ⟨⟨hs.1,hs.2.le.trans htI.2⟩,h⟩)
  have hbound : shell t ≤ δ := by
    have hsub : Ico 0 t ⊆ Icc 0 T := fun s hs => ⟨hs.1,hs.2.le.trans htI.2⟩
    have hlim : t ∈ closure (Ico 0 t) := by
      rw [closure_Ico htpos.ne]
      exact ⟨htI.1,le_rfl⟩
    have h := ((hshell t htI).mono hsub).mem_closure (t := Iic δ)
      hlim (fun s hs => (hstay s hs).le)
    simpa only [isClosed_Iic.closure_eq,mem_Iic] using h
  refine ⟨t,htI,le_antisymm hbound hhit,hstay,?_⟩
  refine hyperbolic_comparison_on_Icc x velocity acceleration x₀ k t hk htI.1 hx hv
    (fun s hs => hxd s ⟨hs.1,hs.2.trans htI.2⟩)
    (fun s hs => hvd s ⟨hs.1,hs.2.trans htI.2⟩) ?_
  intro s hs
  exact (hbefore s ⟨hs.1.le,hs.2.le.trans htI.2⟩
    (fun u hu => hstay u ⟨hu.1,hu.2.trans_lt hs.2⟩)).1

/-- In the in-strip cone the principal force absorbs the stated
geometric error with the coefficient used by the source. -/
theorem fermi_acceleration_lower {x N v Lx err c₀ : ℝ} (hx : 0 ≤ x) (hc₀ : 0 < c₀)
    (hN : 1/2 ≤ N) (hv : 0 ≤ v) (hvN : v ≤ N/2)
    (hL : c₀*x ≤ Lx) (hErr : -(3*c₀/32)*x ≤ err) :
    (3*c₀/32)*x ≤ (N^2-v^2)*Lx+err := by
  have hN2 : (1/2 : ℝ)^2 ≤ N^2 := pow_le_pow_left₀ (by norm_num) hN 2
  have hv2 : v^2 ≤ (N/2)^2 := pow_le_pow_left₀ hv hvN 2
  have hcone : 3/16 ≤ N^2-v^2 := by nlinarith
  calc
    (3*c₀/32)*x = (3/16)*(c₀*x) + (-(3*c₀/32)*x) := by ring
    _ ≤ (N^2-v^2)*Lx+err := add_le_add
      (mul_le_mul hcone hL (mul_nonneg hc₀.le hx) (by linarith)) hErr

/-- Along the same radial track the stated Fermi-time budget bounds
the proper duration for the conformally rescaled metric. -/
theorem fermi_proper_duration_bound {t Nmax : ℝ} (ht : 0 ≤ t)
    (N v F : ℝ → ℝ)
    (hNcont : ContinuousOn N (Icc 0 t)) (hvcont : ContinuousOn v (Icc 0 t))
    (hFcont : ContinuousOn F (Icc 0 t))
    (hN : ∀ s ∈ Icc 0 t, 0 ≤ N s ∧ N s ≤ Nmax)
    (hF : ∀ s ∈ Icc 0 t, 1 ≤ F s) :
    (∫ s in 0..t, Real.sqrt (N s ^ 2 - v s ^ 2) / F s) ≤ t * Nmax := by
  have hspeed : ContinuousOn (fun s => Real.sqrt (N s ^ 2 - v s ^ 2) / F s) (Icc 0 t) :=
    (Real.continuous_sqrt.comp_continuousOn ((hNcont.pow 2).sub (hvcont.pow 2))).div hFcont
      (fun s hs => (zero_lt_one.trans_le (hF s hs)).ne')
  have hi := intervalIntegral.integral_mono_on (μ := volume) ht
    (hspeed.intervalIntegrable_of_Icc ht)
    (intervalIntegrable_const (c := Nmax)) (fun s hs => by
      have hroot : Real.sqrt (N s ^ 2 - v s ^ 2) ≤ N s := by
        calc
          _ ≤ Real.sqrt (N s ^ 2) := Real.sqrt_le_sqrt (sub_le_self _ (sq_nonneg _))
          _ = N s := Real.sqrt_sq (hN s hs).1
      exact (div_le_self (Real.sqrt_nonneg _) (hF s hs)).trans (hroot.trans (hN s hs).2))
  simpa using hi

#print axioms fermi_strip_first_exit
#print axioms fermi_acceleration_lower
#print axioms fermi_proper_duration_bound

end SixBirdsBH.Closure.Smoothness.UnifiedFourD
