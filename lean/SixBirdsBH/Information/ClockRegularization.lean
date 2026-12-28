import SixBirdsBH.Information.RegularizedLoss

noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Information
variable {C S Y X : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  [Fintype S] [DecidableEq S] [Nonempty S] [Fintype Y] [DecidableEq Y] [Fintype X]

/-- Regularization preserves the future clock exactly and smooths only S. -/
def clockRegularized (c : C) (a : S) (η : ℝ) (hη : 0<η) (hη1 : η<1) : FiniteLaw (C × S) :=
  (regularizedPoint a η hη hη1).push (fun s => (c,s))

theorem clockRegularized_mass (c : C) (a : S) (η : ℝ) (hη : 0<η) (hη1 : η<1) (z : C × S) :
    (clockRegularized c a η hη hη1).mass z =
      if z.1=c then (regularizedPoint a η hη hη1).mass z.2 else 0 := by
  rcases z with ⟨d,s⟩
  by_cases h : d=c
  · subst d
    simp [clockRegularized,FiniteLaw.push,Prod.mk.injEq]
  · simp [clockRegularized,FiniteLaw.push,Prod.mk.injEq,h,Ne.symm h]

theorem clockRegularized_two_level (p : FiniteLaw (C × S)) (c : C) (a : S)
    (η : ℝ) (hη : 0<η) (hη1 : η<1)
    (hclock : ∀ z,p.mass z≠0 → z.1=c) :
    ∀ z,p.mass z≠0 → (clockRegularized c a η hη hη1).mass z =
      if z=(c,a) then 1-η+η/Fintype.card S else η/Fintype.card S := by
  rintro ⟨d,s⟩ hp
  have hd := hclock (d,s) hp
  dsimp only at hd
  subst d
  rw [clockRegularized_mass]
  by_cases hs : s=a <;> simp [regularizedPoint,hs]

theorem conditional_clock_support (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw (C × S)) (c : Y → C)
    (hsource : ∀ x,0<μ.mass x → ∀ z,(P x).mass z≠0 → z.1=c (q x)) :
    ∀ y,0<(μ.push q).mass y → ∀ z,(μ.conditional q P y).mass z≠0 → z.1=c y := by
  intro y hy z hp
  by_contra hc
  have hz : (μ.push q).mass y*(μ.conditional q P y).mass z=0 := by
    rw [FiniteLaw.weighted_conditional]
    apply Finset.sum_eq_zero
    intro x _
    split_ifs with hxy
    · by_cases hx : μ.mass x=0
      · simp [hx]
      · have hzero : (P x).mass z=0 := by
          by_contra hxz
          have h := hsource x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx)) z hxz
          rw [hxy] at h
          exact hc h
        simp [hzero]
    · rfl
  exact (mul_ne_zero (ne_of_gt hy) hp) hz

theorem clock_regularized_misspecification_ne_top (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw (C × S)) (K : Y → FiniteLaw (C × S)) (c : Y → C) (a : Y → S)
    (η : ℝ) (hη : 0<η) (hη1 : η<1)
    (hsource : ∀ x,0<μ.mass x → ∀ z,(P x).mass z≠0 → z.1=c (q x))
    (hK : ∀ y,0<(μ.push q).mass y → K y=clockRegularized (c y) (a y) η hη hη1) :
    misspecification μ q P K≠∞ := by
  apply (weightedKL_ne_top_iff _ _ _).mpr
  intro y hy z hz
  by_contra hp
  have hc := conditional_clock_support μ q P c hsource y hy z hp
  rw [hK y hy,clockRegularized_mass,if_pos hc] at hz
  exact (ne_of_gt (regularizedPoint_pos (a y) z.2 η hη hη1)) hz

/-- A.2 on a fixed clock/entropy alphabet. K need only agree with the
clock-preserving smoothed row on supported current rows, so its unsupported
and absorbing extensions remain free to satisfy their actual contracts. -/
theorem clock_regularized_misspecification (μ : FiniteLaw X) (q : X → Y)
    (P : X → FiniteLaw (C × S)) (K : Y → FiniteLaw (C × S)) (c : Y → C) (a : Y → S)
    (η : ℝ) (hη : 0<η) (hη1 : η<1)
    (hsource : ∀ x,0<μ.mass x → ∀ z,(P x).mass z≠0 → z.1=c (q x))
    (hK : ∀ y,0<(μ.push q).mass y → K y=clockRegularized (c y) (a y) η hη hη1) :
    (misspecification μ q P K).toReal =
      mismatchProbability μ P (fun x => (c (q x),a (q x)))*mismatchCost (Fintype.card S) η +
        (1-mismatchProbability μ P (fun x => (c (q x),a (q x))))*matchCost (Fintype.card S) η-
          conditionalEntropy μ q P := by
  have hn : (0 : ℝ)<Fintype.card S := by exact_mod_cast Fintype.card_pos
  have hr : ∀ y,0<(μ.push q).mass y → ∀ z,(μ.conditional q P y).mass z≠0 →
      (K y).mass z=if z=(c y,a y) then 1-η+η/Fintype.card S else η/Fintype.card S := by
    intro y hy z hz
    rw [hK y hy]
    exact clockRegularized_two_level _ _ _ _ hη hη1
      (conditional_clock_support μ q P c hsource y hy) z hz
  unfold misspecification
  rw [weightedKL_two_level_toReal _ _ _ (fun y => (c y,a y)) _ _
    (div_pos hη hn) (add_pos (sub_pos.mpr hη1) (div_pos hη hn)) hr,
    conditional_mismatchProbability,mismatchCost_eq_neg_log _ Fintype.card_pos _ hη]
  rfl

end SixBirdsBH.Information
