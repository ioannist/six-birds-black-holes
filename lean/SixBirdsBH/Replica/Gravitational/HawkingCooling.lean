import SixBirdsBH.Replica.Gravitational.HawkingDropKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The cooling comparator in the original spectral clock and its exact
crossing of every strictly positive energy fraction below one. -/
noncomputable section
open Set

namespace SixBirdsBH.Replica.Gravitational

def coolingHeight (a s : ℝ) : ℝ := (1 + 3 * a * s) ^ (-(1 / 3) : ℝ)

def coolingEnergy (a s : ℝ) : ℝ := (1 + 3 * a * s) ^ (-(2 / 3) : ℝ)

def coolingThresholdClock (a θ : ℝ) : ℝ := (θ ^ (-(3 / 2) : ℝ) - 1) / (3 * a)

private theorem cooling_base_pos {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    0 < 1 + 3 * a * s := by positivity

theorem cooling_height_ode {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    HasDerivAt (coolingHeight a) (-a * coolingHeight a s ^ 4) s := by
  have hb := cooling_base_pos ha hs
  have hlin : HasDerivAt (fun t => 1 + 3 * a * t) (3 * a) s := by
    simpa using ((hasDerivAt_id s).const_mul (3 * a)).const_add 1
  have hd := (Real.hasDerivAt_rpow_const (p := -(1 / 3 : ℝ)) (Or.inl hb.ne')).comp s hlin
  convert hd using 1
  change -a * ((1 + 3 * a * s) ^ (-(1 / 3) : ℝ)) ^ (4 : ℕ) =
    (-(1 / 3) * (1 + 3 * a * s) ^ (-(1 / 3 : ℝ) - 1)) * (3 * a)
  rw [← Real.rpow_mul_natCast hb.le, show (-(1 / 3) : ℝ) * (4 : ℕ) = -(1 / 3) - 1 by norm_num]
  ring

theorem cooling_height_bounds {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    0 < coolingHeight a s ∧ coolingHeight a s ≤ 1 := by
  unfold coolingHeight
  exact ⟨Real.rpow_pos_of_pos (cooling_base_pos ha hs) _,
    Real.rpow_le_one_of_one_le_of_nonpos
      (le_add_of_nonneg_right (by positivity)) (by norm_num)⟩

theorem cooling_energy_eq_height_sq {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    coolingEnergy a s = coolingHeight a s ^ 2 := by
  unfold coolingEnergy coolingHeight
  rw [← Real.rpow_mul_natCast (cooling_base_pos ha hs).le]
  norm_num

theorem cooling_height_starts_at_one (a : ℝ) : coolingHeight a 0 = 1 := by
  simp [coolingHeight]

theorem cooling_quartic_lipschitz {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |x ^ 4 - y ^ 4| ≤ 4 * |x - y| := by
  have hx0 : 0 ≤ x := hx.1
  have hy0 : 0 ≤ y := hy.1
  have h₁ : x ^ 3 ≤ 1 := pow_le_one₀ hx.1 hx.2
  have h₂ : x ^ 2 * y ≤ 1 := mul_le_one₀ (pow_le_one₀ hx.1 hx.2) hy.1 hy.2
  have h₃ : x * y ^ 2 ≤ 1 := mul_le_one₀ hx.2 (pow_nonneg hy.1 _) (pow_le_one₀ hy.1 hy.2)
  have h₄ : y ^ 3 ≤ 1 := pow_le_one₀ hy.1 hy.2
  rw [show x ^ 4 - y ^ 4 = (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) * (x - y) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem cooling_height_lipschitz {a s t : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |coolingHeight a s - coolingHeight a t| ≤ a * |s - t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Ici (0 : ℝ))
    (fun z hz => (cooling_height_ode ha hz).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos ha, abs_of_nonneg (by
        have hpos := (cooling_height_bounds ha hz).1
        positivity)]
      have h := cooling_height_bounds ha hz
      exact mul_le_of_le_one_right ha.le (pow_le_one₀ h.1.le h.2))
    (convex_Ici _) ht hs
  simpa only [Real.norm_eq_abs] using h

/-- Local error of the explicit Euler step on the specified cooling curve. -/
theorem cooling_height_euler_error {a s δ : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hδ : 0 ≤ δ) :
    |coolingHeight a (s + δ) - coolingHeight a s + δ * a * coolingHeight a s ^ 4| ≤
      4 * a ^ 2 * δ ^ 2 := by
  let F (z : ℝ) := coolingHeight a z + a * coolingHeight a s ^ 4 * (z - s)
  have hF (z : ℝ) (hz : z ∈ Icc s (s + δ)) :
      HasDerivAt F (a * (coolingHeight a s ^ 4 - coolingHeight a z ^ 4)) z := by
    have h := (cooling_height_ode ha (hs.trans hz.1)).add
      (((hasDerivAt_id z).sub_const s).const_mul (a * coolingHeight a s ^ 4))
    convert h using 1; ring
  have hB (z : ℝ) (hz : z ∈ Icc s (s + δ)) :
      ‖a * (coolingHeight a s ^ 4 - coolingHeight a z ^ 4)‖ ≤ 4 * a ^ 2 * δ := by
    have hz0 := hs.trans hz.1
    obtain ⟨h0, h1⟩ := cooling_height_bounds ha hs
    obtain ⟨h2, h3⟩ := cooling_height_bounds ha hz0
    have hq := cooling_quartic_lipschitz ⟨h0.le, h1⟩ ⟨h2.le, h3⟩
    have hl := cooling_height_lipschitz ha hs hz0
    rw [abs_of_nonpos (sub_nonpos.mpr hz.1)] at hl
    have hδ' : z - s ≤ δ := by linarith [hz.2]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos ha]
    calc
      _ ≤ a * (4 * (a * δ)) := by gcongr; exact hq.trans (mul_le_mul_of_nonneg_left
        (hl.trans (by simpa using mul_le_mul_of_nonneg_left hδ' ha.le)) (by norm_num))
      _ = _ := by ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hF z hz).hasDerivWithinAt) hB (convex_Icc s (s + δ))
    ⟨le_rfl, le_add_of_nonneg_right hδ⟩ ⟨le_add_of_nonneg_right hδ, le_rfl⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show s + δ - s = δ by ring, abs_of_nonneg hδ] at h
  convert h using 1
  · congr 1
    dsimp [F]
    ring
  · ring

/-- Comparison up to and including the last step taken from the admitted
strip. The accumulated perturbation is bounded once, before applying the
recurrence, so the estimate also applies to a centered jump sum. -/
theorem cooling_trial_comparison {a δ B η : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (hB : 0 ≤ B) (hη : 0 ≤ η) {N : ℕ} {Y M d : ℕ → ℝ}
    (hY0 : Y 0 = 1) (hM0 : M 0 = 0)
    (hstrip : ∀ n < N, Y n ∈ Icc 0 1)
    (hnoise : ∀ n ≤ N, |M n| ≤ B)
    (hdrift : ∀ n < N, |d n - a * Y n ^ 4| ≤ η)
    (hstep : ∀ n < N, Y (n + 1) = Y n - δ * d n + (M (n + 1) - M n))
    (n : ℕ) (hn : n ≤ N) :
    |Y n - coolingHeight a ((n : ℝ) * δ)| ≤
      B + (n : ℝ) * δ * (4 * a * B + η + 4 * a ^ 2 * δ) *
        Real.exp (4 * a * ((n : ℝ) * δ)) := by
  let t (j : ℕ) : ℝ := (j : ℝ) * δ
  let e (j : ℕ) : ℝ := Y j - coolingHeight a (t j) - M j
  let C : ℝ := 4 * a * B + η + 4 * a ^ 2 * δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htime (j : ℕ) : 0 ≤ t j := by dsimp [t]; positivity
  have hsucc (j : ℕ) : t (j + 1) = t j + δ := by simp [t, add_mul, Nat.cast_add]
  have hrec (j : ℕ) (hj : j < N) : |e (j + 1)| ≤ (1 + 4 * a * δ) * |e j| + δ * C := by
    let c := coolingHeight a (t j)
    let E := coolingHeight a (t (j + 1)) - c + δ * a * c ^ 4
    have hE : |E| ≤ 4 * a ^ 2 * δ ^ 2 := by
      dsimp [E, c]
      rw [hsucc]
      exact cooling_height_euler_error ha (htime j) hδ
    have hc : c ∈ Icc 0 1 :=
      ⟨(cooling_height_bounds ha (htime j)).1.le, (cooling_height_bounds ha (htime j)).2⟩
    have hdist : |Y j - c| ≤ |e j| + B := by
      rw [show Y j - c = e j + M j by dsimp [e, c]; ring]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (hnoise j hj.le))
    have hdiff : |c ^ 4 - Y j ^ 4| ≤ 4 * (|e j| + B) := by
      rw [abs_sub_comm]
      exact (cooling_quartic_lipschitz (hstrip j hj) hc).trans
        (mul_le_mul_of_nonneg_left hdist (by norm_num))
    have heq : e (j + 1) =
        e j + δ * a * (c ^ 4 - Y j ^ 4) + δ * (a * Y j ^ 4 - d j) - E := by
      dsimp [e, E, c]
      rw [hstep j hj]
      ring
    have hsum : |e (j + 1)| ≤
        |e j| + (δ * a) * (4 * (|e j| + B)) + δ * η + 4 * a ^ 2 * δ ^ 2 := by
      rw [heq]
      calc
        _ ≤ |e j + δ * a * (c ^ 4 - Y j ^ 4) + δ * (a * Y j ^ 4 - d j)| + |E| :=
          abs_sub _ _
        _ ≤ _ := by
          refine add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)) hE
          · rw [abs_mul, abs_of_nonneg (mul_nonneg hδ ha.le)]
            exact mul_le_mul_of_nonneg_left hdiff (mul_nonneg hδ ha.le)
          · rw [abs_mul, abs_of_nonneg hδ, abs_sub_comm]
            exact mul_le_mul_of_nonneg_left (hdrift j hj) hδ
    exact hsum.trans (le_of_eq (by dsimp [C]; ring))
  have hbound (j : ℕ) (hj : j ≤ N) : |e j| ≤ t j * C * Real.exp (4 * a * t j) := by
    induction j with
    | zero => simp [e, t, hY0, hM0, cooling_height_starts_at_one]
    | succ j ih =>
      have hscale : 1 + 4 * a * δ ≤ Real.exp (4 * a * δ) := by
        simpa [add_comm, mul_assoc] using Real.add_one_le_exp (4 * a * δ)
      have hgrowth : Real.exp (4 * a * δ) * (t j * C * Real.exp (4 * a * t j)) =
          t j * C * Real.exp (4 * a * t (j + 1)) := by
        rw [hsucc, show 4 * a * (t j + δ) = (4 * a * t j) + (4 * a * δ) by ring, Real.exp_add]
        ring
      have he1 : 1 ≤ Real.exp (4 * a * t (j + 1)) :=
        Real.one_le_exp_iff.mpr (by positivity)
      calc
        _ ≤ (1 + 4 * a * δ) * |e j| + δ * C := hrec j (by omega)
        _ ≤ Real.exp (4 * a * δ) * (t j * C * Real.exp (4 * a * t j)) + δ * C :=
          add_le_add (mul_le_mul hscale (ih (by omega)) (abs_nonneg _) (by positivity)) le_rfl
        _ ≤ t j * C * Real.exp (4 * a * t (j + 1)) +
            (δ * C) * Real.exp (4 * a * t (j + 1)) := by
          rw [hgrowth]
          exact add_le_add le_rfl (le_mul_of_one_le_right (mul_nonneg hδ hC) he1)
        _ = _ := by rw [hsucc]; ring
  change |Y n - coolingHeight a (t n)| ≤ B + t n * C * Real.exp (4 * a * t n)
  rw [show Y n - coolingHeight a (t n) = M n + e n by dsimp [e]; ring]
  exact (abs_add_le _ _).trans (add_le_add (hnoise n hn) (hbound n hn))

theorem cooling_energy_strictAnti {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (coolingEnergy a) (Ici 0) := by
  intro s hs t _ hst
  exact Real.rpow_lt_rpow_of_neg (cooling_base_pos ha hs)
    (add_lt_add_right (mul_lt_mul_of_pos_left hst (by positivity : 0 < 3 * a)) 1) (by norm_num)

theorem cooling_threshold {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hθ₁ : θ < 1) :
    0 < coolingThresholdClock a θ ∧ coolingEnergy a (coolingThresholdClock a θ) = θ := by
  have hpower : 1 < θ ^ (-(3 / 2) : ℝ) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hθ hθ₁ (by norm_num)
  constructor
  · exact div_pos (sub_pos.mpr hpower) (by positivity)
  · unfold coolingEnergy coolingThresholdClock
    rw [show 1 + 3 * a * ((θ ^ (-(3 / 2) : ℝ) - 1) / (3 * a)) =
        θ ^ (-(3 / 2) : ℝ) by field_simp [ha.ne']; ring]
    rw [← Real.rpow_mul hθ.le]
    norm_num

/-- Convert a path comparison at two fixed times into a first-hit bracket.
A downward jump through the threshold counts as a hit. -/
theorem cooling_first_passage_bracket {a θ lo hi : ℝ} {Y : ℝ → ℝ}
    (ha : 0 < a) (hθ : 0 < θ) (hθ₁ : θ < 1) (hlo : 0 ≤ lo)
    (hbefore : lo < coolingThresholdClock a θ) (hafter : coolingThresholdClock a θ < hi)
    (hmono : AntitoneOn Y (Ici 0))
    (hl : |Y lo - coolingEnergy a lo| < coolingEnergy a lo - θ)
    (hh : |Y hi - coolingEnergy a hi| < θ - coolingEnergy a hi) :
    0 < min (coolingEnergy a lo - θ) (θ - coolingEnergy a hi) ∧
      sInf {s : ℝ | 0 ≤ s ∧ Y s ≤ θ} ∈ Icc lo hi := by
  obtain ⟨hc, hE⟩ := cooling_threshold ha hθ hθ₁
  have hYlo : θ < Y lo := by linarith [(abs_lt.mp hl).1]
  have hYhi : Y hi < θ := by linarith [(abs_lt.mp hh).2]
  have hhi : 0 ≤ hi := hc.le.trans hafter.le
  have hanti := cooling_energy_strictAnti ha
  refine ⟨lt_min (sub_pos.mpr ?_) (sub_pos.mpr ?_), ?_⟩
  · rw [← hE]
    exact hanti hlo hc.le hbefore
  · rw [← hE]
    exact hanti hc.le hhi hafter
  have hmem : hi ∈ {s : ℝ | 0 ≤ s ∧ Y s ≤ θ} := ⟨hhi, hYhi.le⟩
  have hlower : ∀ s ∈ {s : ℝ | 0 ≤ s ∧ Y s ≤ θ}, lo ≤ s := by
    intro s hs
    by_contra! h
    exact (hYlo.trans_le (hmono hs.1 hlo h.le)).not_ge hs.2
  exact ⟨le_csInf ⟨hi, hmem⟩ hlower, csInf_le ⟨lo, hlower⟩ hmem⟩

#print axioms cooling_height_ode
#print axioms cooling_height_bounds
#print axioms cooling_energy_eq_height_sq
#print axioms cooling_height_starts_at_one
#print axioms cooling_quartic_lipschitz
#print axioms cooling_height_lipschitz
#print axioms cooling_height_euler_error
#print axioms cooling_trial_comparison
#print axioms cooling_energy_strictAnti
#print axioms cooling_threshold
#print axioms cooling_first_passage_bracket

end SixBirdsBH.Replica.Gravitational
