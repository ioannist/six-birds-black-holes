import SixBirdsBH.Closure.Approximate.SelectedEarlyOperational
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The quantitative half-evaporation boundary from the earned finite
budget bracket, at the same logarithmic window used in the paper. -/
noncomputable section
open scoped Topology
open Filter

namespace SixBirdsBH.Closure.Approximate.SelectedBudgetLimit
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.EarlyClassical
open NativeLaw SelectedNativeHistory SelectedEarlyFailure SelectedEarlyOperational SelectedLateClassical

/-- The selected family's original logarithmic buffer. -/
def buffer (h : ℕ) : ℕ := 5 + Nat.clog 2 (h+1)

/-- The normalized error follows from the actual finite integer brackets.
The extra one includes the half-wire offset at odd width. -/
theorem budget_normalization (h w t b : ℕ)
    (hl : h+1-(t+w) ≤ b) (hu : b ≤ min (2*h+1) (max t (h+1+w))-t) :
    |(b:ℝ)/(2*h+1) - max 0 (1/2-(t:ℝ)/(2*h+1))| ≤ ((w:ℝ)+1)/(2*h+1) := by
  let n : ℝ := 2*h+1
  have hn : 0 < n := by dsimp [n]; positivity
  have hL : (h:ℝ)+1 ≤ (t:ℝ)+w+b := by
    exact_mod_cast (show h+1 ≤ t+w+b by omega)
  have hU : b = 0 ∨ b+t ≤ h+1+w := by omega
  have he : (b:ℝ)-max 0 (n/2-(t:ℝ)) ≤ (w:ℝ)+1 := by
    rcases hU with hb|hb
    · norm_cast
      rw [hb]
      linarith [le_max_left (0:ℝ) (n/2-t),show (0:ℝ) ≤ w by positivity]
    · have hB : (b:ℝ)+t ≤ (h:ℝ)+1+w := by exact_mod_cast hb
      dsimp [n]
      linarith [le_max_right (0:ℝ) ((2*(h:ℝ)+1)/2-t)]
  have he' : -((w:ℝ)+1) ≤ (b:ℝ)-max 0 (n/2-(t:ℝ)) := by
    rcases le_total (0:ℝ) (n/2-t) with hh|hh
    · rw [max_eq_right hh]
      dsimp [n]
      linarith
    · rw [max_eq_left hh]
      linarith [show (w:ℝ) ≥ 0 by positivity,show (b:ℝ) ≥ 0 by positivity]
  have hmax : max 0 (1/2-(t:ℝ)/n) = (max 0 (n/2-(t:ℝ)))/n := by
    have hhalf : (1/2 : ℝ) = (n/2)/n := by field_simp
    rw [hhalf,← sub_div]
    rcases le_total (0:ℝ) (n/2-t) with hh|hh
    · rw [max_eq_right hh,max_eq_right (div_nonneg hh hn.le)]
    · rw [max_eq_left hh,max_eq_left (div_nonpos_of_nonpos_of_nonneg hh hn.le),zero_div]
  change |(b:ℝ)/n-max 0 (1/2-(t:ℝ)/n)| ≤ _
  rw [hmax,← sub_div,abs_div,abs_of_pos hn]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨he',he⟩) hn.le

private theorem argument_limit : Tendsto (fun h : ℕ => (h:ℝ)+1) atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

private theorem buffer_estimate (h : ℕ) :
    ((buffer h:ℕ):ℝ)+1 ≤ 7+Real.log ((h:ℝ)+1)/Real.log 2 := by
  by_cases hh : h = 0
  · subst h
    norm_num [buffer,Nat.clog_one_right]
  · have hh' : 1 < h+1 := by omega
    have hk : 0 < Nat.clog 2 (h+1) := Nat.clog_pos (by decide) hh'
    have hpow : (2:ℝ)^(Nat.clog 2 (h+1)-1) < (h:ℝ)+1 := by
      exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < (2:ℕ)) hh'
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow,Nat.cast_sub (by omega : 1 ≤ Nat.clog 2 (h+1)),Nat.cast_one] at hlog
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv := (lt_div_iff₀ hlog2).mpr hlog
    unfold buffer
    push_cast
    linarith

theorem normalized_error_limit :
    Tendsto (fun h : ℕ => (((buffer h:ℕ):ℝ)+1)/(2*(h:ℝ)+1)) atTop (𝓝 0) := by
  have hA : Tendsto (fun h : ℕ => 7/((h:ℝ)+1)) atTop (𝓝 0) :=
    argument_limit.const_div_atTop 7
  have hlog : Tendsto (fun y : ℝ => Real.log y/y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have hB : Tendsto (fun h : ℕ => (Real.log ((h:ℝ)+1)/((h:ℝ)+1))/Real.log 2) atTop (𝓝 0) := by
    have hh := (hlog.comp argument_limit).div_const (Real.log 2)
    simpa [Function.comp_def] using hh
  have hsum : Tendsto (fun h : ℕ => 7/((h:ℝ)+1)+(Real.log ((h:ℝ)+1)/((h:ℝ)+1))/Real.log 2)
      atTop (𝓝 0) := by simpa using hA.add hB
  refine squeeze_zero (fun h => by positivity) (fun h => ?_) hsum
  calc
    _ ≤ (((buffer h:ℕ):ℝ)+1)/((h:ℝ)+1) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith [show (0:ℝ) ≤ h by positivity]
    _ ≤ (7+Real.log ((h:ℝ)+1)/Real.log 2)/((h:ℝ)+1) :=
      div_le_div_of_nonneg_right (buffer_estimate h) (by positivity)
    _ = _ := by ring

/-- The two failure allowances on the same word at the original buffer. -/
def failureAllowance (h : ℕ) : ℝ :=
  min 1 ((2:ℝ)^(2*h+1)*Real.exp (-(2:ℝ)^(2*h+1)/12288)) +
    min 1 (256/(4:ℝ)^buffer h + 192/(2:ℝ)^(h+1+buffer h))

theorem selected_buffer_bracket_failure {h : ℕ}
    (order : Physical (Fin (2*h)) ≃ Fin (2*h+1)) (q : Physical (Fin (2*h)))
    (net : SelectedExactRecovery.Source (2*h)) (concentration : HaarConcentration (Fin (2*h))) :
    eventMass (selectedLaw order q net) (fun x => ¬operationalBudgetBracket order x (buffer h)) ≤
      failureAllowance h :=
  selected_operational_budget_failure order q net (buffer h) (by unfold buffer; omega) concentration

theorem failure_allowance_limit : Tendsto failureAllowance atTop (𝓝 0) := by
  let C : ℝ := 2*12288^2+256+192
  refine squeeze_zero (fun h => ?_) (fun h => ?_) (argument_limit.const_div_atTop C)
  · unfold failureAllowance
    exact add_nonneg (le_min zero_le_one (by positivity)) (le_min zero_le_one (by positivity))
  · let N := (2:ℝ)^(2*h+1)
    let x := N/12288
    have hx : 0 < x := by dsimp [x,N]; positivity
    have hN : (h:ℝ)+1 ≤ N := by
      dsimp [N]
      exact_mod_cast (show h+1 ≤ 2^(2*h+1) from
        (show h+1 ≤ 2*h+1 by omega).trans (Nat.lt_pow_self (by decide : 1 < 2)).le)
    have he : x^2/2 ≤ Real.exp x := by linarith [Real.quadratic_le_exp_of_nonneg hx.le]
    have hP : N*Real.exp (-N/12288) ≤ (2*12288^2)/((h:ℝ)+1) := by
      rw [show -N/12288 = -x by simp [x,neg_div],Real.exp_neg]
      calc
        _ ≤ N*(x^2/2)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) he) (by dsimp [N]; positivity)
        _ = (2*12288^2)/N := by
          dsimp [x]
          have hn : N ≠ 0 := by dsimp [N]; positivity
          field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hN
    have hw : h+1 ≤ 2^buffer h :=
      (Nat.le_pow_clog (by decide : 1 < 2) (h+1)).trans
        (Nat.pow_le_pow_right (by decide) (by unfold buffer; omega))
    have h4 : (h:ℝ)+1 ≤ (4:ℝ)^buffer h := by
      exact_mod_cast hw.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
    have h2 : (h:ℝ)+1 ≤ (2:ℝ)^(h+1+buffer h) := by
      exact_mod_cast hw.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    unfold failureAllowance
    calc
      _ ≤ N*Real.exp (-N/12288) + (256/(4:ℝ)^buffer h + 192/(2:ℝ)^(h+1+buffer h)) :=
        add_le_add (min_le_right _ _) (min_le_right _ _)
      _ ≤ (2*12288^2)/((h:ℝ)+1) + (256/((h:ℝ)+1)+192/((h:ℝ)+1)) :=
        add_le_add hP (add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity) h4)
          (div_le_div_of_nonneg_left (by positivity) (by positivity) h2))
      _ = _ := by dsimp [C]; ring

/-- At radiation-only access no decoder succeeds before the lower clock,
and both paid decoders are present by the upper clock. The count excludes
clock zero and retains the exact terminal fallback. -/
theorem selected_radiation_window {h L : ℕ} (order : Physical (Fin (2*h)) ≃ Fin (2*h+1))
    (x : History order L) (w : ℕ) (hg : operationalBudgetBracket order x w)
    (c : EvaporationClock (2*h+1)) (ht : 0 < c.val) :
    (eitherRecovery order x c.val (radiationSet (order:=order) c) → h+1-w ≤ c.val) ∧
    (min (2*h+1) (h+1+w) ≤ c.val →
      ∃ chart : Selected (radiationSet (order:=order) c) ≃ Radiation order c.val,
        (∀ p, (chart p).val = p.val) ∧
        ((c.val < 2*h+1 ∧ properLateTargets order x c.val c.val) ∨
          (c.val = 2*h+1 ∧ fullAccessTargets order x c.val))) := by
  obtain ⟨hl,hu⟩ := hg c ht
  refine ⟨?_,?_⟩
  · intro hs
    have he := hl ∅ (by simp [LegalInterior]) (by simpa [accessSet] using hs)
    simp only [Finset.card_empty] at he
    omega
  · intro hs
    have hc := c.isLt
    have hcut : min (2*h+1) (max c.val (h+1+w)) = c.val := by omega
    dsimp only [legalLateTargets] at hu
    rw [hcut] at hu
    obtain ⟨J,_,hcard,chart,hchart,hready⟩ := hu
    have hempty : J = ∅ := Finset.card_eq_zero.mp (by simpa using hcard)
    subst J
    let e : Selected (radiationSet (order:=order) c) ≃ Selected (accessSet (order:=order) c ∅) :=
      Equiv.subtypeEquivRight (fun p => by simp [accessSet])
    exact ⟨e.trans chart,fun p => hchart (e p),hready⟩

/-- Both boundary clocks have the same quantitative half-time error bound
when the lower clock is positive. -/
theorem boundary_normalization (h w b : ℕ) (hl : h+1-w ≤ b)
    (hu : b ≤ min (2*h+1) (h+1+w)) :
    |(b:ℝ)/(2*h+1)-1/2| ≤ ((w:ℝ)+1)/(2*h+1) := by
  simpa using budget_normalization h w 0 b (by simpa using hl) (by simpa using hu)

/-- Uniform success of the finite budget brackets as the physical width
grows, for any net in the originally selected family at each width. -/
theorem selected_bracket_probability_limit
    (order : ∀ h : ℕ, Physical (Fin (2*h)) ≃ Fin (2*h+1))
    (q : ∀ h : ℕ, Physical (Fin (2*h))) (net : ∀ h : ℕ, SelectedExactRecovery.Source (2*h))
    (concentration : ∀ h : ℕ, HaarConcentration (Fin (2*h))) :
    Tendsto (fun h => eventMass (selectedLaw (order h) (q h) (net h))
      (fun x => ¬operationalBudgetBracket (order h) x (buffer h))) atTop (𝓝 0) := by
  exact squeeze_zero (fun _ => eventMass_nonneg _ _) (fun h =>
    selected_buffer_bracket_failure (order h) (q h) (net h) (concentration h)) failure_allowance_limit

#print axioms budget_normalization
#print axioms normalized_error_limit
#print axioms selected_buffer_bracket_failure
#print axioms failure_allowance_limit
#print axioms selected_radiation_window
#print axioms boundary_normalization
#print axioms selected_bracket_probability_limit

end SixBirdsBH.Closure.Approximate.SelectedBudgetLimit
