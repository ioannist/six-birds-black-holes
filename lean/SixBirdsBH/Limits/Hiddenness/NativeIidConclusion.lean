import SixBirdsBH.Limits.Hiddenness.CriticalReadout
import SixBirdsBH.Limits.Hiddenness.HaarOrbitInputs
import SixBirdsBH.Limits.Hiddenness.NativeWindowRates

/-! The two conclusions of the long iid words proposition on one draw.
The public exact tests supply the fixed gate and four-copy inputs only. -/
noncomputable section
open Filter
open scoped Matrix Topology
namespace SixBirdsBH.Limits.Hiddenness.NativeIidConclusion
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open NativeWordSource NativeWindowReturn NativeRows AdjacentHaarComparison
open UniformNearestBins CriticalReadout HaarOrbitInputs CatalogueIidReturn
open EarlyClassical (eventMass)

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

theorem union_three {T : Type} [Fintype T] (μ : FiniteLaw T) (a p u v : T → Prop)
    (h : ∀ x, a x → p x ∨ u x ∨ v x) :
    eventMass μ a ≤ eventMass μ p + (eventMass μ u + eventMass μ v) := by
  classical
  unfold eventMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun x _ => ?_)
  have hx := μ.nonneg x
  have ha := h x
  split_ifs <;> first | linarith | tauto

theorem far_bill (n : ℕ) :
    8*(n+2+1:ℝ)*(2/(n+2:ℝ))^(n+2)+2*(n+2+1:ℝ)/(2:ℝ)^(3*(n+2)) =
      NativeWindowRates.failureBill (n+2) := by
  unfold NativeWindowRates.failureBill
  rw [pow_mul]
  norm_num [div_pow, div_eq_mul_inv]

section Layout
variable {D F Z : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    [Fintype Z] [DecidableEq Z] [Nonempty (ClassicalWires D F Z)] {n L : ℕ}

def Bad (j : ℕ) (hj : 0 < j) (ε : ℝ)
    (order : Wires D F Z ≃ Fin (n+2)) {depth : Fin (n+1) → ℕ}
    (x : NativeHistory order L depth) : Prop :=
  PositiveOutside j hj order (width j (n+2) (Fintype.card D)) x ∨
  (∃ c, ENNReal.ofReal ε < classicalCD j hj order x c) ∨
  ∃ c, ENNReal.ofReal ε < quantumCD j hj order x c

theorem finite_return (pub : MeckesMeckesCor17) (variance : FourthMoment)
    (j : ℕ) (hj : 0 < j) (order : Wires D F Z ≃ Fin (n+2)) (depth : Fin (n+1) → ℕ)
    (k q ε : ℝ) (hk : 0 < k) (hq : 0 < q) (hgap : SelectedGap k) (hg : Margin j q)
    (hw : Enough (Fintype.card D) (n+2) q) (hn : 4 ≤ n+2)
    (hL : depthBound k j (n+2) ≤ L) (he : CriticalRates.entropyBill j (n+2) ≤ ε) :
    eventMass (nativeHistoryLaw order L depth) (Bad j hj ε order) ≤
      NativeWindowRates.failureBill (n+2) + CriticalRates.failureBill (16/q^2) (n+2) := by
  have hfar := (selected_far_return pub j hj order L depth k hk hL hgap).trans_eq (far_bill n)
  have hc := selected_all_clocks j hj order L depth k q hk hq hn hL hgap
    (fun c l x => actual hj hq hg (Nat.zero_le _) hw order x
      (classicalScheduleInitial (Z:=Z) l.1 l.2).marginalRight c)
    (fun c f x => actual hj hq hg le_rfl hw order x
      (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight c)
    (fun c l => (specialize variance (by omega) order c l (fun _ => false)).1)
    (fun c f => (specialize variance (by omega) order c ((fun _ => false),f) f).2)
  apply le_trans _ (add_le_add hfar hc)
  apply union_three
  intro x hx
  rcases hx with hp | ⟨c,hu⟩ | ⟨c,hv⟩
  · exact Or.inl hp
  · exact Or.inr (Or.inl ⟨c,lt_of_le_of_lt (ENNReal.ofReal_le_ofReal he) hu⟩)
  · exact Or.inr (Or.inr ⟨c,lt_of_le_of_lt (ENNReal.ofReal_le_ofReal he) hv⟩)
end Layout

/-- Uniform in the layout, emission depths and the choice of sufficiently
long word length. Fix the precision and diary width before the limit. -/
def Conclusion (k : ℝ) : Prop :=
  ∀ (j m : ℕ) (hj : 0 < j) (ε δ : ℝ), 0 < ε → 0 < δ →
    ∀ᶠ n : ℕ in atTop, ∀ (D F Z : Type) [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
      [Fintype Z] [DecidableEq Z] [Nonempty (ClassicalWires D F Z)]
      (order : Wires D F Z ≃ Fin (n+2)) (L : ℕ) (depth : Fin (n+1) → ℕ),
      Fintype.card D = m → depthBound k j (n+2) ≤ L →
      eventMass (nativeHistoryLaw order L depth) (Bad j hj ε order) < δ

theorem both (pub : MeckesMeckesCor17) (variance : FourthMoment)
    (k : ℝ) (hk : 0 < k) (hgap : SelectedGap k) : Conclusion k := by
  intro j m hj ε δ hε hδ
  obtain ⟨q,hq,hg⟩ := UniformNearestBins.uniform j
  have hsum : Tendsto (fun N => NativeWindowRates.failureBill N +
      CriticalRates.failureBill (16/q^2) N) atTop (𝓝 0) := by
    simpa only [add_zero] using NativeWindowRates.failureBill_limit.add
      (CriticalRates.failureBill_limit (16/q^2) (by positivity))
  have hs : Tendsto (fun n : ℕ => n+2) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n 2) tendsto_id
  filter_upwards [hs.eventually (enough_eventually m hq),
    hs.eventually (eventually_ge_atTop 4),
    hs.eventually ((CriticalRates.entropyBill_limit j hj).eventually (gt_mem_nhds hε)),
    hs.eventually (hsum.eventually (gt_mem_nhds hδ))] with n hw hn he hp
  intro D F Z _ _ _ _ _ _ _ order L depth hm hL
  subst m
  exact lt_of_le_of_lt (finite_return pub variance j hj order depth k q ε hk hq hgap hg hw hn hL
    (le_of_lt he)) hp

open NativeEscapeApplicability
theorem selected (pub : MeckesMeckesCor17) (variance : FourthMoment)
    (published5 : bhhThm5Qubits) (published128 : bhhPublished128)
    (hinj : Function.Injective localUnitary) (hdet : ∀ j, (localUnitary j).val.det = 1)
    (halg : ∀ j a b, IsAlgebraic ℚ ((localUnitary j).val a b))
    (hi : ∀ j, (localUnitary j).valᴴ = (localUnitary (inverseIndex j)).val)
    (letters : ∀ g : NativeLetter Bool, ∃ p : Phase,
      scalar p • g.matrix ∈ Submonoid.closure (Set.range (fun j => (localUnitary j).val)))
    (central : ∀ p : Phase, scalar p ^ 4 = 1 →
      scalar p⁻¹ • (1 : Op Site) ∈ Submonoid.closure (Set.range (fun j => (localUnitary j).val))) :
    ∃ k : ℝ, 0 < k ∧ Conclusion k := by
  obtain ⟨k,hk,hgap⟩ := selected_comparison_gap published5 published128 hinj hdet halg hi letters central
  exact ⟨k,hk,both pub variance k hk hgap⟩

#print axioms union_three
#print axioms far_bill
#print axioms finite_return
#print axioms both
#print axioms selected
end SixBirdsBH.Limits.Hiddenness.NativeIidConclusion
