import SixBirdsBH.Limits.OptimizedBudget.OrbitSupportConcentration
import SixBirdsBH.Limits.OptimizedBudget.CoherentFirstMoment
import SixBirdsBH.Limits.EarlyClassical.Return

/-! Upper tails of the ORIGINAL optimized one-diary budgets. One actually
chosen zero-blank correction supplies a legal candidate support (or shared
X/Z support union). The actual CURRENT-prefix marginal then returns the
physical orbit concentration bound. Formation is unrestricted. No final
channel transfer, independence, rate or asymptotic profile is assumed. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.OptimizedBudget
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Recovery.CosetOptimization
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D] [Unique D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin (n+1)}

private theorem current_prefix_event_return (c : EvaporationClock (n+1)) (hc : 0<c.val)
    (P : PhysicalNormalizerChannel (ClassicalWires D F Z) → Prop) :
    eventMass (scheduleLaw (order:=order)) (fun x => P (prefixChannel x.1 x.2 c)) =
      eventMass uniformChannelLaw P := by
  have hp := eventMass_push (scheduleLaw (order:=order))
    (fun x => prefixChannel x.1 x.2 c) P
  rw [prefix_channel_marginal c hc] at hp
  exact hp.symm

/-- The descriptive (hence also operational) budget is no larger than the
actual zero-blank corrected Z support on this same sampled schedule. -/
theorem original_classical_support_upper_tail (c : EvaporationClock (n+1))
    (hc : 0<c.val) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    eventMass (scheduleLaw (order:=order)) (fun x =>
      (((n+1-c.val : ℕ) : ℝ)*3/4 + epsilon) <
        (descriptiveBudget (sampledSchedule x.1 x.2) c : ℝ)) ≤
      (4/3 : ℝ)*(((n+1-c.val : ℕ) : ℝ)*3/16)/epsilon^2 := by
  let I := interiorSet (order:=order) c
  let p : NonzeroLabel (ClassicalWires D F Z) :=
    correctedAxisFor true (default : D) (0 : Z → ZMod 2)
  let P : PhysicalNormalizerChannel (ClassicalWires D F Z) → Prop := fun C =>
    epsilon ≤ |(interiorSupport I (labelImage C p.val)).card-(I.card : ℝ)*3/4|
  have hI : I.card = n+1-c.val := interiorSet_card c
  have hm : eventMass (scheduleLaw (order:=order)) (fun x =>
        (((n+1-c.val : ℕ) : ℝ)*3/4 + epsilon) <
          (descriptiveBudget (sampledSchedule x.1 x.2) c : ℝ)) ≤
      eventMass (scheduleLaw (order:=order)) (fun x => P (prefixChannel x.1 x.2 c)) := by
    apply eventMass_mono
    intro x hx
    have hb : descriptiveBudget (sampledSchedule x.1 x.2) c ≤
        (axisInteriorSupport (sampledSchedule x.1 x.2) c true
          (default : D) (0 : Z → ZMod 2)).card :=
      (classical_budget_le_iff_axisSmall _ c (default : D) _).mpr ⟨0,le_rfl⟩
    have hs : interiorSupport I (labelImage (prefixChannel x.1 x.2 c) p.val) =
        axisInteriorSupport (sampledSchedule x.1 x.2) c true
          (default : D) (0 : Z → ZMod 2) := by
      change interiorSupport (interiorSet (order:=order) c)
        (labelImage (prefixChannel x.1 x.2 c)
          (correctedAxisFor true (default : D) (0 : Z → ZMod 2)).val) = _
      rw [prefix_label_image]
      rfl
    have hbR : (descriptiveBudget (sampledSchedule x.1 x.2) c : ℝ) ≤
        (interiorSupport I (labelImage (prefixChannel x.1 x.2 c) p.val)).card := by
      rw [hs]
      exact_mod_cast hb
    have hx' : (I.card : ℝ)*3/4 + epsilon <
        (descriptiveBudget (sampledSchedule x.1 x.2) c : ℝ) := by
      simpa only [hI] using hx
    change epsilon ≤ |(interiorSupport I (labelImage (prefixChannel x.1 x.2 c) p.val)).card-
      (I.card : ℝ)*3/4|
    have hu : epsilon < (interiorSupport I (labelImage (prefixChannel x.1 x.2 c) p.val)).card-
        (I.card : ℝ)*3/4 := by linarith
    exact hu.le.trans (le_abs_self _)
  calc
    _ ≤ eventMass (scheduleLaw (order:=order)) (fun x => P (prefixChannel x.1 x.2 c)) := hm
    _ = eventMass uniformChannelLaw P := current_prefix_event_return c hc P
    _ ≤ (4/3 : ℝ)*((I.card : ℝ)*3/16)/epsilon^2 :=
      OrbitSupportConcentration.single_orbit_support_tail (.inl (default : D)) p I epsilon hepsilon
    _ = _ := by rw [hI]

/-- Coherent recovery uses the UNION for the chosen zero-blank X/Z pair;
its deviation is controlled by one channel acting on that actual pair. -/
theorem original_coherent_support_upper_tail (c : EvaporationClock (n+1))
    (hc : 0<c.val) (epsilon : ℝ) (hepsilon : 0<epsilon) :
    eventMass (scheduleLaw (order:=order)) (fun x =>
      (((n+1-c.val : ℕ) : ℝ)*15/16 + epsilon) <
        (coherentBudget (sampledSchedule x.1 x.2) c : ℝ)) ≤
      (8/3 : ℝ)*(((n+1-c.val : ℕ) : ℝ)*15/256)/epsilon^2 := by
  let I := interiorSet (order:=order) c
  let p : AntiPair (ClassicalWires D F Z) :=
    correctedAntiPair (default : D) ((0 : Z → ZMod 2),(0 : Z → ZMod 2))
  let P : PhysicalNormalizerChannel (ClassicalWires D F Z) → Prop := fun C =>
    epsilon ≤ |(PairBall.unionSupport I (antiAction C p).val).card-(I.card : ℝ)*15/16|
  have hI : I.card = n+1-c.val := interiorSet_card c
  have hm : eventMass (scheduleLaw (order:=order)) (fun x =>
        (((n+1-c.val : ℕ) : ℝ)*15/16 + epsilon) <
          (coherentBudget (sampledSchedule x.1 x.2) c : ℝ)) ≤
      eventMass (scheduleLaw (order:=order)) (fun x => P (prefixChannel x.1 x.2 c)) := by
    apply eventMass_mono
    intro x hx
    have hb : coherentBudget (sampledSchedule x.1 x.2) c ≤
        (axisInteriorSupport (sampledSchedule x.1 x.2) c false
          (default : D) (0 : Z → ZMod 2) ∪
        axisInteriorSupport (sampledSchedule x.1 x.2) c true
          (default : D) (0 : Z → ZMod 2)).card :=
      (coherent_budget_le_iff_pair_support _ c (default : D) _).mpr ⟨0,0,le_rfl⟩
    have hs : PairBall.unionSupport I (antiAction (prefixChannel x.1 x.2 c) p).val =
        axisInteriorSupport (sampledSchedule x.1 x.2) c false
          (default : D) (0 : Z → ZMod 2) ∪
        axisInteriorSupport (sampledSchedule x.1 x.2) c true
          (default : D) (0 : Z → ZMod 2) :=
      pair_union_prefix_return x.1 x.2 c (default : D) (0,0)
    have hbR : (coherentBudget (sampledSchedule x.1 x.2) c : ℝ) ≤
        (PairBall.unionSupport I (antiAction (prefixChannel x.1 x.2 c) p).val).card := by
      rw [hs]
      exact_mod_cast hb
    have hx' : (I.card : ℝ)*15/16 + epsilon <
        (coherentBudget (sampledSchedule x.1 x.2) c : ℝ) := by
      simpa only [hI] using hx
    change epsilon ≤ |(PairBall.unionSupport I (antiAction (prefixChannel x.1 x.2 c) p).val).card-
      (I.card : ℝ)*15/16|
    have hu : epsilon < (PairBall.unionSupport I (antiAction (prefixChannel x.1 x.2 c) p).val).card-
        (I.card : ℝ)*15/16 := by linarith
    exact hu.le.trans (le_abs_self _)
  calc
    _ ≤ eventMass (scheduleLaw (order:=order)) (fun x => P (prefixChannel x.1 x.2 c)) := hm
    _ = eventMass uniformChannelLaw P := current_prefix_event_return c hc P
    _ ≤ (8/3 : ℝ)*((I.card : ℝ)*15/256)/epsilon^2 :=
      OrbitSupportConcentration.anti_orbit_support_tail (.inl (default : D)) p I epsilon hepsilon
    _ = _ := by rw [hI]

end SixBirdsBH.Limits.OptimizedBudget
