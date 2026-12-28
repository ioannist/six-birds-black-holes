import SixBirdsBH.Limits.OptimizedBudget.TupleMoments
import SixBirdsBH.Limits.OptimizedBudget.TupleType
import SixBirdsBH.Limits.EarlyClassical.Return

/-! Finite moment bounds returned to the ORIGINAL current-prefix schedule.
A target hit supplies a real blank correction and one shared support union.
The concrete histogram targets earn support and nonemptiness internally.
Only positive actual clocks use prefix uniformity; clock zero is not covered.
No final-channel substitution, moment premise, or limiting claim occurs. -/
noncomputable section
namespace SixBirdsBH.Limits.OptimizedBudget.OriginalTupleReturn
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Evaporation.NormalizerFrames
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open TupleSupport TupleMoments
universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {m n : ℕ} {order : ClassicalWires D F Z≃Fin (n+1)}

/-- Actual physical sites are obtained from the declared original wire order;
there is no separately supplied coordinate or channel oracle. -/
private def physicalSites {a : ℕ} (ha : a ≤ n+1) : Fin a ↪ ClassicalWires D F Z :=
  (Fin.castLEEmb ha).trans order.symm.toEmbedding

theorem original_classical_target_failure (e : D≃Fin m)
    (sites : Fin (m+m) ↪ ClassicalWires D F Z)
    (c : EvaporationClock (n+1)) (hc : 0 < c.val) (b : ℕ)
    (B : Finset (GramTuple (ClassicalWires D F Z) m (isotropicGram m))) (hB : B.Nonempty)
    (hsupport : ∀p∈B,(unionSupport m (interiorSet (order:=order) c) p.val).card ≤ b) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>b < descriptiveBudget (sampledSchedule x.1 x.2) c) ≤ (classicalWalshEnvelope B-(classicalMean B)^2)/(classicalMean B)^2 := by
  have hfailure : eventMass (scheduleLaw (order:=order))
      (fun x=>b < descriptiveBudget (sampledSchedule x.1 x.2) c) ≤ eventMass (scheduleLaw (order:=order))
        (fun x=>classicalCount e B (prefixChannel x.1 x.2 c)=0) := by
    apply eventMass_mono
    intro x hx
    have hno (eta : TupleCorrectionKernels.Corrections Z m) :
        gramTupleAction (prefixChannel x.1 x.2 c) (DiaryTuples.classicalTuple (F:=F) e eta)∉B := by
      intro hmem
      have hs := hsupport _ hmem
      have hw : (unionSupport m (interiorSet (order:=order) c)
          (fun i=>wordBinary ((sampledSchedule x.1 x.2).compiled c.val)
            ((DiaryTuples.classicalTuple (F:=F) e eta).val i))).card ≤ b := by
        simpa only [gramTupleAction,prefix_label_image] using hs
      have hle := (DiaryTuples.classical_budget_iff (sampledSchedule x.1 x.2) c e b).mpr ⟨eta,hw⟩
      exact (Nat.not_lt_of_ge hle) hx
    simp [classicalCount,eventCount,hno]
  have hp := eventMass_push (scheduleLaw (order:=order))
    (fun x=>prefixChannel x.1 x.2 c) (fun C=>classicalCount e B C=0)
  rw [prefix_channel_marginal c hc] at hp
  apply hfailure.trans
  rw [←hp]
  exact classical_no_hit_walsh e sites B hB

theorem original_operational_target_failure (e : D≃Fin m)
    (sites : Fin (m+m) ↪ ClassicalWires D F Z)
    (c : EvaporationClock (n+1)) (hc : 0 < c.val) (b : ℕ)
    (B : Finset (GramTuple (ClassicalWires D F Z) m (isotropicGram m))) (hB : B.Nonempty)
    (hsupport : ∀p∈B,(unionSupport m (interiorSet (order:=order) c) p.val).card ≤ b) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>b < operationalBudget (sampledSchedule x.1 x.2) c) ≤ (classicalWalshEnvelope B-(classicalMean B)^2)/(classicalMean B)^2 := by
  simpa only [classical_budgets_equal] using
    original_classical_target_failure e sites c hc b B hB hsupport

theorem original_coherent_target_failure (e : D≃Fin m)
    (sites : Fin (m+2*m) ↪ ClassicalWires D F Z)
    (c : EvaporationClock (n+1)) (hc : 0 < c.val) (b : ℕ)
    (B : Finset (GramTuple (ClassicalWires D F Z) (2*m) (hyperbolicGram m))) (hB : B.Nonempty)
    (hsupport : ∀p∈B,(unionSupport (2*m) (interiorSet (order:=order) c) p.val).card ≤ b) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>b < coherentBudget (sampledSchedule x.1 x.2) c) ≤ (coherentWalshEnvelope B-(coherentMean B)^2)/(coherentMean B)^2 := by
  have hfailure : eventMass (scheduleLaw (order:=order))
      (fun x=>b < coherentBudget (sampledSchedule x.1 x.2) c) ≤ eventMass (scheduleLaw (order:=order))
        (fun x=>coherentCount e B (prefixChannel x.1 x.2 c)=0) := by
    apply eventMass_mono
    intro x hx
    have hno (eta : TupleCorrectionKernels.Corrections Z (2*m)) :
        gramTupleAction (prefixChannel x.1 x.2 c) (DiaryTuples.coherentTuple (F:=F) e eta)∉B := by
      intro hmem
      have hs := hsupport _ hmem
      have hw : (unionSupport (2*m) (interiorSet (order:=order) c)
          (fun i=>wordBinary ((sampledSchedule x.1 x.2).compiled c.val)
            ((DiaryTuples.coherentTuple (F:=F) e eta).val i))).card ≤ b := by
        simpa only [gramTupleAction,prefix_label_image] using hs
      have hle := (DiaryTuples.coherent_budget_iff (sampledSchedule x.1 x.2) c e b).mpr ⟨eta,hw⟩
      exact (Nat.not_lt_of_ge hle) hx
    simp [coherentCount,eventCount,hno]
  have hp := eventMass_push (scheduleLaw (order:=order))
    (fun x=>prefixChannel x.1 x.2 c) (fun C=>coherentCount e B C=0)
  rw [prefix_channel_marginal c hc] at hp
  apply hfailure.trans
  rw [←hp]
  exact coherent_no_hit_walsh e sites B hB

/-- The concrete q=4^m target itself earns all applicability assumptions.
The only size premise pays actual marked physical wires. -/
theorem original_classical_type_failure (e : D≃Fin m) (hm : 0 < m)
    (hsize : m+m ≤ n+1) (c : EvaporationClock (n+1)) (hc : 0 < c.val) (b : ℕ)
    (hb : 4^m-1 ≤ b) (hbh : b ≤ (interiorSet (order:=order) c).card) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>b < descriptiveBudget (sampledSchedule x.1 x.2) c) ≤ (classicalWalshEnvelope (TupleType.classicalTarget m (interiorSet (order:=order) c) b)-
        (classicalMean (TupleType.classicalTarget m (interiorSet (order:=order) c) b))^2)/
        (classicalMean (TupleType.classicalTarget m (interiorSet (order:=order) c) b))^2 := by
  exact original_classical_target_failure e (physicalSites (order:=order) hsize) c hc b _
    (TupleType.classical_target_nonempty m hm _ b hb hbh)
    (fun p hp=>(TupleType.classical_target_support m hm _ b hb hbh p hp).le)

theorem original_operational_type_failure (e : D≃Fin m) (hm : 0 < m)
    (hsize : m+m ≤ n+1) (c : EvaporationClock (n+1)) (hc : 0 < c.val) (b : ℕ)
    (hb : 4^m-1 ≤ b) (hbh : b ≤ (interiorSet (order:=order) c).card) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>b < operationalBudget (sampledSchedule x.1 x.2) c) ≤ (classicalWalshEnvelope (TupleType.classicalTarget m (interiorSet (order:=order) c) b)-
        (classicalMean (TupleType.classicalTarget m (interiorSet (order:=order) c) b))^2)/
        (classicalMean (TupleType.classicalTarget m (interiorSet (order:=order) c) b))^2 := by
  simpa only [classical_budgets_equal] using original_classical_type_failure e hm hsize c hc b hb hbh

theorem original_coherent_type_failure (e : D≃Fin m) (hm : 0 < m)
    (hsize : m+2*m ≤ n+1) (c : EvaporationClock (n+1)) (hc : 0 < c.val) (b : ℕ)
    (hb : 4^(2*m)-1 ≤ b) (hbh : b ≤ (interiorSet (order:=order) c).card) :
    eventMass (scheduleLaw (order:=order))
      (fun x=>b < coherentBudget (sampledSchedule x.1 x.2) c) ≤ (coherentWalshEnvelope (TupleType.quantumTarget m (interiorSet (order:=order) c) b)-
        (coherentMean (TupleType.quantumTarget m (interiorSet (order:=order) c) b))^2)/
        (coherentMean (TupleType.quantumTarget m (interiorSet (order:=order) c) b))^2 := by
  exact original_coherent_target_failure e (physicalSites (order:=order) hsize) c hc b _
    (TupleType.quantum_target_nonempty m hm _ b hb hbh)
    (fun p hp=>(TupleType.quantum_target_support m hm _ b hb hbh p hp).le)

end SixBirdsBH.Limits.OptimizedBudget.OriginalTupleReturn
