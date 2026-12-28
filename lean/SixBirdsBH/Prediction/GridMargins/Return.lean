import SixBirdsBH.Prediction.GridMargins.Loss
import SixBirdsBH.Prediction.GridMargins.Scalar

noncomputable section
open scoped BigOperators ENNReal
namespace SixBirdsBH.Prediction.GridMargins
open SixBirdsBH.Evaporation SixBirdsBH.Information SixBirdsBH.Prediction

variable {N r : ℕ}
def lastClock (N : ℕ) : EvaporationClock N := ⟨N-1,by omega⟩

theorem lastClock_emits (hN : 0<N) : (lastClock N).val<N := by
  dsimp [lastClock]; omega

theorem lastClock_next (hN : 0<N) : nextClock (lastClock N)=terminalClock N := by
  apply Fin.ext
  simp only [nextClock,lastClock,terminalClock]
  omega

theorem scaledIndex_zero (N r : ℕ) : scaledIndex N r 0=0 := by
  apply Fin.ext
  simp [scaledIndex,entropyIndex]

theorem hawkEntropy_ne_zero (hN : 0<N) (hr : 0<r) (s : Entropy N r) :
    hawkEntropy s≠0 := by
  intro he
  have hv := congrArg Fin.val he
  have hp : 0<r*N := Nat.mul_pos hr hN
  dsimp [hawkEntropy] at hv
  omega

variable {X Y A : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
  [Fintype A] [DecidableEq A]

theorem constant_future_entropy_zero (μ : FiniteLaw X) (q : X→Y) (next : X→A)
    (a : A) (ha : ∀ x,0<μ.mass x→next x=a) :
    conditionalEntropy μ q (fun x=>FiniteLaw.point (next x))=0 := by
  apply conditionalEntropy_zero_of_intrinsic_zero
  apply (intrinsicDeficit_zero_iff_fiber_constant _ _ _).mpr
  intro x y hx hy _
  rw [ha x hx,ha y hy]

variable {D F Z I : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
  {order : ClassicalWires D F Z ≃ Fin N}

theorem classical_last_future (S : I→LegalSchedule order)
    (μ : FiniteLaw (I × ((D→Bool)×(F→Bool)))) (hN : 0<N)
    (h : EvaporationClock N × (I × ((D→Bool)×(F→Bool))))
    (hh : 0<(μ.atClock (lastClock N)).mass h) :
    classicalHidden S r (scheduleMicroNext h)=(terminalClock N,0) := by
  have hc := μ.atClock_support (lastClock N) h hh
  rcases h with ⟨c,i,d,f⟩
  dsimp only at hc
  subst c
  change (nextClock (lastClock N),scaledIndex N r
    ((S i).entropy (classicalScheduleInitial d f) (nextClock (lastClock N)).val))=_
  rw [lastClock_next hN]
  change (terminalClock N,scaledIndex N r ((S i).entropy (classicalScheduleInitial d f) N))=_
  rw [classical_schedule_terminal,scaledIndex_zero]

theorem classical_last_mismatch (S : I→LegalSchedule order)
    (μ : FiniteLaw (I × ((D→Bool)×(F→Bool)))) (hN : 0<N) (hr : 0<r) :
    mismatchProbability (μ.atClock (lastClock N))
      (fun h => FiniteLaw.point (classicalHidden S r (scheduleMicroNext h)))
      (hawkNext ∘ classicalHidden S r)=1 := by
  apply point_mismatch_one
  intro h hh he
  have hf := classical_last_future (r:=r) S μ hN h hh
  have ht := emitting_support μ (lastClock N) (lastClock_emits hN)
    (classicalHidden S r) (fun _ => rfl) h hh
  have he2 := congrArg Prod.snd he
  rw [hf] at he2
  simp only [Function.comp_apply,hawkNext,if_neg ht,Prod.snd] at he2
  exact hawkEntropy_ne_zero hN hr _ he2.symm

theorem classical_last_conditional_entropy_zero (S : I→LegalSchedule order)
    (μ : FiniteLaw (I × ((D→Bool)×(F→Bool)))) (hN : 0<N) :
    conditionalEntropy (μ.atClock (lastClock N)) (classicalHidden S r)
      (fun h => FiniteLaw.point (classicalHidden S r (scheduleMicroNext h)))=0 :=
  constant_future_entropy_zero _ _ _ (terminalClock N,0) (classical_last_future S μ hN)

/-- Genuine conditional KL, even with hidden schedule retained, in nats. -/
theorem classical_last_KL (S : I→LegalSchedule order)
    (μ : FiniteLaw (I × ((D→Bool)×(F→Bool)))) (hN : 0<N) (hr : 0<r)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    (misspecification (μ.atClock (lastClock N)) (classicalHidden S r)
      (fun h => FiniteLaw.point (classicalHidden S r (scheduleMicroNext h)))
      (kernel η hη hη1)).toReal=Real.log ((r*N+1:ℕ)/η) := by
  rw [classical_hidden_KL S μ (lastClock N) (lastClock_emits hN) η hη hη1,
    classical_last_mismatch S μ hN hr,classical_last_conditional_entropy_zero S μ hN]
  simp [mismatchCost]

theorem classical_last_KL_finite (S : I→LegalSchedule order)
    (μ : FiniteLaw (I × ((D→Bool)×(F→Bool)))) (hN : 0<N)
    (η : ℝ) (hη : 0<η) (hη1 : η<1) :
    misspecification (μ.atClock (lastClock N)) (classicalHidden S r)
      (fun h => FiniteLaw.point (classicalHidden S r (scheduleMicroNext h)))
      (kernel η hη hη1)≠∞ :=
  emitting_KL_finite μ _ (lastClock_emits hN) _ (fun _=>rfl) η hη hη1

#print axioms lastClock_emits
#print axioms lastClock_next
#print axioms scaledIndex_zero
#print axioms hawkEntropy_ne_zero
#print axioms constant_future_entropy_zero
#print axioms classical_last_future
#print axioms classical_last_mismatch
#print axioms classical_last_conditional_entropy_zero
#print axioms classical_last_KL
#print axioms classical_last_KL_finite
end SixBirdsBH.Prediction.GridMargins
