import SixBirdsBH.Instruments.ReferenceProjective

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Instruments
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {R I O Ω Ψ K L : Type*} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype Ω] [DecidableEq Ω] [Fintype Ψ] [DecidableEq Ψ]
  [Fintype K] [Fintype L]

/-- Actual measured outcomes only. The preparation index is averaged away,
not inserted into the experimenter's record as an unmeasured target label. -/
def certainHistoryLaw (μ : FiniteLaw L) (source : L → Density (R × I))
    (M : FinitePOVM I Ω) (hM : ∀ ω,M.effect ω*M.effect ω=M.effect ω)
    (N : Instrument (R × I) O Ψ K) : FiniteLaw (Ω × Ψ) :=
  μ.mixture (fun l => (((luders M hM).withReference R).comp N).outcomeLaw (source l))

theorem certain_history_mass (μ : FiniteLaw L) (source : L → Density (R × I))
    (target : L → Ω) (M : FinitePOVM I Ω) (hM : ∀ ω,M.effect ω*M.effect ω=M.effect ω)
    (hp : ∀ l ψ,outcomeProbability M ψ (localMarginal (source l))=if ψ=target l then 1 else 0)
    (N : Instrument (R × I) O Ψ K) (ω : Ω) (ψ : Ψ) :
    (certainHistoryLaw μ source M hM N).mass (ω,ψ)=
      ∑ l,if ω=target l then μ.mass l*N.probability ψ (source l) else 0 := by
  unfold certainHistoryLaw FiniteLaw.mixture
  simp only [Instrument.outcomeLaw]
  simp_rw [reference_certain_continuation M hM _ _ (hp _)]
  apply Finset.sum_congr rfl
  intro l _
  by_cases he : ω=target l <;> simp [he]

/-- Forgetting the certain target record returns the original experiment law
of every physical continuation, even on correlated mixed sources. -/
theorem certain_history_continuation_return (μ : FiniteLaw L) (source : L → Density (R × I))
    (target : L → Ω) (M : FinitePOVM I Ω) (hM : ∀ ω,M.effect ω*M.effect ω=M.effect ω)
    (hp : ∀ l ψ,outcomeProbability M ψ (localMarginal (source l))=if ψ=target l then 1 else 0)
    (N : Instrument (R × I) O Ψ K) :
    (certainHistoryLaw μ source M hM N).push Prod.snd=μ.mixture (fun l => N.outcomeLaw (source l)) := by
  apply FiniteLaw.ext
  intro ψ
  change (∑ h : Ω × Ψ,if h.2=ψ then (certainHistoryLaw μ source M hM N).mass h else 0)=_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [certain_history_mass μ source target M hM hp N]
  rw [Finset.sum_comm]
  simp [FiniteLaw.mixture,Instrument.outcomeLaw]

/-- Free processing of the full continuation record is allowed; no budget is
silently imposed on the factor map used by a later descent/split theorem. -/
theorem certain_history_processed_return {B : Type*} [Fintype B] [DecidableEq B]
    (μ : FiniteLaw L) (source : L → Density (R × I)) (target : L → Ω)
    (M : FinitePOVM I Ω) (hM : ∀ ω,M.effect ω*M.effect ω=M.effect ω)
    (hp : ∀ l ψ,outcomeProbability M ψ (localMarginal (source l))=if ψ=target l then 1 else 0)
    (N : Instrument (R × I) O Ψ K) (f : Ψ → B) :
    ((certainHistoryLaw μ source M hM N).push Prod.snd).push f=
      (μ.mixture (fun l => N.outcomeLaw (source l))).push f := by
  rw [certain_history_continuation_return μ source target M hM hp N]

end SixBirdsBH.Instruments
