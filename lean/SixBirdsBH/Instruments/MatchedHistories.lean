import SixBirdsBH.Instruments.MatchedRecords

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Instruments
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {I O Ω Ψ K : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype Ω] [DecidableEq Ω] [Fintype Ψ] [DecidableEq Ψ] [Fintype K]

theorem matched_history_probability (T Z : FinitePOVM I Ω)
    (hT : ∀ t,T.effect t*T.effect t=T.effect t)
    (hZ : ∀ z,Z.effect z*Z.effect z=Z.effect z)
    (hc : ∀ t z,Commute (T.effect t) (Z.effect z)) (ρ : Density I)
    (hp : ∀ t z,t≠z → ((luders T hT).comp (luders Z hZ)).probability (t,z) ρ=0)
    (N : Instrument I O Ψ K) (t z : Ω) (ψ : Ψ) :
    (((luders T hT).comp (luders Z hZ)).comp N).probability ((t,z),ψ) ρ=
      if t=z then ((luders Z hZ).comp N).probability (z,ψ) ρ else 0 := by
  unfold Instrument.probability
  rw [Instrument.comp_branch,matched_record_branch T Z hT hZ hc ρ hp]
  by_cases he : t=z
  · simp [he,Instrument.comp_branch]
  · simp [he,Instrument.comp_branch,Instrument.branch,krausMap]

/-- Forgetting the target measurement returns the entire original cheap-record
and continuation law, not only their two separate marginals. -/
theorem matched_history_forget_target (T Z : FinitePOVM I Ω)
    (hT : ∀ t,T.effect t*T.effect t=T.effect t)
    (hZ : ∀ z,Z.effect z*Z.effect z=Z.effect z)
    (hc : ∀ t z,Commute (T.effect t) (Z.effect z)) (ρ : Density I)
    (hp : ∀ t z,t≠z → ((luders T hT).comp (luders Z hZ)).probability (t,z) ρ=0)
    (N : Instrument I O Ψ K) :
    ((((luders T hT).comp (luders Z hZ)).comp N).outcomeLaw ρ).push
        (fun h => (h.1.2,h.2))=((luders Z hZ).comp N).outcomeLaw ρ := by
  apply FiniteLaw.ext
  rintro ⟨z,ψ⟩
  change (∑ h : (Ω × Ω) × Ψ,if (h.1.2,h.2)=(z,ψ) then
    (((luders T hT).comp (luders Z hZ)).comp N).probability h ρ else 0)=_
  simp only [Fintype.sum_prod_type]
  simp_rw [matched_history_probability T Z hT hZ hc ρ hp N]
  simp [Prod.mk.injEq,ite_and,Instrument.outcomeLaw]

/-- On the supported actual history the cheap outcome determines the target.
No unmeasured source index is installed in the record. -/
theorem matched_history_factor (T Z : FinitePOVM I Ω)
    (hT : ∀ t,T.effect t*T.effect t=T.effect t)
    (hZ : ∀ z,Z.effect z*Z.effect z=Z.effect z)
    (hc : ∀ t z,Commute (T.effect t) (Z.effect z)) (ρ : Density I)
    (hp : ∀ t z,t≠z → ((luders T hT).comp (luders Z hZ)).probability (t,z) ρ=0)
    (N : Instrument I O Ψ K) (h : (Ω × Ω) × Ψ)
    (hh : 0<(((luders T hT).comp (luders Z hZ)).comp N).probability h ρ) : h.1.1=h.1.2 := by
  rcases h with ⟨⟨t,z⟩,ψ⟩
  by_contra he
  rw [matched_history_probability T Z hT hZ hc ρ hp N,if_neg he] at hh
  exact (lt_irrefl 0) hh

end SixBirdsBH.Instruments
