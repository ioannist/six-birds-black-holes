import SixBirdsBH.Instruments.MatchedRecords
noncomputable section
open scoped Matrix
namespace SixBirdsBH.Instruments
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

theorem matched_recorded_channels (T Z : FinitePOVM I Ω)
    (hT : ∀ t,T.effect t*T.effect t=T.effect t)
    (hZ : ∀ z,Z.effect z*Z.effect z=Z.effect z)
    (hc : ∀ t z,Commute (T.effect t) (Z.effect z)) (ρ : Density I)
    (hp : ∀ t z,t≠z → ((luders T hT).comp (luders Z hZ)).probability (t,z) ρ=0) :
    (luders T hT).recorded.apply ρ=(luders Z hZ).recorded.apply ρ := by
  have hp' (z t : Ω) (hz : z≠t) : ((luders Z hZ).comp (luders T hT)).probability (z,t) ρ=0 := by
    unfold Instrument.probability
    rw [← luders_commuting_branches T Z hT hZ hc t z ρ.matrix]
    exact hp t z (Ne.symm hz)
  have hb (z : Ω) : (luders T hT).branch z ρ.matrix=(luders Z hZ).branch z ρ.matrix := by
    have hz := matched_record_branch T Z hT hZ hc ρ hp z z
    have ht := matched_record_branch Z T hZ hT (fun z t => (hc t z).symm) ρ hp' z z
    simp only [if_pos rfl] at hz ht
    rw [← luders_commuting_branches T Z hT hZ hc z z ρ.matrix] at ht
    exact ht.symm.trans hz
  apply density_ext
  ext ⟨r,i⟩ ⟨s,j⟩
  simp only [Instrument.recorded_entry,hb]
end SixBirdsBH.Instruments
