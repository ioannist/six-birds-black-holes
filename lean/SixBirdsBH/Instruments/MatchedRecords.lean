import SixBirdsBH.Instruments.Parallel

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Instruments
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

/-- Zero positive sandwich annihilates the source, without conditioning. -/
theorem positive_sandwich_zero (P A : CMatrix I I) (hP : P.PosSemidef)
    (hz : A*P*Aᴴ=0) : A*P=0 := by
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hP
  have ht : Matrix.trace ((A*Bᴴ)*(A*Bᴴ)ᴴ)=0 := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
    calc
      _=Matrix.trace (A*P*Aᴴ) := by rw [hB]; congr 1; noncomm_ring
      _=0 := by rw [hz]; simp
  have hab : A*Bᴴ=0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp ht
  rw [hB,← Matrix.mul_assoc,hab,Matrix.zero_mul]

/-- Perfect matching of commuting projective laws earns full source action. -/
theorem matched_record_left (T Z : FinitePOVM I Ω)
    (hT : ∀ t,T.effect t*T.effect t=T.effect t)
    (hZ : ∀ z,Z.effect z*Z.effect z=Z.effect z)
    (hc : ∀ t z,Commute (T.effect t) (Z.effect z)) (ρ : Density I)
    (hp : ∀ t z,t≠z → ((luders T hT).comp (luders Z hZ)).probability (t,z) ρ=0)
    (t z : Ω) : T.effect t*(Z.effect z*ρ.matrix)=
      if t=z then Z.effect z*ρ.matrix else 0 := by
  have hoff (u : Ω) (hu : u≠z) : T.effect u*(Z.effect z*ρ.matrix)=0 := by
    have hz := Instrument.zero_probability_branch ((luders T hT).comp (luders Z hZ)) (u,z) ρ (hp u z hu)
    rw [Instrument.comp_branch,luders_branch,luders_branch] at hz
    have ha : (Z.effect z*T.effect u)*ρ.matrix*(Z.effect z*T.effect u)ᴴ=0 := by
      rw [Matrix.conjTranspose_mul,(T.positive u).isHermitian.eq,(Z.positive z).isHermitian.eq]
      convert hz using 1 <;> noncomm_ring
    have hh := positive_sandwich_zero ρ.matrix (Z.effect z*T.effect u) ρ.positive ha
    rw [← (hc u z).eq,Matrix.mul_assoc] at hh
    exact hh
  by_cases he : t=z
  · subst t
    rw [if_pos rfl]
    have hs : (∑ u,T.effect u)*(Z.effect z*ρ.matrix)=Z.effect z*ρ.matrix := by rw [T.complete,Matrix.one_mul]
    rw [Matrix.sum_mul] at hs
    have hsum : (∑ u,T.effect u*(Z.effect z*ρ.matrix))=T.effect z*(Z.effect z*ρ.matrix) := by
      apply Finset.sum_eq_single z
      · intro u _ hu
        exact hoff u hu
      · simp
    rwa [hsum] at hs
  · rw [if_neg he]
    exact hoff t he

theorem matched_record_branch (T Z : FinitePOVM I Ω)
    (hT : ∀ t,T.effect t*T.effect t=T.effect t)
    (hZ : ∀ z,Z.effect z*Z.effect z=Z.effect z)
    (hc : ∀ t z,Commute (T.effect t) (Z.effect z)) (ρ : Density I)
    (hp : ∀ t z,t≠z → ((luders T hT).comp (luders Z hZ)).probability (t,z) ρ=0)
    (t z : Ω) : ((luders T hT).comp (luders Z hZ)).branch (t,z) ρ.matrix=
      if t=z then (luders Z hZ).branch z ρ.matrix else 0 := by
  rw [luders_commuting_branches T Z hT hZ hc,Instrument.comp_branch,luders_branch,luders_branch]
  have he := matched_record_left T Z hT hZ hc ρ hp t z
  by_cases ht : t=z
  · subst t
    simp only [ite_true] at he ⊢
    have hr : ρ.matrix*Z.effect z*T.effect z=ρ.matrix*Z.effect z := by
      have hh := congrArg Matrix.conjTranspose he
      simpa only [Matrix.conjTranspose_mul,(T.positive z).isHermitian.eq,
        (Z.positive z).isHermitian.eq,ρ.positive.isHermitian.eq,Matrix.mul_assoc] using hh
    calc
      _=(T.effect z*(Z.effect z*ρ.matrix))*Z.effect z*T.effect z := by noncomm_ring
      _=(Z.effect z*ρ.matrix)*Z.effect z*T.effect z := by rw [he]
      _=_ := by simpa only [Matrix.mul_assoc] using congrArg (fun P => Z.effect z*P) hr
  · simp only [if_neg ht] at he ⊢
    calc
      _=(T.effect t*(Z.effect z*ρ.matrix))*Z.effect z*T.effect t := by noncomm_ring
      _=0 := by rw [he,Matrix.zero_mul,Matrix.zero_mul]

end SixBirdsBH.Instruments
