import SixBirdsBH.Instruments.PositiveFixed

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Instruments
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {I Ω : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]

/-- Joint probability of a commuting positive single-Kraus target and a
projective record, expressed through the squared target effect. -/
theorem positive_projective_joint_probability (T : Instrument I I Ω Unit)
    (hT : ∀ t,(T.op t ()).PosSemidef) (Z : FinitePOVM I Ω)
    (hZ : ∀ z,Z.effect z*Z.effect z=Z.effect z)
    (hc : ∀ t z,Commute (T.op t ()) (Z.effect z)) (ρ : Density I) (t z : Ω) :
    (T.comp (luders Z hZ)).probability (t,z) ρ=
      (Matrix.trace ((Z.effect z*(T.op t ()*T.op t ()))*ρ.matrix)).re := by
  unfold Instrument.probability
  rw [Instrument.comp_branch,luders_branch]
  simp only [Instrument.branch,krausMap,Fintype.sum_unique,(hT t).isHermitian.eq]
  apply congrArg Complex.re
  rw [Matrix.trace_mul_cycle,hZ]
  calc
    _=Matrix.trace ((Z.effect z*T.op t ()*ρ.matrix)*T.op t ()) := by
      congr 1
      simp only [Matrix.mul_assoc]
    _=Matrix.trace (T.op t ()*(Z.effect z*T.op t ()*ρ.matrix)) := Matrix.trace_mul_comm _ _
    _=_ := by
      congr 1
      simp only [← Matrix.mul_assoc]
      rw [(hc t z).eq]

/-- Positive single-Kraus target operators need not be projectors. -/
theorem positive_matched_left (T : Instrument I I Ω Unit)
    (hT : ∀ t,(T.op t ()).PosSemidef) (Z : FinitePOVM I Ω)
    (hZ : ∀ z,Z.effect z*Z.effect z=Z.effect z)
    (hc : ∀ t z,Commute (T.op t ()) (Z.effect z)) (ρ : Density I)
    (hp : ∀ t z,t≠z → (T.comp (luders Z hZ)).probability (t,z) ρ=0)
    (t z : Ω) : T.op t ()*(Z.effect z*ρ.matrix)=if t=z then Z.effect z*ρ.matrix else 0 := by
  have hoff (u : Ω) (hu : u≠z) : T.op u ()*(Z.effect z*ρ.matrix)=0 := by
    have hz := Instrument.zero_probability_branch (T.comp (luders Z hZ)) (u,z) ρ (hp u z hu)
    rw [Instrument.comp_branch,luders_branch] at hz
    simp only [Instrument.branch,krausMap,Fintype.sum_unique] at hz
    have ha : (Z.effect z*T.op u ())*ρ.matrix*(Z.effect z*T.op u ())ᴴ=0 := by
      rw [Matrix.conjTranspose_mul,(Z.positive z).isHermitian.eq]
      convert hz using 1 <;> noncomm_ring
    have he := positive_sandwich_zero ρ.matrix (Z.effect z*T.op u ()) ρ.positive ha
    rw [← (hc u z).eq,Matrix.mul_assoc] at he
    exact he
  by_cases he : t=z
  · subst t
    rw [if_pos rfl]
    apply positive_square_fixed _ _ (hT z)
    have hsum : ∑ u,T.op u ()*T.op u ()=1 := by
      have h := T.complete
      simpa only [Fintype.sum_unique,(hT _).isHermitian.eq] using h
    have hs : (∑ u,T.op u ()*T.op u ())*(Z.effect z*ρ.matrix)=Z.effect z*ρ.matrix := by rw [hsum,Matrix.one_mul]
    rw [Matrix.sum_mul] at hs
    have hone : (∑ u,(T.op u ()*T.op u ())*(Z.effect z*ρ.matrix))=
        (T.op z ()*T.op z ())*(Z.effect z*ρ.matrix) := by
      apply Finset.sum_eq_single z
      · intro u _ hu
        rw [Matrix.mul_assoc,hoff u hu,Matrix.mul_zero]
      · simp
    rwa [hone] at hs
  · rw [if_neg he]
    exact hoff t he

/-- The actual target Kraus operator agrees with the cheap projector on the
full original density, including complement correlations. -/
theorem positive_matched_action (T : Instrument I I Ω Unit)
    (hT : ∀ t,(T.op t ()).PosSemidef) (Z : FinitePOVM I Ω)
    (hZ : ∀ z,Z.effect z*Z.effect z=Z.effect z)
    (hc : ∀ t z,Commute (T.op t ()) (Z.effect z)) (ρ : Density I)
    (hp : ∀ t z,t≠z → (T.comp (luders Z hZ)).probability (t,z) ρ=0) (t : Ω) :
    T.op t ()*ρ.matrix=Z.effect t*ρ.matrix := by
  calc
    _=T.op t ()*((∑ z,Z.effect z)*ρ.matrix) := by rw [Z.complete,Matrix.one_mul]
    _=∑ z,T.op t ()*(Z.effect z*ρ.matrix) := by rw [Matrix.sum_mul,Matrix.mul_sum]
    _=_ := by simp_rw [positive_matched_left T hT Z hZ hc ρ hp]; simp

theorem positive_matched_recorded (T : Instrument I I Ω Unit)
    (hT : ∀ t,(T.op t ()).PosSemidef) (Z : FinitePOVM I Ω)
    (hZ : ∀ z,Z.effect z*Z.effect z=Z.effect z)
    (hc : ∀ t z,Commute (T.op t ()) (Z.effect z)) (ρ : Density I)
    (hp : ∀ t z,t≠z → (T.comp (luders Z hZ)).probability (t,z) ρ=0) :
    T.recorded.apply ρ=(luders Z hZ).recorded.apply ρ := by
  have hb (t : Ω) : T.branch t ρ.matrix=(luders Z hZ).branch t ρ.matrix := by
    have he := positive_matched_action T hT Z hZ hc ρ hp t
    have hr := congrArg Matrix.conjTranspose he
    simp only [Matrix.conjTranspose_mul,(hT t).isHermitian.eq,(Z.positive t).isHermitian.eq,
      ρ.positive.isHermitian.eq] at hr
    simp only [Instrument.branch,krausMap,Fintype.sum_unique,luders_branch,luders]
    rw [he]
    calc
      _=Z.effect t*(ρ.matrix*(T.op t ())ᴴ) := by rw [Matrix.mul_assoc]
      _=Z.effect t*(ρ.matrix*Z.effect t) := by rw [(hT t).isHermitian.eq,hr]
      _=_ := by rw [(Z.positive t).isHermitian.eq,Matrix.mul_assoc]
  apply density_ext
  ext ⟨r,i⟩ ⟨s,j⟩
  simp only [Instrument.recorded_entry,hb]

end SixBirdsBH.Instruments
