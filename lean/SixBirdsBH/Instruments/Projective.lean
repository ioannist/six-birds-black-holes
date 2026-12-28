import SixBirdsBH.Instruments.Composition
import SixBirdsBH.Recovery.ClassicalEncoding

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Instruments
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {I Ω Ψ : Type*} [Fintype I] [DecidableEq I] [Fintype Ω] [DecidableEq Ω]
  [Fintype Ψ] [DecidableEq Ψ]

def luders (M : FinitePOVM I Ω) (h : ∀ ω,M.effect ω*M.effect ω=M.effect ω) :
    Instrument I I Ω Unit where
  op ω _ := M.effect ω
  complete := by simpa only [Fintype.sum_unique] using projective_kraus_complete M h

theorem luders_branch (M : FinitePOVM I Ω) (h : ∀ ω,M.effect ω*M.effect ω=M.effect ω)
    (ω : Ω) (P : CMatrix I I) : (luders M h).branch ω P=M.effect ω*P*M.effect ω := by
  simp [Instrument.branch,krausMap,luders,(M.positive ω).isHermitian.eq]

theorem luders_probability (M : FinitePOVM I Ω) (h : ∀ ω,M.effect ω*M.effect ω=M.effect ω)
    (ω : Ω) (ρ : Density I) : (luders M h).probability ω ρ=outcomeProbability M ω ρ := by
  rw [Instrument.probability,luders_branch,Matrix.trace_mul_cycle,h ω]
  rfl

/-- Certainty for a projective effect implies its actual nondisturbing action.
The proof uses positivity and trace faithfulness, not only the static label. -/
theorem projective_certain_action (M : FinitePOVM I Ω)
    (h : ∀ ω,M.effect ω*M.effect ω=M.effect ω) (ω : Ω) (ρ : Density I)
    (hp : outcomeProbability M ω ρ=1) : M.effect ω*ρ.matrix*M.effect ω=ρ.matrix := by
  let F : CMatrix I I := 1-M.effect ω
  have hF : Fᴴ=F := by simp [F,(M.positive ω).isHermitian.eq]
  have hF2 : F*F=F := by
    dsimp only [F]
    calc
      _=1-M.effect ω-M.effect ω+M.effect ω*M.effect ω := by noncomm_ring
      _=_ := by rw [h ω]; noncomm_ring
  have ht : Matrix.trace (F*ρ.matrix)=0 := by
    simp only [F,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,ρ.trace_one]
    rw [trace_effect_real,hp]
    norm_num
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp ρ.positive
  have ha : Matrix.trace ((F*Bᴴ)*(F*Bᴴ)ᴴ)=0 := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hF]
    calc
      _=Matrix.trace (F*ρ.matrix*F) := by rw [hB]; congr 1; noncomm_ring
      _=0 := by rw [Matrix.trace_mul_cycle,hF2]; exact ht
  have hz : F*Bᴴ=0 := Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp ha
  have hr : F*ρ.matrix=0 := by rw [hB,← Matrix.mul_assoc,hz,Matrix.zero_mul]
  have he : M.effect ω*ρ.matrix=ρ.matrix := by
    change (1-M.effect ω)*ρ.matrix=0 at hr
    rw [Matrix.sub_mul,Matrix.one_mul] at hr
    exact (sub_eq_zero.mp hr).symm
  have hh := congrArg Matrix.conjTranspose he
  simp only [Matrix.conjTranspose_mul,(M.positive ω).isHermitian.eq,ρ.positive.isHermitian.eq] at hh
  rw [he,hh]

theorem luders_certain_recorded (M : FinitePOVM I Ω)
    (h : ∀ ω,M.effect ω*M.effect ω=M.effect ω) (ω : Ω) (ρ : Density I)
    (hp : ∀ r,outcomeProbability M r ρ=if r=ω then 1 else 0) :
    (luders M h).recorded.apply ρ=(basisState ω).tensor ρ := by
  have hb (r : Ω) : (luders M h).branch r ρ.matrix=if r=ω then ρ.matrix else 0 := by
    by_cases hr : r=ω
    · subst r
      rw [if_pos rfl,luders_branch]
      exact projective_certain_action M h ω ρ (by simpa using hp ω)
    · rw [if_neg hr]
      apply Instrument.zero_probability_branch
      rw [luders_probability,hp,if_neg hr]
  apply density_ext
  ext ⟨r,o⟩ ⟨s,p⟩
  rw [Instrument.recorded_entry,hb]
  by_cases hr : r=ω <;> by_cases hs : s=ω <;>
    simp [hr,hs,Density.tensor,basisState,Density.pure,Matrix.vecMulVec,Matrix.kronecker_apply]
  aesop

theorem luders_commuting_branches (M : FinitePOVM I Ω) (N : FinitePOVM I Ψ)
    (hM : ∀ ω,M.effect ω*M.effect ω=M.effect ω)
    (hN : ∀ ψ,N.effect ψ*N.effect ψ=N.effect ψ)
    (hc : ∀ ω ψ,Commute (M.effect ω) (N.effect ψ)) (ω : Ω) (ψ : Ψ) (P : CMatrix I I) :
    ((luders M hM).comp (luders N hN)).branch (ω,ψ) P=
      ((luders N hN).comp (luders M hM)).branch (ψ,ω) P := by
  simp only [Instrument.comp_branch,luders_branch]
  calc
    _=(N.effect ψ*M.effect ω)*P*(M.effect ω*N.effect ψ) := by noncomm_ring
    _=(M.effect ω*N.effect ψ)*P*(N.effect ψ*M.effect ω) := by rw [(hc ω ψ).eq]
    _=_ := by noncomm_ring

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}
open SixBirdsBH.Prediction

/-- One actual recorded instrument, independent of diary and hidden formation,
returns the original classical diary and retains its selected quantum state. -/
theorem classical_recorded_instrument (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (hs : ClassicalDescriptive S c J) :
    ∃ M : Instrument (Basis (Selected (accessSet (order:=order) c J)))
      (Basis (Selected (accessSet (order:=order) c J))) (Option (D → Bool)) Unit,
      ∀ (d : D → Bool) (f : F → Bool),M.recorded.apply (classicalAccessDensity S c J d f)=
        (basisState (some d)).tensor (classicalAccessDensity S c J d f) := by
  obtain ⟨M,hproj,hM⟩ := classical_projective_witness S c J hs
  refine ⟨luders M hproj,?_⟩
  intro d f
  apply luders_certain_recorded
  intro r
  cases r with
  | none => simpa using certain_outcome_none_zero M _ d (hM d f)
  | some r => simpa only [Option.some.injEq,eq_comm] using hM d f r

end SixBirdsBH.Instruments
