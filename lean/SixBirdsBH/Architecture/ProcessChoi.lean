import SixBirdsBH.Architecture.ProcessLaws
import SixBirdsBH.Recovery.FormationEncoding

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {R O : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype O] [DecidableEq O]

theorem encoded_response_single (ρ : Density (R × O)) (r s : R) :
    encodedOperator ρ (Matrix.single r s (1 : ℂ))=
      (Fintype.card R : ℂ) • referenceBlock ρ r s := by
  simp [encodedOperator,Matrix.single_apply,ite_and,eq_comm]

/-- Full complex input response determines every actual Choi block, with the
original normalization. This does not identify an environment dilation. -/
theorem encoded_response_injective : Function.Injective
    (fun ρ : Density (R × O) => encodedOperator ρ) := by
  intro ρ σ he
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  have hh := congrArg (fun M : CMatrix O O => M a b) (congrFun he (Matrix.single r s (1 : ℂ)))
  simp only [encoded_response_single,Matrix.smul_apply,smul_eq_mul,referenceBlock] at hh
  have hn : (Fintype.card R : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_left_cancel₀ hn hh

variable {D A K L H : Type*} [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype K] [Fintype L]

def channelChoi (M : KrausFamily (Basis D) (Basis A) K) : Density (Basis D × Basis A) :=
  (M.withReference (Basis D)).apply (bellDensity (Basis D))

theorem channel_choi_response (M : KrausFamily (Basis D) (Basis A) K) (P : CMatrix (Basis D) _) :
    encodedOperator (channelChoi M) P=krausMap M.op P := by
  unfold channelChoi
  rw [← M.encodedOperator_apply,encodedOperator_bell]

theorem channel_response_iff_choi (M : KrausFamily (Basis D) (Basis A) K)
    (N : KrausFamily (Basis D) (Basis A) L) :
    (∀ P : CMatrix (Basis D) _,krausMap M.op P=krausMap N.op P) ↔ channelChoi M=channelChoi N := by
  constructor
  · intro he
    apply encoded_response_injective
    funext P
    change encodedOperator (channelChoi M) P=encodedOperator (channelChoi N) P
    rw [channel_choi_response,channel_choi_response,he]
  · intro he P
    rw [← channel_choi_response M,← channel_choi_response N,he]

/-- Actual preparation/output experiment laws identify the original channel's
Choi state without granting the experimenter any Ref measurement. -/
theorem process_laws_iff_choi (cap : ℕ) (M : KrausFamily (Basis D) (Basis A) K)
    (N : KrausFamily (Basis D) (Basis A) L) :
    ProcessLawEq cap M N ↔ channelChoi M=channelChoi N := by
  rw [process_laws_iff_channel,channel_response_iff_choi]

theorem process_retains_arbitrary_input (cap : ℕ) (M : KrausFamily (Basis D) (Basis A) K)
    (N : KrausFamily (Basis D) (Basis A) L) (he : ProcessLawEq cap M N)
    (ρ : Density (Basis D)) : M.apply ρ=N.apply ρ := by
  apply density_ext
  exact (process_laws_iff_channel cap M N).mp he ρ.matrix

theorem process_preserves_coherent_recovery (cap : ℕ) (M : KrausFamily (Basis D) (Basis A) K)
    (N : KrausFamily (Basis D) (Basis A) L) (he : ProcessLawEq cap M N) :
    CoherentRecovery (channelChoi M) ↔ CoherentRecovery (channelChoi N) := by
  rw [(process_laws_iff_choi cap M N).mp he]

def processSetoid (cap : ℕ) (source : H → KrausFamily (Basis D) (Basis A) K) : Setoid H where
  r h j := ProcessLawEq cap (source h) (source j)
  iseqv := by
    constructor
    · intro h axes b c; rfl
    · intro h j he axes b c; exact (he axes b c).symm
    · intro h j k he hf axes b c; exact (he axes b c).trans (hf axes b c)

def processQuotientEquiv (cap : ℕ) (source : H → KrausFamily (Basis D) (Basis A) K) :
    Quotient (processSetoid cap source) ≃ Set.range (fun h => channelChoi (source h)) where
  toFun := Quotient.lift (fun h => ⟨channelChoi (source h),Set.mem_range_self h⟩)
    (fun _ _ he => Subtype.ext ((process_laws_iff_choi cap _ _).mp he))
  invFun y := Quotient.mk _ (Classical.choose y.property)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ h =>
      apply Quotient.sound
      exact (process_laws_iff_choi cap _ _).mpr
        (Classical.choose_spec (Set.mem_range_self (f:=fun j => channelChoi (source j)) h))
  right_inv y := Subtype.ext (Classical.choose_spec y.property)

variable {F Z : Type*} [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

/-- Return to the actual original uniform-hidden-formation source; neither its
formation label nor the original reference is an experiment input. -/
theorem original_channel_choi_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    channelChoi (accessEncodingChannel S c J)=referenceAccess (coherentScheduleState S c J) :=
  accessEncodingChannel_choi S c J

theorem original_process_laws_iff_source (cap : ℕ) (S T : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z)) :
    ProcessLawEq cap (accessEncodingChannel S c J) (accessEncodingChannel T c J) ↔
      referenceAccess (coherentScheduleState S c J)=referenceAccess (coherentScheduleState T c J) := by
  rw [process_laws_iff_choi,original_channel_choi_return,original_channel_choi_return]

end SixBirdsBH.Architecture
