import SixBirdsBH.Decoding.Language
import SixBirdsBH.Decoding.OneDiarySource

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

/-- The coherent interface retains the full reference/output density. -/
def oneRun (w : List OneGate) (ρ : Density (Qubit × Qubit)) : Density (Qubit × Qubit) :=
  ((oneWordChannel w).withReference Qubit).apply ρ

def oneEncodedBell (w : List OneGate) : Density (Qubit × Qubit) := oneRun w (bellDensity Qubit)

def oneInverseWord (w : List OneGate) : List OneGate := w.reverse.map OneGate.inverse

theorem oneInverseWord_depth (w : List OneGate) : oneDepth (oneInverseWord w)=oneDepth w := by
  simp [oneDepth,oneInverseWord]

theorem oneInverseWord_tCount (w : List OneGate) : oneTCount (oneInverseWord w)=oneTCount w := by
  have hi (g : OneGate) : (g.inverse==.t || g.inverse==.tdg)=(g==.t || g==.tdg) := by
    cases g <;> rfl
  simp only [oneTCount,oneInverseWord,List.countP_map,Function.comp_def,hi,List.countP_reverse]

theorem oneInverseWord_matrix (w : List OneGate) :
    oneWordMatrix (oneInverseWord w)=(oneWordMatrix w)ᴴ := by
  induction w with
  | nil => simp [oneInverseWord,oneWordMatrix]
  | cons g gs ih =>
    simp only [oneInverseWord,List.reverse_cons,List.map_append,List.map_singleton,
      oneWordMatrix_append,oneWordMatrix,Matrix.one_mul,OneGate.inverse_matrix,
      Matrix.conjTranspose_mul]
    rw [show oneWordMatrix (gs.reverse.map OneGate.inverse)=(oneWordMatrix gs)ᴴ from ih]

theorem oneRun_nil (ρ : Density (Qubit × Qubit)) : oneRun [] ρ=ρ := by
  rw [oneRun,oneWordChannel,isometryFamily_reference]
  simpa only [oneWordMatrix,Matrix.one_kronecker_one] using density_encode_identity ρ _

theorem oneRun_append (u v : List OneGate) (ρ : Density (Qubit × Qubit)) :
    oneRun (u++v) ρ=oneRun v (oneRun u ρ) := by
  simp only [oneRun,oneWordChannel,isometryFamily_reference]
  apply density_ext
  simp only [Density.encode,oneWordMatrix_append]
  rw [show (1 : CMatrix Qubit Qubit) ⊗ₖ (oneWordMatrix v*oneWordMatrix u)=
    ((1 : CMatrix Qubit Qubit) ⊗ₖ oneWordMatrix v)*((1 : CMatrix Qubit Qubit) ⊗ₖ oneWordMatrix u) by
      rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem one_inverse_recovery (w : List OneGate) :
    oneRun (oneInverseWord w) (oneEncodedBell w)=bellDensity Qubit := by
  rw [oneEncodedBell,← oneRun_append]
  have hm : oneWordMatrix (w++oneInverseWord w)=1 := by
    rw [oneWordMatrix_append,oneInverseWord_matrix]
    exact oneWordMatrix_isometry w
  rw [oneRun,oneWordChannel,isometryFamily_reference]
  simpa only [hm,Matrix.one_kronecker_one] using density_encode_identity (bellDensity Qubit) _

theorem oneTerminalSource_encoded : oneTerminalSource=oneEncodedBell [.h] := by
  rw [one_terminal_source_return,one_original_state_return]
  simp only [oneEncodedBell,oneRun,oneWordChannel,oneWordMatrix,Matrix.one_mul,OneGate.matrix]

def oneBellFidelity (ρ : Density (Qubit × Qubit)) : ℝ :=
  (Matrix.trace ((bellDensity Qubit).matrix*ρ.matrix)).re

theorem oneEncodedBell_entry (w : List OneGate) (r a s b : Qubit) :
    (oneEncodedBell w).matrix (r,a) (s,b)=
      (1/2 : ℂ)*oneWordMatrix w a r*star (oneWordMatrix w b s) := by
  rw [oneEncodedBell,oneRun,KrausFamily.withReference_entry]
  simp [oneWordChannel,isometryFamily,bell_density_entry,ite_mul,mul_ite]
  fin_cases r <;> fin_cases s <;> norm_num <;> simp <;> ring_nf <;> simp

theorem bell_fidelity_one : oneBellFidelity (bellDensity Qubit)=1 := by
  norm_num [oneBellFidelity,Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,
    Fin.sum_univ_succ,bell_density_entry,Qubit]

theorem one_hadamard_fidelity_zero : oneBellFidelity (oneEncodedBell [.h])=0 := by
  have hc : Matrix.trace ((bellDensity Qubit).matrix*(oneEncodedBell [.h]).matrix)=0 := by
    norm_num [Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
      oneEncodedBell_entry,bell_density_entry,oneWordMatrix,OneGate.matrix,SingleClifford.matrix]
    ring
  exact congrArg Complex.re hc

def OneExactSuccess (ρ : Density (Qubit × Qubit)) (w : List OneGate) : Prop :=
  oneRun w ρ=bellDensity Qubit

def OneSuccessAtDepth (ρ : Density (Qubit × Qubit)) (d : ℕ) : Prop :=
  ∃ w : List OneGate,oneDepth w≤d ∧ OneExactSuccess ρ w

theorem one_hadamard_decoder_success : OneExactSuccess oneTerminalSource [.h] := by
  rw [OneExactSuccess,oneTerminalSource_encoded]
  simpa only [oneInverseWord,List.reverse_cons,List.reverse_nil,List.nil_append,List.map_singleton,
    OneGate.inverse] using one_inverse_recovery [.h]

theorem one_identity_decoder_fails : ¬OneExactSuccess oneTerminalSource [] := by
  intro h
  have he : oneTerminalSource=bellDensity Qubit := by simpa only [OneExactSuccess,oneRun_nil] using h
  have hf := congrArg oneBellFidelity he
  rw [oneTerminalSource_encoded,one_hadamard_fidelity_zero,bell_fidelity_one] at hf
  norm_num at hf

/-- Exact minimum for the declared one-wire language, at every depth bound. -/
theorem one_hadamard_minimum_depth (d : ℕ) : OneSuccessAtDepth oneTerminalSource d ↔ 1≤d := by
  constructor
  · rintro ⟨w,hw,hs⟩
    by_contra hn
    have hz : oneDepth w=0 := by omega
    have he := (one_depth_zero_iff w).mp hz
    exact one_identity_decoder_fails (he ▸ hs)
  · intro h
    exact ⟨[.h],by simpa [oneDepth] using h,one_hadamard_decoder_success⟩

/-- Existence and universal below-budget failure, in the same physical language. -/
theorem first_coherent_over_budget :
    OneExactSuccess oneTerminalSource [.h] ∧
      ∀ w∈oneBoundedCodes 0,¬OneExactSuccess oneTerminalSource w := by
  refine ⟨one_hadamard_decoder_success,?_⟩
  intro w hw
  have hz : oneDepth w=0 := by have := (mem_oneBoundedCodes w 0).mp hw; omega
  exact (one_depth_zero_iff w).mp hz ▸ one_identity_decoder_fails

end SixBirdsBH.Decoding
