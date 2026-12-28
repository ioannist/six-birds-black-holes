import SixBirdsBH.Evaporation.ScheduleCompiler
import SixBirdsBH.Evaporation.ScheduleTerminal

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E]
namespace LegalSchedule
variable {order : P ≃ Fin n}

/-- Actual later primitives, retaining their original chronological steps.
The word freezes beyond terminal emission, just like `compiled`. -/
def remaining (S : LegalSchedule order) (start : ℕ) : ℕ → List (CliffordGate P)
  | 0 => []
  | r+1 => if h : start+r<n then S.remaining start r ++ S.compiledStep ⟨start+r,h⟩
    else S.remaining start r

theorem compiled_append_remaining (S : LegalSchedule order) (t r : ℕ) :
    S.compiled (t+r)=S.compiled t ++ S.remaining t r := by
  induction r with
  | zero => simp [remaining]
  | succ r ih =>
    change (if h : t+r<n then S.compiled (t+r) ++ S.compiledStep ⟨t+r,h⟩ else S.compiled (t+r))=
      S.compiled t ++ (if h : t+r<n then S.remaining t r ++ S.compiledStep ⟨t+r,h⟩ else S.remaining t r)
    by_cases h : t+r<n
    · simp only [dif_pos h,if_pos h,ih,List.append_assoc]
    · simp only [dif_neg h,if_neg h,ih]

theorem remaining_matrix_mul (S : LegalSchedule order) (t r : ℕ) :
    cliffordCircuitMatrix (S.remaining t r)*S.cumulative t=S.cumulative (t+r) := by
  rw [← S.compiled_matrix (t+r),compiled_append_remaining,cliffordCircuit_append,S.compiled_matrix]

theorem remaining_matrix (S : LegalSchedule order) (t r : ℕ) :
    cliffordCircuitMatrix (S.remaining t r)=S.cumulative (t+r)*(S.cumulative t)ᴴ := by
  have hu : S.cumulative t*(S.cumulative t)ᴴ=1 := mul_eq_one_comm.mp (S.cumulative_isClifford t).1
  calc
    _=cliffordCircuitMatrix (S.remaining t r)*(S.cumulative t*(S.cumulative t)ᴴ) := by rw [hu,Matrix.mul_one]
    _=(cliffordCircuitMatrix (S.remaining t r)*S.cumulative t)*(S.cumulative t)ᴴ := (Matrix.mul_assoc _ _ _).symm
    _=_ := by rw [remaining_matrix_mul]

theorem remaining_gate_step (S : LegalSchedule order) (t r : ℕ) (g : CliffordGate P)
    (hg : g∈S.remaining t r) :
    ∃ s : Fin n,t≤s.val ∧ s.val<t+r ∧ g∈S.compiledStep s := by
  induction r with
  | zero => simp [remaining] at hg
  | succ r ih =>
    simp only [remaining] at hg
    split_ifs at hg with h
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨s,hs,hsr,hg⟩ := ih hg
        exact ⟨s,hs,by omega,hg⟩
      · exact ⟨⟨t+r,h⟩,by dsimp only; omega,by dsimp only; omega,hg⟩
    · obtain ⟨s,hs,hsr,hg⟩ := ih hg
      exact ⟨s,hs,by omega,hg⟩

theorem remaining_gate_legal (S : LegalSchedule order) (t r : ℕ) (g : CliffordGate P)
    (hg : g∈S.remaining t r) : ∀ p∈g.support,t≤(order p).val := by
  obtain ⟨s,ht,_,hg⟩ := S.remaining_gate_step t r g hg
  intro p hp
  exact ht.trans (S.compiledStep_legal s g hg p hp)

/-- Full original joint-state return, including correlated inaccessible E.
No product, purity, or classical-catalog assumption is made. -/
theorem state_remaining (S : LegalSchedule order) (ρ : Density (Basis P × Basis E)) (t r : ℕ) :
    S.state ρ (t+r)=(S.state ρ t).encode
      (cliffordCircuitMatrix (S.remaining t r) ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))
      (local_product_isometry _ 1 (cliffordCircuit_isClifford _).1 (by simp [IsEncoding])) := by
  have hm : (cliffordCircuitMatrix (S.remaining t r) ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))*
      (S.cumulative t ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))=S.cumulative (t+r) ⊗ₖ (1 : CMatrix (Basis E) (Basis E)) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,S.remaining_matrix_mul]
  apply density_ext
  change (S.cumulative (t+r) ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))*ρ.matrix*
    (S.cumulative (t+r) ⊗ₖ (1 : CMatrix (Basis E) (Basis E)))ᴴ=_
  rw [← hm]
  simp only [state,Density.encode,Matrix.conjTranspose_mul,Matrix.mul_assoc]

end LegalSchedule
end SixBirdsBH.Evaporation
