import SixBirdsBH.Access.JointXXXReadout
import SixBirdsBH.Examples.MarkovControls

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.Information

def jointXRecordLaw (d : Bool) : FiniteLaw ThreeQubits :=
  ((multiProgram jointXXXProgram).outcomeLaw (jointRawInput d)).push jointXXXChart

theorem joint_x_record_mass (d : Bool) (p : ThreeQubits) :
    (jointXRecordLaw d).mass p=if tripleParity p=d then 1/4 else 0 := by
  change (∑ h : MultiHistory jointXXXProgram,if jointXXXChart h=p then
    (multiProgram jointXXXProgram).probability h (jointRawInput d) else 0)=_
  simp_rw [joint_xxx_program_probability]
  change (∑ h : MultiHistory jointXXXProgram,if jointXXXChart h=p then
    (if tripleParity (jointXXXChart h)=d then (1/4 : ℝ) else 0) else 0)=_
  rw [jointXXXChart.sum_comp (fun q : ThreeQubits => if q=p then
    (if tripleParity q=d then (1/4 : ℝ) else 0) else 0)]
  simp

theorem joint_x_exterior_record_mass (d : Bool) (p : Qubit × Qubit) :
    ((jointXRecordLaw d).push Prod.snd).mass p=1/4 := by
  rcases p with ⟨b,c⟩
  cases d <;> fin_cases b <;> fin_cases c <;>
    norm_num [FiniteLaw.push,joint_x_record_mass,tripleParity,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Qubit]

theorem joint_x_infall_record_mass (d : Bool) (a : Qubit) :
    ((jointXRecordLaw d).push Prod.fst).mass a=1/2 := by
  cases d <;> fin_cases a <;>
    norm_num [FiniteLaw.push,joint_x_record_mass,tripleParity,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Qubit]

/-- Actual uniform diary prior and the conditional quantum record law. -/
def jointDiaryRecordLaw : FiniteLaw (Bool × ThreeQubits) where
  mass h := (1/2)*(jointXRecordLaw h.1).mass h.2
  nonneg h := mul_nonneg (by norm_num) ((jointXRecordLaw h.1).nonneg h.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,(jointXRecordLaw _).total,mul_one]
    norm_num

def jointExteriorRecord (h : Bool × ThreeQubits) := h.2.2
def jointFullRecord (h : Bool × ThreeQubits) := h.2
def jointDiaryTarget (h : Bool × ThreeQubits) := h.1

theorem joint_exterior_diary_row (p : Qubit × Qubit) :
    jointDiaryRecordLaw.conditional jointExteriorRecord
      (fun h => FiniteLaw.point (jointDiaryTarget h)) p=SixBirdsBH.Examples.fairBit := by
  apply FiniteLaw.ext
  intro d
  rcases p with ⟨b,c⟩
  cases d <;> fin_cases b <;> fin_cases c <;>
    norm_num [FiniteLaw.conditional,FiniteLaw.posterior,FiniteLaw.mixture,FiniteLaw.push,FiniteLaw.point,
      jointDiaryRecordLaw,joint_x_record_mass,jointExteriorRecord,jointDiaryTarget,tripleParity,
      SixBirdsBH.Examples.fairBit,Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,Qubit]

theorem joint_full_diary_row (p : ThreeQubits) :
    jointDiaryRecordLaw.conditional jointFullRecord
      (fun h => FiniteLaw.point (jointDiaryTarget h)) p=FiniteLaw.point (tripleParity p) := by
  apply FiniteLaw.ext
  intro d
  rcases p with ⟨a,b,c⟩
  cases d <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [FiniteLaw.conditional,FiniteLaw.posterior,FiniteLaw.mixture,FiniteLaw.push,FiniteLaw.point,
      jointDiaryRecordLaw,joint_x_record_mass,jointFullRecord,jointDiaryTarget,tripleParity,
      Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,Qubit]

theorem joint_exterior_conditional_entropy :
    conditionalEntropy jointDiaryRecordLaw jointExteriorRecord
      (fun h => FiniteLaw.point (jointDiaryTarget h))=Real.log 2 := by
  unfold conditionalEntropy
  simp_rw [joint_exterior_diary_row,SixBirdsBH.Examples.fair_entropy]
  rw [← Finset.sum_mul,(jointDiaryRecordLaw.push jointExteriorRecord).total,one_mul]

theorem joint_full_conditional_entropy :
    conditionalEntropy jointDiaryRecordLaw jointFullRecord
      (fun h => FiniteLaw.point (jointDiaryTarget h))=0 := by
  simp [conditionalEntropy,joint_full_diary_row]

/-- One bit of conditional leakage, as the entropy drop after adding the
actual infalling X record. This does not identify that record with C.5's Bell test. -/
theorem joint_conditional_leakage_one_bit :
    (conditionalEntropy jointDiaryRecordLaw jointExteriorRecord
      (fun h => FiniteLaw.point (jointDiaryTarget h))-
    conditionalEntropy jointDiaryRecordLaw jointFullRecord
      (fun h => FiniteLaw.point (jointDiaryTarget h)))/Real.log 2=1 := by
  rw [joint_exterior_conditional_entropy,joint_full_conditional_entropy,sub_zero]
  exact div_self (ne_of_gt (Real.log_pos (by norm_num)))

end SixBirdsBH.Access
