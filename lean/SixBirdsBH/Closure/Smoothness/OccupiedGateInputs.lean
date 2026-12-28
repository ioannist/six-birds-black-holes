import SixBirdsBH.Closure.Smoothness.JointWordErrors

/-! Identify the actual independent occupied target, the two-body
density contact for internal CX, and the carrier half rotations.
In particular the density contact is not the overlap used on wires. -/
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator Real Kronecker
namespace SixBirdsBH.Closure.Smoothness.OccupiedGateInputs
open SixBirdsQGGR SixBirdsBH.Evaporation PhysicalProcessor PeriodMatchedSelector
  AcousticControls CalibratedPulses CompleteSuffix OccupiedContact
set_option synthInstance.maxSize 1400
set_option maxHeartbeats 1500000

variable {J : Type} [Fintype J]

/-- δ is fixed before contact and the entire current input precedes
the independent flavor in this chart. -/
theorem faithful_bit (ρ : Density J) (δ : ℝ) :
    ρ.matrix ⊗ₖ thermalBit δ =
      mix δ (ρ.tensor (basisState (0:Qubit))) (ρ.tensor (basisState (1:Qubit))) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [thermalBit,mix,Density.tensor,Matrix.kroneckerMap_apply,
      basisState,Density.pure,Matrix.vecMulVec] <;> ring

def CZ : CMatrix (Qubit × Qubit) (Qubit × Qubit) := 1 - (2:ℂ) • (P ⊗ₖ P)

theorem CZ_entry (a b c d : Qubit) :
    CZ (a,b) (c,d) = if (a,b)=(c,d) then (if a=1 ∧ b=1 then -1 else 1) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [CZ,P,Matrix.one_apply]

theorem central : fire ((2:ℂ) • (P ⊗ₖ P)) = CZ := by
  have hh : CZ * CZ = 1 := by
    ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,Fin.sum_univ_two,CZ_entry]
  simpa only [CZ,sub_sub_cancel] using involutive hh

/-- ζ is the old product z_i² z_j². The central contact is normalized
by ζ⁻¹, the nominal action area by πζ. -/
theorem normalized {ζ : ℝ} (h : 0 < ζ) :
    SpectralContact.run ((ζ:ℂ)⁻¹ • (P ⊗ₖ P)) 0 (-π*ζ) = CZ := by
  rw [← central,SpectralContact.run,fire]
  congr 1
  simp only [Complex.ofReal_zero,zero_smul,zero_add,smul_smul]
  congr 1
  have hn : (ζ:ℂ) ≠ 0 := by exact_mod_cast h.ne'
  unfold rate
  push_cast
  field_simp

theorem carrier (t : ℝ) : SpectralContact.run X 0 (-t) = NormedSpace.exp (t • x) := by
  rw [SpectralContact.run]
  congr 1
  ext i j
  simp [x,Complex.real_smul]
  ring

theorem normalize_area {a : ℝ} (ha : 0 < a) (t : ℝ) : t/a*a = t :=
  div_mul_cancel₀ _ ha.ne'

#print axioms faithful_bit
#print axioms CZ_entry
#print axioms central
#print axioms normalized
#print axioms carrier
#print axioms normalize_area
