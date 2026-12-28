import SixBirdsBH.Closure.Smoothness.PhysicalProcessor

/-! The exchange is used after replacing the selector, on the low
success branch only. The spent failed mode retains its actual label. -/
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator Real
namespace SixBirdsBH.Closure.Smoothness.LaboratoryExchange
open SixBirdsQGGR OccupiedContact PeriodMatchedSelector ControlledWordBounds
  SpectralContact ReadoutReplacements PhysicalProcessor LaboratoryFrame
open SixBirdsBH.Evaporation (Qubit)
set_option synthInstance.maxSize 1400
set_option maxHeartbeats 1300000

def length (χ : ℝ) := π/(2*(χ/2000))
def winding₁ (C : ℕ) : Qubit → ℤ := fun _ => 2 * C
def block (C : ℕ) (χ T : ℝ) := frame (winding₁ C) (signed χ T) *
  SpectralContact.run X 0 (-(χ/2000)*T)

theorem areas {χ : ℝ} (hχ : 0 < χ) :
    signed χ (length χ) = time 1000 ∧ -(χ/2000)*length χ = -π/2 := by
  unfold signed length time
  constructor <;> field_simp
  ring

/-- Spin row 0 is |osc=1,q=0⟩ and row 1 is |osc=0,q=1⟩. The
zero-excitation row has generator zero and phase one. -/
theorem transfer_one (C : ℕ) {χ : ℝ} (hχ : 0 < χ) :
    (S * block C χ (length χ)) *ᵥ ket 0 = ket 1 := by
  have hc : frame (winding₁ C) (time 1000) = 1 := by
    exact_mod_cast frame_closed (winding₁ C) (q:=1000) (by decide)
  rw [block,(areas hχ).1,(areas hχ).2,hc,one_mul,PhysicalProcessor.nominal,
    ← Matrix.mulVec_mulVec]
  have he : fire X *ᵥ ket 0 = -Complex.I • ket 1 := by
    apply transfer <;> funext i <;> fin_cases i <;> simp [X,ket]
  rw [he,Matrix.mulVec_smul]
  funext i
  fin_cases i <;> simp [S,ket,Complex.I_mul_I]

theorem exchange (C : ℕ) {χ b L : ℝ} (hχ : 0 < χ) (hb : 0 < b) (hu : b ≤ 1) (hL : 0 < L) :
    ∃ η : ℝ, 0 < η ∧ η < length χ ∧ L*η ≤ b ∧
      ∀ T : ℝ, |T-length χ| ≤ η → Close (block C χ T) (block C χ (length χ)) (2*b) := by
  obtain ⟨δ,hδ,hh⟩ := isolated hermitians.2.1 (-π/2) hb hu
  let w := winding₁ C
  have hsp : 0 ≤ spin w := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let η := min (min (length χ/2) (b/L)) (min (tolerance b (spin w)/(χ/2)) (δ/(χ/2000)))
  have ht : 0 < length χ := by unfold length; positivity
  have hη : 0 < η := by unfold η tolerance; simp only [lt_min_iff]; exact
    ⟨⟨by positivity,by positivity⟩,by positivity,by positivity⟩
  have h1 := le_min_iff.mp (le_of_eq (rfl : η = _))
  have h2 := le_min_iff.mp h1.1
  refine ⟨η,hη,h2.1.trans_lt (by linarith),
    (mul_comm L η).le.trans ((le_div_iff₀ hL).mp h2.2),?_⟩
  intro T hT
  have hf : |signed χ T-time 1000| ≤ tolerance b (spin w) := by
    rw [← (areas hχ).1,signed,signed,← mul_sub,abs_mul,abs_neg,
        abs_of_pos (by positivity : 0 < χ/2),mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < χ/2)).mp (hT.trans (le_min_iff.mp h1.2).1)
  have he : |-(χ/2000)*T - -π/2| ≤ δ := by
    rw [← (areas hχ).2,← mul_sub,abs_mul,abs_neg,
        abs_of_pos (by positivity : 0 < χ/2000),mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < χ/2000)).mp (hT.trans (le_min_iff.mp h1.2).2)
  have hq : 4 ∣ (1000:ℕ) := by decide
  have hf' : Close (frame w (signed χ T)) 1 b := frame_timing w hq hb hu (by simpa using hf)
  have hc : frame w (time 1000) = 1 := by simpa using frame_closed w hq
  unfold block
  rw [(areas hχ).1,(areas hχ).2,hc,two_mul]
  exact hf'.mul (hh _ he)

#print axioms areas
#print axioms transfer_one
#print axioms exchange
