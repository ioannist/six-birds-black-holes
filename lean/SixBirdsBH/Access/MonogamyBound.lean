import SixBirdsBH.Access.MonogamyMatrix
import SixBirdsBH.Instruments.Projective

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments

/-- Positive trace pairing applies to arbitrary mixed states, without a
commutation hypothesis between the two positive matrices. -/
theorem positive_trace_pairing {I : Type*} [Fintype I] [DecidableEq I]
    (A B : CMatrix I I) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (Matrix.trace (A*B)).re := by
  obtain ⟨L,hL⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hB
  have hp := (hA.mul_mul_conjTranspose_same L).trace_nonneg
  have ht : Matrix.trace (A*B)=Matrix.trace (L*A*Lᴴ) := by
    rw [hL,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  rw [ht]
  exact (Complex.le_def.mp hp).1

def infallFidelity (ρ : Density (Fin 8)) : ℝ := (Matrix.trace (infallProjector*ρ.matrix)).re
def exteriorFidelity (ρ : Density (Fin 8)) : ℝ := (Matrix.trace (exteriorProjector*ρ.matrix)).re

theorem all_density_monogamy (ρ : Density (Fin 8)) :
    infallFidelity ρ + exteriorFidelity ρ ≤ 3/2 := by
  have h := positive_trace_pairing _ ρ.matrix bell_gap_positive ρ.positive
  simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_sub,Matrix.trace_smul,
    ρ.trace_one,smul_eq_mul,mul_one,bellSum,Matrix.add_mul,Matrix.trace_add,
    Complex.sub_re,Complex.add_re] at h
  norm_num at h
  unfold infallFidelity exteriorFidelity
  linarith

theorem amps_defect_positive (ρ : Density (Fin 8)) :
    1/2 ≤ (1-infallFidelity ρ)+(1-exteriorFidelity ρ) := by
  linarith [all_density_monogamy ρ]

theorem no_two_near_bell (ρ : Density (Fin 8)) (ε : ℝ) (hε : ε<1/4) :
    ¬(1-ε≤ infallFidelity ρ ∧ 1-ε≤exteriorFidelity ρ) := by
  rintro ⟨ha,hb⟩
  linarith [all_density_monogamy ρ]

end SixBirdsBH.Access
