import SixBirdsBH.Replica.CanonicalMassTwoHeat

/-! Identification of the calibrated scalar series with the original
two-bank Hamiltonian in a bounded realization of the native trace. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Replica

def canonicalBankEnergy {A : Type*} [Ring A] [Algebra ℝ A] (lam Φ : ℝ) (a : A) : A :=
  (2*Φ*lam^2)⁻¹ • (1-(Real.sqrt (1-canonicalHeatQ lam)/2) • a)

def canonicalHamiltonian {A : Type*} [Ring A] [Algebra ℝ A] (lam d Φ g : ℝ)
    (a₁ a₂ y : A) : A :=
  canonicalBankEnergy lam Φ a₁ + canonicalBankEnergy lam Φ a₂ +
    (g*canonicalHeatInteractionScale lam d) • y

theorem canonical_heat_generator_identification {A : Type*} [Ring A] [Algebra ℝ A]
    (ev : SynchronizedAlgebra 3 →ₐ[ℝ] A) (lam d β Φ g : ℝ) (hlam : lam ≠ 0) (hΦ : Φ ≠ 0) :
    (-β) • canonicalHamiltonian lam d Φ g (ev (FreeAlgebra.ι ℝ 0))
        (ev (FreeAlgebra.ι ℝ 1)) (ev (FreeAlgebra.ι ℝ 2)) =
      algebraMap ℝ A (-β/(Φ*lam^2)) + ev (canonicalHeatGenerator lam d β Φ g) := by
  let c := (2*Φ*lam^2)⁻¹
  let b := Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2)
  have he (a : A) : canonicalBankEnergy lam Φ a = c • 1-b • a := by
    unfold canonicalBankEnergy
    rw [smul_sub,smul_smul]
    have hb : (2*Φ*lam^2)⁻¹ * (Real.sqrt (1-canonicalHeatQ lam)/2) = b := by
      unfold b
      field_simp [hlam,hΦ]
      ring
    rw [hb]
  unfold canonicalHamiltonian canonicalHeatGenerator canonicalHeatWeight
  rw [he,he,map_sum,Fin.sum_univ_three]
  simp only [map_smul,if_neg (by decide : (0 : Fin 3) ≠ 2),
    if_neg (by decide : (1 : Fin 3) ≠ 2),
    Algebra.algebraMap_eq_smul_one,smul_add,smul_sub,smul_smul]
  have h₀ : (-β)*c+(-β)*c = -β/(Φ*lam^2) := by
    unfold c
    field_simp [hlam,hΦ]
    ring
  have h₁ : -((-β)*b) = β*Real.sqrt (1-canonicalHeatQ lam)/(4*Φ*lam^2) := by
    unfold b
    ring
  have h₂ : (-β)*(g*canonicalHeatInteractionScale lam d) = -β*g*canonicalHeatInteractionScale lam d := by
    ring
  rw [h₂]
  simp only [sub_eq_add_neg, ← neg_smul]
  rw [h₁]
  have hconst : ((-β*c) • (1 : A)) + ((-β*c) • (1 : A)) =
      (-β/(Φ*lam^2)) • (1 : A) := by rw [← add_smul,h₀]
  rw [← hconst]
  abel

theorem canonical_edge_heat_eq_gibbs {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ev : SynchronizedAlgebra 3 →ₐ[ℝ] A) (σ : A →L[ℝ] ℝ) (lam d β Φ g : ℝ)
    (hlam : lam ≠ 0) (hΦ : Φ ≠ 0) (hσ : ∀ a, σ (ev a) = canonicalHeatTrace lam d a) :
    canonicalEdgeHeat lam d β Φ g =
      σ (NormedSpace.exp ((-β) • canonicalHamiltonian lam d Φ g
        (ev (FreeAlgebra.ι ℝ 0)) (ev (FreeAlgebra.ι ℝ 1)) (ev (FreeAlgebra.ι ℝ 2)))) /
          (canonicalHeatEdgeFactor lam)^2 := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [canonical_heat_generator_identification ev lam d β Φ g hlam hΦ,
    NormedSpace.exp_add_of_commute (Algebra.commutes _ _), ← NormedSpace.algebraMap_exp_comm,
    ← Real.exp_eq_exp_ℝ,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,map_smul,smul_eq_mul,
    ← trace_heat_series_eq_exp _ ev σ hσ]
  rfl

#print axioms canonical_heat_generator_identification
#print axioms canonical_edge_heat_eq_gibbs

end SixBirdsBH.Replica
