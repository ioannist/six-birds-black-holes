import SixBirdsBH.Replica.Gravitational.HardFilterStack

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable (P : Fin 2 → Poly k)
def nominal (R : ℕ) := thermalHeraldScale (bill R (P 0)) (bill R (P 1))
def success (R K : ℕ) := thermalHeraldSuccKraus (bill R (P 0)) (bill R (P 1))
  (filterRow R K (P 0)) (filterRow R K (P 1))
def failure (R K : ℕ) := CFC.sqrt (1 - (success P R K)ᴴ * success P R K)

theorem complete (h : ∀ i, R + degree (P i) ≤ K) :
    (success P R K)ᴴ * success P R K ≤ (1/4:ℝ) • (1 : Matrix (Box k K) (Box k K) ℂ) ∧
    (success P R K)ᴴ * success P R K + (failure P R K)ᴴ * failure P R K = 1 := by
  have he := thermal_heralded_kraus_complete _ _ (bill_pos R (P 0)) (bill_pos R (P 1))
    _ _ (filter_bound (P 0) (h 0)) (filter_bound (P 1) (h 1))
  exact ⟨he.1,he.2.2⟩

theorem amps (i : Fin 2) (m n : Box k K) :
    success P R K (i,m) n = (nominal P R : ℂ) * filterRow R K (P i) m n := by
  fin_cases i <;> simp [success,nominal,thermalHeraldSuccKraus]

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable (X : Fin 2 → Occ k → G) (c : Chart X K)

def full (R : ℕ) :
    Matrix (Fin 2 × (Option (Fin c.N) × Box k K)) (Option (Fin c.N) × Box k K) ℂ :=
  Matrix.of fun t s => if t.2.1 = s.1 then success P R K (t.1,t.2.2) s.2 else 0

theorem occupied (R : ℕ) :
    full P X c R * input X c = (nominal P R : ℂ) • joint X c P R := by
  ext ⟨i,b,m⟩ j
  simp only [Matrix.mul_apply,full,Matrix.of_apply,Fintype.sum_prod_type,Matrix.smul_apply,
    joint,smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · simp [amps,Finset.mul_sum,mul_assoc]
  · intro j' _ hj'
    simp [Ne.symm hj']
  · simp

theorem unscaled (R : ℕ) :
    ((nominal P R : ℂ)⁻¹) • (full P X c R * input X c) - wanted X c = miss X c P R := by
  have hr : 0 < nominal P R := thermalHeraldScale_pos _ _
  have hn : (nominal P R : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [occupied,inv_smul_smul₀ hn]
  rfl

#print axioms nominal
#print axioms success
#print axioms failure
#print axioms complete
#print axioms amps
#print axioms full
#print axioms occupied
#print axioms unscaled
end SixBirdsBH.Replica.Gravitational.HardFilter
