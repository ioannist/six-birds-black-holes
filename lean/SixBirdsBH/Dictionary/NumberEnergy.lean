import SixBirdsBH.Horizon.NativeSchedule
import SixBirdsBH.Thermodynamics.Gibbs

/-! Independently fixed homogeneous number Hamiltonian. The canonical package
is the ACTUAL normalized Gibbs law selected by its energy constraint, on the
entire computational energy basis. No source label selects a fitted law.
Only active energy values are assigned energy-matching/positive-price claims.
This is a finite canonical closure, with no Hawking or mass calibration. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Dictionary.ThermalPackaging
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Horizon
open SixBirdsBH.Thermodynamics.GibbsCore SixBirdsBH.Thermodynamics.GibbsLimits
open SixBirdsBH.Thermodynamics.GibbsPrice SixBirdsBH.Thermodynamics.GibbsRegimes

def occupationNat {n : ℕ} (b : Basis (Fin n)) : ℕ := ∑ i,(b i).val
def numberCost (n : ℕ) (b : Basis (Fin n)) : ℝ := occupationNat b
def numberOperator (n : ℕ) : CMatrix (Basis (Fin n)) (Basis (Fin n)) :=
  Matrix.diagonal (fun b => (numberCost n b : ℂ))

def numberEnergy {n : ℕ} (ρ : Density (Basis (Fin n))) : ℝ :=
  ∑ b,(ρ.matrix b b).re*numberCost n b

theorem number_energy_trace {n : ℕ} (ρ : Density (Basis (Fin n))) :
    (Matrix.trace (ρ.matrix*numberOperator n)).re=numberEnergy ρ := by
  simp [Matrix.trace,Matrix.mul_diagonal,numberOperator,numberEnergy,Complex.mul_re]

theorem number_energy_basis {n : ℕ} (b : Basis (Fin n)) :
    numberEnergy (basisState b)=numberCost n b := by
  unfold numberEnergy
  rw [Finset.sum_eq_single b]
  · simp [basisState,Density.pure,Matrix.vecMulVec]
  · intro x _ hxb
    simp [basisState,Density.pure,Matrix.vecMulVec,hxb]
  · simp

/-- A finite law on the independently fixed energy eigenbasis is represented
by its actual diagonal density; normalization and positivity are derived. -/
def lawDensity {I : Type*} [Fintype I] [DecidableEq I] (p : FiniteLaw I) : Density I where
  matrix := Matrix.diagonal (fun i => (p.mass i : ℂ))
  positive := Matrix.PosSemidef.diagonal (fun i => by
    change (0 : ℂ)≤(p.mass i : ℂ)
    exact Complex.zero_le_real.mpr (p.nonneg i))
  trace_one := by
    rw [Matrix.trace_diagonal]
    exact_mod_cast p.total

theorem law_density_injective {I : Type*} [Fintype I] [DecidableEq I] :
    Function.Injective (lawDensity (I:=I)) := by
  intro p q he
  apply FiniteLaw.ext
  intro i
  have hi := congrArg (fun ρ : Density I => ρ.matrix i i) he
  exact_mod_cast (show (p.mass i : ℂ)=(q.mass i : ℂ) by simpa [lawDensity] using hi)

theorem number_energy_law (n : ℕ) (p : FiniteLaw (Basis (Fin n))) :
    numberEnergy (lawDensity p)=meanCost p (numberCost n) := by
  simp [numberEnergy,lawDensity,meanCost]

theorem number_ground (n : ℕ) : groundEnergy (numberCost n)=0 := by
  apply ground_energy_eq_of_le
  · intro b
    exact Nat.cast_nonneg _
  · exact ⟨zeroWord _,by simp [numberCost,occupationNat,zeroWord]⟩

theorem number_nonconstant (n : ℕ) (hn : 0<n) : ∃ i j,numberCost n i≠numberCost n j := by
  refine ⟨zeroWord _,(fun _ => 1),?_⟩
  intro he
  have hz : (0 : ℝ)=(n : ℝ) := by
    simpa [numberCost,occupationNat,zeroWord] using he
  have hp : (0 : ℝ)<n := by exact_mod_cast hn
  exact (ne_of_gt hp) hz.symm

theorem uniform_number_from_sum (n total : ℕ)
    (hs : (∑ b : Basis (Fin n),occupationNat b)=total) :
    uniformCost (numberCost n)=(total : ℝ)/(2^n : ℕ) := by
  unfold uniformCost meanCost
  change (∑ b : Basis (Fin n),(Fintype.card (Basis (Fin n)) : ℝ)⁻¹ * (occupationNat b : ℝ))=_
  rw [← Finset.mul_sum,← Nat.cast_sum,hs]
  simp [Basis,Fintype.card_fun,div_eq_mul_inv,mul_comm]

theorem uniform_number_four : uniformCost (numberCost 4)=2 := by
  have hs : (∑ b : Basis (Fin 4),occupationNat b)=32 := by decide
  rw [uniform_number_from_sum 4 32 hs]
  norm_num

theorem uniform_number_five : uniformCost (numberCost 5)=5/2 := by
  have hs : (∑ b : Basis (Fin 5),occupationNat b)=80 := by decide
  rw [uniform_number_from_sum 5 80 hs]
  norm_num

theorem uniform_number_six : uniformCost (numberCost 6)=3 := by
  have hs : (∑ b : Basis (Fin 6),occupationNat b)=192 := by decide
  rw [uniform_number_from_sum 6 192 hs]
  norm_num

/-- Canonical energy closure, constructed from the independent number cost.
The unrestricted inverse is only used below with proved active mean values. -/
def canonicalNumberLaw (n : ℕ) (energy : ℝ) : FiniteLaw (Basis (Fin n)) :=
  gibbs (numberCost n) (inverseMean (numberCost n) energy)

def canonicalNumberDensity (n : ℕ) (energy : ℝ) : Density (Basis (Fin n)) :=
  lawDensity (canonicalNumberLaw n energy)

def thermalNumberPackage {n : ℕ} (ρ : Density (Basis (Fin n))) : Density (Basis (Fin n)) :=
  canonicalNumberDensity n (numberEnergy ρ)

theorem canonical_number_active (n : ℕ) (hn : 0<n) (energy : ℝ)
    (he : energy∈activeBudgets (numberCost n)) :
    0< inverseMean (numberCost n) energy ∧
      numberEnergy (canonicalNumberDensity n energy)=energy := by
  have h := actual_price_active (numberCost n) (number_nonconstant n hn) energy he
  exact ⟨h.1,by rw [canonicalNumberDensity,number_energy_law]; exact h.2⟩

theorem canonical_number_unique_optimizer (n : ℕ) (hn : 0<n) (energy : ℝ)
    (he : energy∈activeBudgets (numberCost n)) (p : FiniteLaw (Basis (Fin n)))
    (hp : meanCost p (numberCost n)≤energy) :
    p.entropy≤(canonicalNumberLaw n energy).entropy ∧
      (p.entropy=(canonicalNumberLaw n energy).entropy ↔ p=canonicalNumberLaw n energy) := by
  have h := actual_price_active (numberCost n) (number_nonconstant n hn) energy he
  exact actual_gibbs_budget_unique (numberCost n) _ energy h.1.le h.2 p hp

theorem canonical_number_distinct (n : ℕ) (hn : 0<n) (a b : ℝ)
    (ha : a∈activeBudgets (numberCost n)) (hb : b∈activeBudgets (numberCost n)) (hne : a≠b) :
    canonicalNumberDensity n a≠canonicalNumberDensity n b := by
  intro he
  have hh := congrArg numberEnergy he
  rw [(canonical_number_active n hn a ha).2,(canonical_number_active n hn b hb).2] at hh
  exact hne hh

theorem number_four_one_active : (1 : ℝ)∈activeBudgets (numberCost 4) := by
  change groundEnergy (numberCost 4)<1 ∧ 1<uniformCost (numberCost 4)
  rw [number_ground,uniform_number_four]
  norm_num

theorem number_five_one_active : (1 : ℝ)∈activeBudgets (numberCost 5) := by
  change groundEnergy (numberCost 5)<1 ∧ 1<uniformCost (numberCost 5)
  rw [number_ground,uniform_number_five]
  norm_num

theorem number_five_two_active : (2 : ℝ)∈activeBudgets (numberCost 5) := by
  change groundEnergy (numberCost 5)<2 ∧ 2<uniformCost (numberCost 5)
  rw [number_ground,uniform_number_five]
  norm_num

theorem number_six_two_active : (2 : ℝ)∈activeBudgets (numberCost 6) := by
  change groundEnergy (numberCost 6)<2 ∧ 2<uniformCost (numberCost 6)
  rw [number_ground,uniform_number_six]
  norm_num

end SixBirdsBH.Dictionary.ThermalPackaging
