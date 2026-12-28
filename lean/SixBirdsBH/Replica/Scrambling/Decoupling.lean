import SixBirdsBH.Recovery.DecouplingNecessary
import SixBirdsQGGR.Foundation.HilbertSchmidt
import SixBirdsBH.Limits.PurityProfileBound

/-! Direct finite-state return for the actual reference/complement defect.
All norms are on the owned Hermitian Hilbert--Schmidt carrier. The exact
Clifford recovery equivalence is carried from its owned theorem; no flatness
or approximate recovery theorem is asserted for Haar/native states. Haar
integration, the exposed moment-channel error, and Uhlmann are explicit
mathematical inputs in the accompanying source derivation, not new axioms
or fields carrying desired conclusions. Root owns compiler checks/repairs.
-/
noncomputable section
open scoped BigOperators Matrix RealInnerProductSpace ComplexOrder
set_option maxHeartbeats 3000000

namespace SixBirdsBH.Replica.Scrambling
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.PurityProfileBound

variable {R A C : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

/-- The ACTUAL full complement marginal, including formation E_F when
C = Basis (Unselected J) × Basis F in coherentScheduleState. -/
def complementMarginal (ρ : Density (R × (A × C))) : Density C :=
  ((complementJoint ρ).reindex (Equiv.prodComm R C)).marginalRight

def decouplingMatrix (ρ : Density (R × (A × C))) : CMatrix (R × C) (R × C) :=
  (complementJoint ρ).matrix - ((maximallyMixed R).tensor (complementMarginal ρ)).matrix

theorem decouplingMatrix_hermitian (ρ : Density (R × (A × C))) :
    (decouplingMatrix ρ)ᴴ = decouplingMatrix ρ := by
  unfold decouplingMatrix
  rw [Matrix.conjTranspose_sub, (complementJoint ρ).positive.isHermitian.eq,
    ((maximallyMixed R).tensor (complementMarginal ρ)).positive.isHermitian.eq]

def decouplingHS (ρ : Density (R × (A × C))) : HS.HermitianSpace (R × C) :=
  HS.hermitianEquiv (R × C) ⟨decouplingMatrix ρ, decouplingMatrix_hermitian ρ⟩

@[simp] theorem decouplingHS_matrix (ρ : Density (R × (A × C))) :
    HS.toMatrix (decouplingHS ρ) = decouplingMatrix ρ := rfl

def decouplingEnergy (ρ : Density (R × (A × C))) : ℝ := ‖decouplingHS ρ‖^2

theorem decouplingEnergy_nonneg (ρ : Density (R × (A × C))) :
    0 ≤ decouplingEnergy ρ := sq_nonneg _

theorem decouplingEnergy_trace (ρ : Density (R × (A × C))) :
    decouplingEnergy ρ =
      (Matrix.trace (decouplingMatrix ρ * decouplingMatrix ρ)).re := by
  unfold decouplingEnergy
  rw [← real_inner_self_eq_norm_sq, HS.inner_eq_trace, decouplingHS_matrix]

/-- The witness complement state in Decoupled must be the actual marginal.
No extra reference-flatness premise is needed for this canonical return. -/
theorem decoupled_canonical (ρ : Density (R × (A × C))) (h : Decoupled ρ) :
    complementJoint ρ = (maximallyMixed R).tensor (complementMarginal ρ) := by
  obtain ⟨σ,hσ⟩ := h
  have hm : complementMarginal ρ = σ := by
    apply density_ext
    ext c d
    change (∑ r,(complementJoint ρ).matrix (r,c) (r,d)) = σ.matrix c d
    rw [hσ]
    change (∑ r,(maximallyMixed R).matrix r r * σ.matrix c d) = σ.matrix c d
    rw [← Finset.sum_mul]
    have ht : (∑ r,(maximallyMixed R).matrix r r) = 1 :=
      (maximallyMixed R).trace_one
    rw [ht, one_mul]
  rw [hm]
  exact hσ

theorem decouplingHS_zero_iff (ρ : Density (R × (A × C))) :
    decouplingHS ρ = 0 ↔ Decoupled ρ := by
  constructor
  · intro h
    have hm := congrArg (HS.toMatrix (ι:=R × C)) h
    change decouplingMatrix ρ = 0 at hm
    refine ⟨complementMarginal ρ,?_⟩
    apply density_ext
    exact sub_eq_zero.mp hm
  · intro h
    apply HS.toMatrix_injective
    change decouplingMatrix ρ = 0
    unfold decouplingMatrix
    rw [decoupled_canonical ρ h, sub_self]

theorem decouplingEnergy_zero_iff (ρ : Density (R × (A × C))) :
    decouplingEnergy ρ = 0 ↔ Decoupled ρ := by
  simp [decouplingEnergy, decouplingHS_zero_iff]

section OwnedOriginalSource
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

theorem coherent_energy_zero_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    decouplingEnergy (coherentScheduleState S c J) = 0 ↔
      Decoupled (coherentScheduleState S c J) :=
  decouplingEnergy_zero_iff _

/-- This exact recovery wrapper is ONLY the owned Clifford LegalSchedule
case, whose flatness and full formation purification have already been proved. -/
theorem coherent_energy_zero_iff_recovery (S : LegalSchedule order)
    (c : EvaporationClock n) (J : Finset (ClassicalWires D F Z)) :
    decouplingEnergy (coherentScheduleState S c J) = 0 ↔
      CoherentRecovery (referenceAccess (coherentScheduleState S c J)) := by
  rw [coherent_energy_zero_iff, coherent_schedule_decoupled_iff_recovery]
end OwnedOriginalSource

/-- Scalar coefficient calculated by the separate two-copy swap derivation.
This definition by itself is NOT a Haar-integration theorem. -/
def swapBeta (a b : ℝ) : ℝ := a*(b^2-1)/((a*b)^2-1)
def diaryFactor (r : ℝ) : ℝ := 1-1/r^2
def haarDecouplingEnergy (a b r : ℝ) : ℝ :=
  a*(b^2-1)*(r^2-1)/(r^2*((a*b)^2-1))

theorem haar_energy_factor (a b r : ℝ) (hr : r≠0) :
    haarDecouplingEnergy a b r = swapBeta a b * diaryFactor r := by
  unfold haarDecouplingEnergy swapBeta diaryFactor
  by_cases hd : (a*b)^2-1=0
  · simp [hd]
  · field_simp [hr, hd]
    <;> ring

theorem haar_energy_reference_one (a b : ℝ) : haarDecouplingEnergy a b 1=0 := by
  simp [haarDecouplingEnergy]

theorem haar_energy_hole_one (a r : ℝ) : haarDecouplingEnergy a 1 r=0 := by
  simp [haarDecouplingEnergy]

theorem haar_energy_dimension_one : haarDecouplingEnergy 1 1 1=0 := by
  simp [haarDecouplingEnergy]

theorem diaryFactor_nonneg (r : ℝ) (hr : 1≤r) : 0≤diaryFactor r := by
  have hr0 : 0<r := by linarith
  have hsq : 1≤r^2 := by nlinarith
  have hdiv : 1/r^2≤1 := (div_le_one (sq_pos_of_pos hr0)).mpr hsq
  unfold diaryFactor
  linarith

theorem swapBeta_le_inverse (a b : ℝ) (ha : 1≤a) (hb : 1≤b)
    (hN : 1<a*b) : swapBeta a b ≤ 1/a := by
  have ha0 : 0<a := by linarith
  have hd : 0<(a*b)^2-1 := by nlinarith [sq_nonneg (a*b-1)]
  unfold swapBeta
  apply (div_le_iff₀ hd).mpr
  have he : (1/a)*((a*b)^2-1)=((a*b)^2-1)/a := by ring
  rw [he]
  apply (le_div_iff₀ ha0).mpr
  nlinarith [sq_nonneg (a-1)]

theorem haar_energy_upper (a b r : ℝ) (ha : 1≤a) (hb : 1≤b)
    (hr : 1≤r) (hN : 1<a*b) : haarDecouplingEnergy a b r ≤ diaryFactor r/a := by
  have hr0 : r≠0 := by linarith
  rw [haar_energy_factor a b r hr0]
  calc
    _ ≤ (1/a)*diaryFactor r :=
      mul_le_mul_of_nonneg_right (swapBeta_le_inverse a b ha hb hN)
        (diaryFactor_nonneg r hr)
    _ = diaryFactor r/a := by ring

/-- Finite-law Markov for the squared norm of the ACTUAL matrix defect.
The right side is its actual finite mean, not a supplied failure field. -/
theorem decoupling_norm_markov {X : Type*} [Fintype X]
    (μ : FiniteLaw X) (state : X → Density (R × (A × C)))
    (u : ℝ) (hu : 0<u) :
    eventMass μ (fun x => u≤‖decouplingHS (state x)‖) ≤
      (∑ x,μ.mass x*decouplingEnergy (state x))/u^2 := by
  classical
  have hm := finite_union_markov μ
    (fun x (_ : Fin 1) => decouplingEnergy (state x))
    (fun _ : Fin 1 => ∑ x,μ.mass x*decouplingEnergy (state x))
    (fun x _ => decouplingEnergy_nonneg (state x)) (fun _ => le_rfl)
    (u^2) (sq_pos_of_pos hu)
  have he (x : X) : (u≤‖decouplingHS (state x)‖) ↔
      u^2≤decouplingEnergy (state x) := by
    unfold decouplingEnergy
    have hn := norm_nonneg (decouplingHS (state x))
    constructor <;> intro h <;> nlinarith
  simpa only [he, exists_const, Fin.sum_univ_one] using hm

/-- Direct consuming wrapper for an independently proved moment estimate.
Haar integration/design estimates are not inferred from this probability step. -/
theorem decoupling_tail_of_mean {X : Type*} [Fintype X]
    (μ : FiniteLaw X) (state : X → Density (R × (A × C)))
    (bound u : ℝ) (hu : 0<u)
    (hmean : (∑ x,μ.mass x*decouplingEnergy (state x))≤bound) :
    eventMass μ (fun x => u≤‖decouplingHS (state x)‖) ≤ bound/u^2 := by
  have h := decoupling_norm_markov μ state u hu
  apply (le_div_iff₀ (sq_pos_of_pos hu)).mpr
  exact ((le_div_iff₀ (sq_pos_of_pos hu)).mp h).trans hmean

#print axioms complementMarginal
#print axioms decouplingMatrix
#print axioms decouplingMatrix_hermitian
#print axioms decouplingHS
#print axioms decouplingHS_matrix
#print axioms decouplingEnergy
#print axioms decouplingEnergy_nonneg
#print axioms decouplingEnergy_trace
#print axioms decoupled_canonical
#print axioms decouplingHS_zero_iff
#print axioms decouplingEnergy_zero_iff
#print axioms coherent_energy_zero_iff
#print axioms coherent_energy_zero_iff_recovery
#print axioms swapBeta
#print axioms diaryFactor
#print axioms haarDecouplingEnergy
#print axioms haar_energy_factor
#print axioms haar_energy_reference_one
#print axioms haar_energy_hole_one
#print axioms haar_energy_dimension_one
#print axioms diaryFactor_nonneg
#print axioms swapBeta_le_inverse
#print axioms haar_energy_upper
#print axioms decoupling_norm_markov
#print axioms decoupling_tail_of_mean
end SixBirdsBH.Replica.Scrambling
