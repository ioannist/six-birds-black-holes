import SixBirdsBH.Closure.Smoothness.AcousticWord

/-! The sign product acts at fixed total excitation. The ordinary
carrier connects adjacent total excitations. Account for the vacuum
and the 16th block even on carrier edge 15. -/
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator Real
namespace SixBirdsBH.Closure.Smoothness.CarrierEcho
open NormedSpace SixBirdsQGGR AcousticControls AcousticWord PeriodMatchedSelector
open SixBirdsBH.Evaporation (Qubit)
set_option synthInstance.maxSize 1500
set_option maxHeartbeats 1300000

theorem swap : exp ((π/2) • x) = -Complex.I • X := by
  rw [← resonant_flip (q:=1) (by norm_num),resonant (q:=1) (by norm_num),OccupiedContact.fire]
  congr 1
  ext i j
  simp [x,Matrix.smul_apply,Complex.real_smul,OccupiedContact.rate]
  ring

theorem full : exp (π • x) = -1 := by
  letI : NormedAlgebra ℚ Spin := NormedAlgebra.restrictScalars ℚ ℂ _
  have hx : X*X = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X,Matrix.mul_apply]
  rw [show π • x = (π/2) • x + (π/2) • x by rw [← add_smul,add_halves],
    exp_add_of_commute (Commute.refl _),swap,smul_mul_assoc,mul_smul_comm,hx,
    smul_smul,neg_mul_neg,Complex.I_mul_I,neg_smul,one_smul]

def visit (k : Level) : Level → ℝ := fun i => if i=k then π/2 else 0
def reverseAbove (k : Level) : Level → ℝ := fun i => if k ≤ i then π else 0
def sgn (k : Level) (j : ℕ) : ℂ := if j ≤ k.val then 1 else -1

theorem edge (k i : Level) :
    aim (visit k) i = if i=k then -Complex.I • X else 1 := by
  rw [on_level,visit]
  split <;> simp [swap]

theorem sign (k i : Level) :
    aim (reverseAbove k) i = sgn k (i.val+1) • (1 : Spin) := by
  rw [on_level,reverseAbove,sgn]
  by_cases h : k ≤ i
  · simp [h,show ¬i.val+1 ≤ k.val from fun e => Nat.not_succ_le_self i.val (e.trans h),full]
  · simp [h,show i.val+1 ≤ k.val from Nat.lt_of_not_ge h]

/-- At fixed carrier occupation i the two signs are indexed by i and i+1. -/
def D (k i : Level) : Spin := Matrix.diagonal fun a : Qubit => sgn k (i.val+a.val)

theorem vacuum (k : Level) : sgn k 0 = 1 := by simp [sgn]

theorem involution (k i : Level) : D k i * D k i = 1 := by
  rw [D,Matrix.diagonal_mul_diagonal]
  have hs (j : ℕ) : sgn k j * sgn k j = 1 := by unfold sgn; split <;> simp
  simp only [hs,Matrix.diagonal_one]

theorem toggle (k i : Level) :
    D k i * x * D k i = if i=k then -x else x := by
  rcases lt_trichotomy i k with h|rfl|h
  · have hlt : i.val < k.val := h
    have hs : D k i = 1 := by
      have hh (a : Qubit) : sgn k (i.val+a.val) = 1 := if_pos (by omega)
      simp only [D,hh,Matrix.diagonal_one]
    rw [hs,one_mul,mul_one,if_neg h.ne]
  · rw [if_pos rfl]
    have hs : D i i = Matrix.diagonal ![(1:ℂ),-1] := by
      unfold D
      congr 1
      funext a
      fin_cases a <;> simp [sgn]
    rw [hs]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [x,X,Matrix.mul_apply]
  · have hlt : k.val < i.val := h
    have hs : D k i = -1 := by
      have hh (a : Qubit) : sgn k (i.val+a.val) = -1 := if_neg (by omega)
      simp only [D,hh]
      ext a b
      by_cases hh' : a=b <;> simp [hh']
    rw [hs,neg_mul,mul_neg,one_mul,mul_one,neg_neg,if_neg h.ne']

def sequence (k i : Level) :=
  exp ((π/4) • x) * (D k i * exp ((-π/4) • x) * D k i)

theorem selected (k i : Level) :
    sequence k i = if i=k then -Complex.I • X else 1 := by
  letI : NormedAlgebra ℚ Spin := NormedAlgebra.restrictScalars ℚ ℂ _
  let U : Spinˣ := ⟨D k i,D k i,involution k i,involution k i⟩
  have hc : D k i * exp ((-π/4) • x) * D k i = exp ((-π/4) • (D k i * x * D k i)) := by
    rw [← smul_mul_assoc,← mul_smul_comm]
    exact (exp_units_conj U _).symm
  rw [sequence,hc,toggle,← exp_add_of_commute (by
    split
    · rw [smul_neg]
      exact ((Commute.refl x).smul_left _ |>.smul_right _).neg_right
    · exact (Commute.refl x).smul_left _ |>.smul_right _)]
  split
  · rw [smul_neg,← sub_eq_add_neg,← sub_smul,show π/4 - -π/4 = π/2 by ring,swap]
  · rw [← add_smul,show π/4 + -π/4 = 0 by ring,zero_smul,exp_zero]

#print axioms swap
#print axioms full
#print axioms edge
#print axioms sign
#print axioms vacuum
#print axioms involution
#print axioms toggle
#print axioms selected
