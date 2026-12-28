import SixBirdsBH.Closure.Smoothness.TangentControls
import SixBirdsBH.Closure.Smoothness.CoherentSelectorWord

/-! The controls are *only* the two full signed JC contacts with
√m weights. The last included excitation is 16. The separate vacuum
is fixed. No level-selective generator is assumed. -/
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator Real
namespace SixBirdsBH.Closure.Smoothness.AcousticControls
open TangentControls NormedSpace SixBirdsQGGR
open SixBirdsBH.Evaporation (Qubit)
set_option synthInstance.maxSize 1400
set_option maxHeartbeats 1300000

abbrev Level := Fin 16
abbrev Spin := CMatrix Qubit Qubit
abbrev Bank := Level → Spin
scoped instance : CStarAlgebra Bank := {}
def m (i : Level) : ℝ := i.val+1
def x : Spin := -Complex.I • PeriodMatchedSelector.X
def y : Spin := !![0,-1;1,0]
def z : Spin := !![-Complex.I,0;0,Complex.I]
def jc (a : Spin) : Bank := fun i => √(m i) • a
def d : Bank := fun i => m i • z
def row (u : Level → ℝ) : Bank := fun i => u i • x

theorem signs : star x = -x ∧ star y = -y := by
  change xᴴ = -x ∧ yᴴ = -y
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [x,y,PeriodMatchedSelector.X,Matrix.conjTranspose_apply]

theorem pauli : x*y-y*x = (2:ℝ) • z ∧ z*x-x*z = (2:ℝ) • y ∧
    z*y-y*z = (-2:ℝ) • x := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [x,y,z,PeriodMatchedSelector.X,Matrix.mul_apply,Complex.real_smul,Complex.I_mul_I] <;> ring

def pulse : Set Bank := {U | ∃ t : ℝ, U = exp (t • jc x) ∨ U = exp (t • jc y)}
def words : Submonoid Bank := Submonoid.closure pulse
def limit : Submonoid Bank := words.topologicalClosure

theorem closed : IsClosed (limit : Set Bank) := words.isClosed_topologicalClosure

theorem initial : Can limit (jc x) ∧ Can limit (jc y) := by
  have skew (a : Spin) (ha : star a = -a) : star (jc a) = -jc a := by
    funext j
    rw [Pi.star_apply,jc,star_smul,ha,star_trivial,smul_neg]
    rfl
  constructor
  · exact ⟨skew x signs.1,fun t => words.le_topologicalClosure
      (Submonoid.subset_closure (show exp (t • jc x) ∈ pulse from ⟨t,Or.inl rfl⟩))⟩
  · exact ⟨skew y signs.2,fun t => words.le_topologicalClosure
      (Submonoid.subset_closure (show exp (t • jc y) ∈ pulse from ⟨t,Or.inr rfl⟩))⟩

theorem positive (i : Level) : 0 < m i := by unfold m; positivity

theorem comm {a b k : Spin} {r : ℝ} (h : a*b-b*a = r • k) (s t : ℝ) :
    (s • a)*(t • b) - (t • b)*(s • a) = (s*t*r) • k := by
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
    smul_smul,smul_smul,mul_comm t,← smul_sub,h,smul_smul]

theorem diagonal : Can limit d := by
  have h := (initial.1.bracket initial.2 closed).scale (1/2)
  convert h using 1
  funext i
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,jc,d,comm pauli.1,
    Real.mul_self_sqrt (positive i).le,smul_smul]
  congr 1
  ring

theorem next (u : Level → ℝ) (h : Can limit (row u)) :
    Can limit (row fun i => m i ^ 2 * u i) := by
  have hd := (diagonal.bracket (diagonal.bracket h closed) closed).scale (-1/4)
  convert hd using 1
  funext i
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.mul_apply,row,d,comm pauli.2.1,comm pauli.2.2,smul_smul]
  congr 1
  ring

theorem different {i j : Level} (h : i ≠ j) : m i ^ 2 - m j ^ 2 ≠ 0 := by
  intro he
  have hv := (sq_eq_sq₀ (positive i).le (positive j).le).mp (sub_eq_zero.mp he)
  unfold m at hv
  exact h (Fin.ext (by exact_mod_cast add_right_cancel hv))

/-- Successively zero the other rows in the same word limit. -/
theorem annihilate (k : Level) (s : Finset Level) (hk : k ∉ s) :
    ∃ u : Level → ℝ, Can limit (row u) ∧ u k = 1 ∧ ∀ j ∈ s, u j = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i => (√(m k))⁻¹ * √(m i),?_,inv_mul_cancel₀ (Real.sqrt_pos.mpr
      (positive k)).ne',by simp⟩
    convert initial.1.scale ((√(m k))⁻¹) using 1
    funext i
    simp [row,jc,smul_smul]
  | @insert j s hj ih =>
    rw [Finset.mem_insert,not_or] at hk
    obtain ⟨u,h,hu,hz⟩ := ih hk.2
    let r := m k ^ 2 - m j ^ 2
    refine ⟨fun i => r⁻¹ * (m i ^ 2 * u i - m j ^ 2 * u i),?_,?_,?_⟩
    · convert ((next u h).sub (h.scale (m j ^ 2)) closed).scale r⁻¹ using 1
      funext i
      simp only [Pi.smul_apply,Pi.sub_apply,row,← smul_smul,sub_smul]
    · simp only [hu,mul_one]
      exact inv_mul_cancel₀ (different hk.1)
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|hs
      · simp
      · simp [hz i hs]

def single (k : Level) : Bank := fun i => if i = k then x else 0

theorem individual (k : Level) : Can limit (single k) := by
  obtain ⟨u,h,hu,hz⟩ := annihilate k (Finset.univ.erase k) (Finset.notMem_erase _ _)
  convert h using 1
  funext i
  by_cases hi : i=k
  · simp [row,single,hi,hu]
  · simp [row,single,hi,hz i (by simp [hi])]

#print axioms signs
#print axioms pauli
#print axioms closed
#print axioms initial
#print axioms positive
#print axioms comm
#print axioms diagonal
#print axioms next
#print axioms different
#print axioms annihilate
#print axioms individual
