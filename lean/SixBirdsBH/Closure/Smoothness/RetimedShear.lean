import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

/-- One complete four-stroke loop. Its direction is a local Cauchy
vector, with strength 2ab in the forward-label convention. -/
def shear (z : E) (r : ℝ) (x : E) := x + (r * B z x) • z

include skew in
theorem alt (z : E) : B z z = 0 := by linarith [skew z z]

include skew in
theorem keeps (z : E) (r : ℝ) (x y : E) :
    B (shear B z r x) (shear B z r y) = B x y := by
  simp only [shear,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    alt B skew z]
  rw [skew x z]
  ring

include skew in
theorem undo (z : E) (r : ℝ) (x : E) : shear B z (-r) (shear B z r x) = x := by
  simp only [shear,map_add,map_smul,smul_eq_mul,alt B skew z,mul_zero,add_zero,neg_mul,
    neg_smul]
  rw [add_assoc,add_neg_cancel,add_zero]

theorem stays (hz : z ∈ S) (hx : x ∈ S) : shear B z r x ∈ S :=
  S.add_mem hx (S.smul_mem _ hz)

theorem fixes (h : B z x = 0) : shear B z r x = x := by simp [shear,h]

abbrev Move (E : Type*) := E × ℝ

def move (v w : E) : Move E := (w-v, (B w v)⁻¹)

def localMove (S : Submodule ℝ E) (q : Move E) := q.1 ∈ S ∧ |q.2| ≤ 2

theorem valid (hv : v ∈ S) (hw : w ∈ S) (h : 1/2 ≤ |B w v|) :
    localMove S (move B v w) := by
  refine ⟨S.sub_mem hw hv,?_⟩
  have hp : 0 < |B w v| := by linarith
  change |(B w v)⁻¹| ≤ _
  rw [abs_inv,← one_div,div_le_iff₀ hp]
  linarith

include skew in
theorem arrives (h : 1/2 ≤ |B w v|) :
    shear B (move B v w).1 (move B v w).2 v = w := by
  have hm : B w v ≠ 0 := abs_pos.mp (by linarith)
  simp [shear,move,map_sub,alt B skew,hm]

def play : List (Move E) → E → E
  | [], x => x
  | q::l, x => play l (shear B q.1 q.2 x)

theorem along (l k : List (Move E)) (x : E) :
    play B (l ++ k) x = play B k (play B l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => exact ih _

include skew in
theorem paired (l : List (Move E)) (x y : E) :
    B (play B l x) (play B l y) = B x y := by
  induction l generalizing x y with
  | nil => rfl
  | cons a l ih => simp only [play,ih,keeps B skew]

theorem supported (l : List (Move E)) (h : ∀ q ∈ l, localMove S q) (hx : x ∈ S) :
    play B l x ∈ S := by
  induction l generalizing x with
  | nil => exact hx
  | cons a l ih =>
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) (stays B (h a (by simp)).1 hx)

#print axioms alt
#print axioms keeps
#print axioms undo
#print axioms stays
#print axioms fixes
#print axioms valid
#print axioms arrives
#print axioms along
#print axioms paired
#print axioms supported
end SixBirdsBH.Closure.Smoothness.NarrowStation
