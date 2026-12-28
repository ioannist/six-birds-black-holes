import SixBirdsBH.Closure.Smoothness.RetimedOriginalMember

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

namespace Plateau
/-- Four actual geometric jet values at (T*,1/4) in (1318).
The time switch is identically one here. R is the old scalar,
b is the old wave operator on f and g its squared gradient. -/
structure Jets where
  R : ℝ
  f : ℝ
  b : ℝ
  g : ℝ

variable (q : Jets)
def Jets.small : Prop :=
  |q.R| ≤ 1/100 ∧ |q.f| ≤ 1/100 ∧ |q.b-1| ≤ 1/100 ∧ |q.g| ≤ 1/100

def Jets.factor (t : ℝ) := 1+t*q.f
def Jets.value (t : ℝ) := q.factor t ^ 2 * q.R + 6*q.factor t*(t*q.b) - 12*(t^2*q.g)
def Jets.lin := 2*q.f*q.R+6*q.b
def Jets.quad := q.f^2*q.R+6*q.f*q.b-12*q.g

theorem expand (t : ℝ) : q.value t = q.R+q.lin*t+q.quad*t^2 := by
  unfold Jets.value Jets.factor Jets.lin Jets.quad
  ring

theorem bounds (h : q.small) : |q.lin-6| ≤ 1/4 ∧ |q.quad| ≤ 1/2 := by
  obtain ⟨hr,hf,hb,hg⟩ := h
  have hb' : |q.b| ≤ 101/100 := by rw [abs_le]; rw [abs_le] at hb; constructor <;> linarith
  have hr' : |q.f*q.R| ≤ 1/100* (1/100) := by
    rw [abs_mul]
    exact mul_le_mul hf hr (abs_nonneg _) (by norm_num)
  have he : |q.f*(q.f*q.R)| ≤ 1/100*(1/100*(1/100)) := by
    rw [abs_mul]
    exact mul_le_mul hf hr' (abs_nonneg _) (by norm_num)
  have ht : |q.f*q.b| ≤ 1/100*(101/100) := by
    rw [abs_mul]
    exact mul_le_mul hf hb' (abs_nonneg _) (by norm_num)
  rw [abs_le] at hr' he ht hb hg
  unfold Jets.lin Jets.quad
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

theorem position (h : q.small) {t : ℝ} (ht : t ∈ Icc (1/12:ℝ) (1/4)) :
    0 < q.factor t ∧ 0 < (1/4)/q.factor t := by
  have hh : |t*q.f| ≤ 1/4*(1/100) := by
    rw [abs_mul,abs_of_pos (lt_of_lt_of_le (by norm_num) ht.1)]
    exact mul_le_mul ht.2 h.2.1 (abs_nonneg _) (by norm_num)
  have hp : 0 < q.factor t := by unfold Jets.factor; linarith [(abs_le.mp hh).1]
  exact ⟨hp,div_pos (by norm_num) hp⟩
end Plateau

#print axioms Plateau.Jets
#print axioms Plateau.Jets.small
#print axioms Plateau.Jets.factor
#print axioms Plateau.Jets.value
#print axioms Plateau.Jets.lin
#print axioms Plateau.Jets.quad
#print axioms Plateau.expand
#print axioms Plateau.bounds
#print axioms Plateau.position
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
