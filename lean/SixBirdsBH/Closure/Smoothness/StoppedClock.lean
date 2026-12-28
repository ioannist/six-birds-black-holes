import SixBirdsBH.Closure.Approximate.ReceiverReturnClock

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.StoppedSource
set_option maxHeartbeats 600000

open SixBirdsBH.Closure.Approximate.ReceiverClock
open Real
variable {M : ℝ}

/-- The two period-1000 selectors, transfer and all fine gates
at either site use the coordinate rates in (22) of the joint return. -/
def site (M : ℝ) :=
  let χ := 10^8*π/M
  2000*π/χ + π/(2*(χ/2000)) + 100*π/χ+10*π/χ+M/10000

theorem serial (hm : 0 < M) : site M = 1311*M/10000000 := by
  unfold site
  have hp := Real.pi_pos
  field_simp
  <;> ring

/-- Count occupied controls at each of the three early slots.
Unused time is reserved for the last message and all guards. -/
def count (g r f : ℕ) := 1+3*(g+8*(1+2)*r+8*f+4)

def serialEarly (M : ℝ) (N : ℕ) :=
  (N:ℝ)*(M/(2^16*(N:ℝ)))+M/10000

theorem locked (N : ℕ) (hn : 0 < N) (hm : 0 < M) :
    serialEarly M N = M/2^16+M/10000 ∧ serialEarly M N < M/4000 := by
  have hu : serialEarly M N = M/2^16+M/10000 := by
    have hh : (N:ℝ) ≠ 0 := by positivity
    unfold serialEarly
    field_simp
  exact ⟨hu, by rw [hu]; linarith⟩

def ready (M : ℝ) (t : ℝ) :=
  t*M/1000+M/100000+site M+M/2^20

theorem slots (h : ℝ) (g r f : ℕ) (hm : 0 < M) :
    ready M 14 < 1422*M/100000 ∧ ready M 2 < 222*M/100000 ∧
    serialEarly M (count g r f) < M/4000 ∧
    ReturnClock M h (1422*M/100000 + M/4000)
      (h + 222*M/100000 + M/4000) (M/100) := by
  have hn : 0 < count g r f := Nat.zero_lt_one.trans_le (Nat.le_add_right _ _)
  have he := locked _ hn hm
  refine ⟨?_,?_,he.2,arrive hm (by positivity) (by linarith)
    (by linarith) (by linarith) (by positivity) le_rfl⟩
  all_goals rw [ready,serial hm]; linarith

theorem no_double (hm : 0 < M) :
    M/400 < 222*M/100000 + 2*(M/4000) := by linarith

#print axioms site
#print axioms serial
#print axioms count
#print axioms serialEarly
#print axioms locked
#print axioms ready
#print axioms slots
#print axioms no_double
end SixBirdsBH.Closure.Smoothness.StoppedSource
