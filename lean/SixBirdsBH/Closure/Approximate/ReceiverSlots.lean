import SixBirdsBH.Closure.Approximate.ReceiverCellPulse

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

open ReceiverNumericCap

def allot (G a C : ℕ) := 1+10*(G+a+C)
def tick (M : ℝ) (N : ℕ) := M / (2^16 * (N:ℝ))
def beginA (M : ℝ) := 1422/100000*M
def beginB (M h : ℝ) := h+222/100000*M
def side (start M : ℝ) (N i : ℕ) := start + (i:ℝ)*tick M N

theorem duration {N : ℕ} (hm : 0 < M) (hn : 0 < N) :
    0 < tick M N ∧ (N:ℝ)*tick M N = M / 2^16 ∧ (N:ℝ)*tick M N < M/10000 := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have he : (N:ℝ)*tick M N = M / 2^16 := by unfold tick; field_simp
  exact ⟨by unfold tick; positivity,he,by rw [he]; norm_num; linarith⟩

theorem both {N i : ℕ} (hm : 0 < M) (hn : 0 < N) (hi : i ≤ N) (h : ℝ) :
    0 < side (beginA M) M N i ∧ side (beginA M) M N i < M/40 ∧
    h < side (beginB M h) M N i ∧ side (beginB M h) M N i < h + M/400 := by
  obtain ⟨ht,_,he⟩ := duration hm hn
  have hp : 0 ≤ (i:ℝ)*tick M N := by positivity
  have hh := (mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ N by exact_mod_cast hi) ht.le).trans_lt he
  unfold side beginA beginB
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- After the guarded start, every letter has its full area on
the actual lapse. Slots are linearly ordered, including padding. -/
theorem letter {N i : ℕ} (hm : 0 < M) (hi : i < N) :
    let t := side (beginA M) M N i
    let d := tick M N
    0 < d ∧ t+d = side (beginA M) M N (i+1) ∧
    (∀ j : ℕ, i < j → t+d ≤ side (beginA M) M N j) ∧
    (∫ y in t..t+d, rate (A M) t d y * A M y) = 1 ∧
    ∀ y ∈ Icc t (t+d), ∀ a : ℝ, 0 ≤ a → a ≤ 2*π →
      0 ≤ rate (A M) t d y ∧ a * rate (A M) t d y ≤ 16*π/d := by
  intro t d
  have hn := Nat.zero_lt_of_lt hi
  have hd : 0 < d := (duration hm hn).1
  have he : t+d = side (beginA M) M N (i+1) := by
    unfold t d side
    push_cast
    ring
  have ht := (both hm hn hi.le 0).1
  have hu := (both hm hn (show i+1 ≤ N from hi) 0).2.1
  refine ⟨hd,he,?_,inside_pulse hm ht.le hd (he.trans_le hu.le)⟩
  intro j hj
  rw [he]
  exact add_le_add_right (mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show i+1 ≤ j from hj)) hd.le) _

theorem reserves (G a C : ℕ) (k : ℕ) (hk : k ≤ G) :
    0 < allot G a C ∧ k+a+C < allot G a C := by
  unfold allot
  omega

#print axioms duration
#print axioms both
#print axioms letter
#print axioms reserves
end SixBirdsBH.Closure.Approximate.ReceiverClock
