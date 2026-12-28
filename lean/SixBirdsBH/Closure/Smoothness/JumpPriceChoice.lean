import SixBirdsBH.Closure.Smoothness.JumpWeighted
import SixBirdsBH.Closure.Smoothness.GuardedNormal

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.GuardedJump
open Filter Set Real
open scoped Topology BigOperators
set_option maxHeartbeats 1300000
variable {x y t z p e u : ℝ}

open ProtectedReader
variable {C : Type} [Fintype C] {k : ℝ}

theorem distant (m : ℕ) {α : Type*} {l : Filter α} {δ : α → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ i in l, (m:ℝ)*δ i ≤ (1/1025:ℝ)^2 ∧ cost m (δ i) ≤ s := by
  have he : Tendsto (fun i => (m:ℝ)*δ i) l (𝓝 0) := by
    simpa using hδ.const_mul (m:ℝ)
  have hc : Tendsto (fun i => cost m (δ i)) l (𝓝 0) := by
    simpa [cost] using he.sqrt.add (he.div_const 2)
  exact (he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < (1/1025:ℝ)^2))).and
    (hc.eventually (ge_mem_nhds hs))

/-- The full catalogue half-price d and the last-write half-price a
may contain common charges. Neither comparison is made to pay the
other's price. Fixing E only restricts the choice of the distant end. -/
theorem installation (C : Type) [Fintype C] (hk : 1 ≤ k) :
    ∃ r : ℝ, 0 < r ∧ ∀ d a E : ℝ, 0 ≤ E → 0 ≤ a →
      d ≤ r → a ≤ r → a*log (2+E) ≤ r →
      ∃ s : ℝ, 0 < s ∧ ∀ l : ℝ, l ≤ s →
      ∀ (f : C → Flag) (A : C → Block) (B : C → Bool → Block),
      (∑ i, (f i).p) = 1 →
      (∀ i, Prices (A i) (f i).before (2*(d+l)) (2*(a+l)) k (E+1)) →
      (∀ i j, Prices (B i j) (f i).after (2*(d+l)) (2*(a+l)) k (E+1)) →
      3/4 < drop Block.vn A B ∧ 3/4 < drop Block.re A B := by
  obtain ⟨r,hr,h⟩ := jumps C hk
  refine ⟨r/8,by positivity,?_⟩
  intro d a E he ha hd ha' hp
  have hl : 0 < log (2+(E+1)) := log_pos (by linarith)
  have hu : log (2+(E+1)) ≤ 2*log (2+E) := by
    have hh := log_le_log (by linarith : 0 < 2+(E+1))
      (show 2+(E+1) ≤ (2+E)^2 by nlinarith)
    simpa using hh
  refine ⟨min (r/8) (r/8 / log (2+(E+1))),lt_min (by positivity) (by positivity),?_⟩
  intro l hs f A B hf hA hB
  have hv := (le_min_iff.mp hs).1
  have hw := (le_div_iff₀ hl).mp (le_min_iff.mp hs).2
  exact h f A B _ _ _ hf hA hB (by linarith) (by linarith)
    (by linarith [mul_le_mul_of_nonneg_left hu ha])

#print axioms distant
#print axioms installation
end SixBirdsBH.Closure.Smoothness.GuardedJump
