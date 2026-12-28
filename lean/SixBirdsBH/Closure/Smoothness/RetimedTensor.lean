import SixBirdsBH.Closure.Smoothness.RetimedProbes

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsBH.Singularity.MatchedSource SixBirdsBH.Singularity.MatchedSource.Sphere
open SixBirdsBH.Singularity.MatchedHistory SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
open scoped Topology
variable {W D M a c γ : ℝ} {T : Form} {N : ℕ}

/-- Group the paid stationary term and the relative variation in
one array, in units of κ T before the trace reversal. -/
theorem first_bill (hw : 0 < W) (hd : 0 ≤ D) (ha : 0 ≤ a)
    (hs : Tᵀ = T) (hq : quarterᵀ*T*quarter = T) (h : Base W D a T γ) :
    Bounds W (W+D) (angles γ W D) a T := by
  cases h with
  | advance γ k n p => exact spatial hw hd ha hs hq k n p
  | early k n p => exact gap hw hd ha hs hq k n p
  | paid γ k n p => exact homogeneous ha hw (mixed hw hd).1 hs hq k n p

theorem paid (hw : 0 < W) (hd : 0 ≤ D) (T : Fin (N+1) → Form) (u : Fin (N+1) → ℝ)
    (ha : 0 ≤ u 0) (hs : (T 0)ᵀ = T 0) (hq : quarterᵀ*T 0*quarter = T 0)
    (hb : Base W D (u 0) (T 0) γ)
    (h : ∀ i : Fin N, Relative W (W+D) (angles γ W D) (u i.succ) (T i.succ)) :
    ∀ i, Bounds W (W+D) (angles γ W D) (u i) (T i) := by
  intro i
  refine Fin.cases (first_bill hw hd ha hs hq hb) (fun j => ?_) i
  have hh := h j
  exact apparatus hw (by positivity) hh.nonneg hh.sym hh.k hh.n hh.p hh.angular hh.transverse

theorem late {κ : Type*} {l : Filter κ} {u : Fin N → κ → ℝ} {a : Fin N → ℝ}
    (hu : ∀ i, Tendsto (u i) l (𝓝 (a i))) (ha : ∑ i, a i < c/64) :
    ∀ᶠ m in l, ∑ i, u i m ≤ c/64 :=
  ((tendsto_finset_sum Finset.univ fun i _ => hu i).eventually (gt_mem_nhds ha)).mono
    fun _ h => le_of_lt h

theorem scalar_and_tensor {T : Fin N → Form} {u : Fin N → ℝ}
    (hw : 0 < W) (hd : 0 ≤ D)
    (h : ∀ i, Bounds W (W+D) (angles γ W D) (u i) (T i)) (j : Axis) :
    (∑ i, |j.read W D γ (T i)|) ≤ ∑ i, u i ∧
    Bounds W (W+D) (angles γ W D) (∑ i, u i)
      (rev nullMetric4D nullMetric4D (∑ i, T i)) :=
  ⟨Finset.sum_le_sum (fun i _ => j.norm hw hd (h i)),
    (Bounds.sum _ _ h Finset.univ).reverse⟩
end Source

#print axioms Source.first_bill
#print axioms Source.paid
#print axioms Source.late
#print axioms Source.scalar_and_tensor
end SixBirdsBH.Closure.Smoothness.NarrowStation
