import SixBirdsBH.Closure.Smoothness.JumpNormalize

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.GuardedJump
open Filter Set Real
open scoped Topology BigOperators
set_option maxHeartbeats 1300000
variable {x y t z p e u : ℝ}

variable {C : Type} [Fintype C]

theorem bose_cost (h : 0 < x) :
    boson x = log (1+x) + x*log ((1+x)/x) := by
  rw [log_div (by positivity) h.ne',boson,negMulLog,negMulLog]
  ring

/-- Fixed temperature in every nonzero block. The input on the last
line is the Fock Gibbs variational inequality for the actual number
expectation in that block. It is not a bound on conditional number. -/
theorem zero_clock (m : ℕ) (b : C → Block) (N : C → ℝ) (hx : 0 < x)
    (h : (∑ i, (b i).wt) = 1) (hn : (∑ i, N i) ≤ (m:ℝ)*x)
    (hg : ∀ i, (b i).vn ≤ (b i).wt*m*log (1+x) + N i*log ((1+x)/x)) :
    0 ≤ (∑ i, (b i).re) ∧ (∑ i, (b i).re) ≤ (∑ i, (b i).vn) ∧
    (∑ i, (b i).vn) ≤ (m:ℝ)*boson x := by
  have hp := Real.log_nonneg ((le_div_iff₀ hx).mpr (by linarith) : (1:ℝ) ≤ (1+x)/x)
  have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hg i)
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,h,one_mul] at he
  refine ⟨Finset.sum_nonneg (fun i _ => (b i).clipped.1.trans (b i).clipped.2),
    Finset.sum_le_sum (fun i _ => (b i).smaller),?_⟩
  rw [bose_cost hx]
  linarith [mul_le_mul_of_nonneg_right hn hp]

theorem zero_limit {α : Type*} {l : Filter α} {δ : α → ℝ}
    (m : ℕ) (h : Tendsto δ l (𝓝 0)) {S T : α → ℝ}
    (hb : ∀ᶠ i in l, 0 ≤ T i ∧ T i ≤ S i ∧ S i ≤ (m:ℝ)*boson (δ i)) :
    Tendsto S l (𝓝 0) ∧ Tendsto T l (𝓝 0) :=
  ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ready m h)
    (hb.mono fun _ h => h.1.trans h.2.1) (hb.mono fun _ h => h.2.2),
   tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ready m h)
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2.1.trans h.2.2)⟩

#print axioms bose_cost
#print axioms zero_clock
#print axioms zero_limit
end SixBirdsBH.Closure.Smoothness.GuardedJump
