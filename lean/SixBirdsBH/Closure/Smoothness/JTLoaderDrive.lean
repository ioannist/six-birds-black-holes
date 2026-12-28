import SixBirdsBH.Closure.Smoothness.JTCoherentLoad

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.JTCollector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn HeldDiary
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

namespace Loader
open Complex
/-- Each column evolves by the *symmetric* creation/annihilation
Hamiltonian including its actual pulse. This is the same amplitude
at two adjacent entries, with no division by the sin or cos. -/
theorem driven {S : ℝ → ℝ} {g : ℝ} {s : ℝ}
    (h : HasDerivAt S g s) (a b : ℕ) :
    HasDerivAt (fun t => started (S t) a b)
      (-Complex.I * g *
        (edge a b * started (S s) (a+1) (b-1) +
          edge b a * started (S s) (a-1) (b+1))) s := by
  have hh := ((((solves (S s) a b).comp s h).ofReal_comp).const_mul (phase b))
  have hi : phase b * (edge a b : ℂ) = -Complex.I * edge a b * phase (b-1) := by
    cases b with
    | zero => simp [edge]
    | succ b => simp only [phase,pow_succ,Nat.succ_sub_one]; ring
  have hj : -Complex.I * phase (b+1) = -phase b := by
    rw [phase,phase,pow_succ]
    linear_combination ((-Complex.I) ^ b) * Complex.I_mul_I
  convert hh using 1
  simp only [left,right,started,ofReal_mul,ofReal_sub]
  linear_combination
    - ((g:ℂ) * (amp (S s) (a+1) (b-1) : ℂ)) * hi +
      ((g:ℂ)*edge b a*(amp (S s) (a-1) (b+1):ℂ)) * hj

theorem norm_one (s : ℝ) (n : ℕ) :
    ∑ b ∈ Finset.range (n+1), (amp s (n-b) b)^2 = 1 := by
  have he := add_pow (Real.sin s ^ 2) (Real.cos s ^ 2) n
  rw [Real.sin_sq_add_cos_sq,one_pow] at he
  refine Eq.trans ?_ he.symm
  apply Finset.sum_congr rfl
  intro b hb
  have h : b ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
  simp only [amp,bin,Nat.sub_add_cancel h,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  rw [Nat.mul_comm (n-b) 2,Nat.mul_comm b 2]
  ring

/-- The area and support suffice also when the control has many
subpulses. n at the cutoff still gives a single output with phase one. -/
theorem column {S : ℝ → ℝ} {x y : ℝ} (h₀ : S x = 0) (h₁ : S y = Real.pi / 2)
    (n L : ℕ) (hn : n ≤ L) (b : ℕ) (hb : b ≤ n) :
    started (S x) (n-b) b = (if b = 0 then 1 else 0) ∧
    Complex.I^b * started (S y) (n-b) b = (if b = n then 1 else 0) ∧
    (edge b (n-b) ≠ 0 → b+1 ≤ L) := by
  rw [h₀,h₁]
  obtain ⟨hl,hr⟩ := endpoints (n-b) b
  rw [hr,hl]
  refine ⟨rfl,?_,fun h => ((supported L (n-b) b (by omega)).2 h).2⟩
  split_ifs <;> first | rfl | omega
end Loader

#print axioms Loader.driven
#print axioms Loader.norm_one
#print axioms Loader.column
end SixBirdsBH.Closure.Smoothness.JTCollector
