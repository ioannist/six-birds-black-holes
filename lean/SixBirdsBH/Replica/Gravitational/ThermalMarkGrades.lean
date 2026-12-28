import SixBirdsBH.Replica.Gravitational.ThermalWindowReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Orthogonal grades, including empty grades. All number bands here
are estimates on the actual space, never a truncation of the dynamics. -/
structure Grades (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  row : ℕ → Submodule ℂ H
  perp : ∀ {i j : ℕ} {x y : H}, i ≠ j → x ∈ row i → y ∈ row j → inner ℂ x y = 0

theorem squares (x : ℕ → H) (h : ∀ i j, i ≠ j → inner ℂ (x i) (x j) = 0) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, x i‖ ^ 2 = ∑ i ∈ Finset.range n, ‖x i‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    have ho : inner ℂ (∑ i ∈ Finset.range n, x i) (x n) = 0 := by
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i hi => h i n (Finset.mem_range.mp hi).ne
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho

namespace Grades
variable (g : Grades H) {x : H}

/-- Closed sum of grades 0 through D, used only on the source side. -/
def cap (D : ℕ) : Submodule ℂ H := ⨆ i : Fin (D+1), g.row i

theorem inside (h : n ≤ D) : g.row n ≤ g.cap D :=
  le_iSup_of_le (⟨n,Nat.lt_succ_iff.mpr h⟩ : Fin (D+1)) le_rfl

theorem more {d : ℕ} (h : d ≤ D) : g.cap d ≤ g.cap D :=
  iSup_le fun i => g.inside (Nat.le_trans (Nat.lt_succ_iff.mp i.isLt) h)

theorem split (hx : x ∈ g.cap D) :
    ∃ f : ℕ → H, (∀ i, f i ∈ g.row i) ∧ ∑ i ∈ Finset.range (D+1), f i = x := by
  let V : Submodule ℂ H :=
    { carrier := {u | ∃ f : ℕ → H, (∀ i, f i ∈ g.row i) ∧ ∑ i ∈ Finset.range (D+1), f i = u}
      add_mem' := by
        rintro _ _ ⟨f,hf,rfl⟩ ⟨q,hq,rfl⟩
        exact ⟨fun i => f i + q i,fun i => (g.row i).add_mem (hf i) (hq i),Finset.sum_add_distrib⟩
      zero_mem' := ⟨fun _ => 0,fun _ => Submodule.zero_mem _,by simp⟩
      smul_mem' := by
        rintro c _ ⟨f,hf,rfl⟩
        exact ⟨fun i => c • f i,fun i => (g.row i).smul_mem _ (hf i), (Finset.smul_sum ..).symm⟩ }
  have le : g.cap D ≤ V := by
    refine iSup_le fun i u hu => ?_
    refine ⟨fun k => if k = i.val then u else 0,fun k => ?_,?_⟩
    · dsimp only
      split
      · subst k; exact hu
      exact Submodule.zero_mem _
    simp [Finset.mem_range.mpr i.isLt]
  exact le hx

/-- An orthogonal direct sum costs a supremum, also on the top grade. -/
theorem bound (A : H →ₗ[ℂ] H) (hx : x ∈ g.cap D)
    (h : ∀ i ≤ D, ∀ u ∈ g.row i, A u ∈ g.row i ∧ ‖A u‖ ≤ δ * ‖u‖)
    (hp : 0 ≤ δ) : ‖A x‖ ≤ δ * ‖x‖ := by
  obtain ⟨f,hf,rfl⟩ := g.split hx
  let v (i : ℕ) := if i ≤ D then A (f i) else 0
  have hv : ∀ i, v i ∈ g.row i := by
    intro i
    dsimp [v]; split
    · exact (h i ‹_› _ (hf i)).1
    exact Submodule.zero_mem _
  have eq : A (∑ i ∈ Finset.range (D+1), f i) = ∑ i ∈ Finset.range (D+1), v i := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i hi => (if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).symm
  rw [eq]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [squares v (fun i j ne => g.perp ne (hv i) (hv j)), mul_pow,
    squares f (fun i j ne => g.perp ne (hf i) (hf j)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show v i = A (f i) from if_pos hi',← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h i hi' _ (hf i)).2 2
end Grades

#print axioms squares
#print axioms Grades.cap
#print axioms Grades.inside
#print axioms Grades.more
#print axioms Grades.split
#print axioms Grades.bound
end SixBirdsBH.Replica.Gravitational.ThermalMark
