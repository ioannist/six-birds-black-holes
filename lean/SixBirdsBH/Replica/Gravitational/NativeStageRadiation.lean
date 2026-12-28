import SixBirdsBH.Replica.Gravitational.NativeEmissionReturn

/-! No common dimension for the polarization at successive cuts. The sector
label is retained in the radiation. Unoccupied sectors carry no normalization
bill. The common stage probability at the terminal mark also pays the flag. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.NativePurityCone
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Replica.Gravitational.LogicalEmission
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open scoped Matrix Kronecker

variable {N : ℕ} {B P : Marks N → Type*}
    [∀ j, Fintype (B j)] [∀ j, Fintype (P j)]

def radiation (p : Marks N → ℝ) (φ : ∀ j, B j → ℂ) (σ : ∀ j, Density (P j)) :=
  Matrix.blockDiagonal' (fun j => (p j : ℂ) •
    (Matrix.vecMulVec (φ j) (star (φ j)) ⊗ₖ (σ j).matrix))

theorem radiation_purity (p : Marks N → ℝ) (φ : ∀ j, B j → ℂ) (σ : ∀ j, Density (P j))
    (hφ : ∀ j, p j ≠ 0 → ∑ b, star (φ j b) * φ j b = 1) :
    (Matrix.trace (radiation p φ σ * radiation p φ σ)).re =
      ∑ j, (p j)^2 * purity (σ j) := by
  unfold radiation
  rw [← Matrix.blockDiagonal'_mul]
  have ht (M : ∀ j, Matrix (B j × P j) (B j × P j) ℂ) :
      Matrix.trace (Matrix.blockDiagonal' M) = ∑ j, Matrix.trace (M j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sigma, Matrix.blockDiagonal'_apply_eq]
  rw [ht, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : p j = 0
  · simp [hj]
  have hv : star (φ j) ⬝ᵥ φ j = 1 := hφ j hj
  rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul,
    Matrix.vecMulVec_mul_vecMulVec, hv, one_smul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_kronecker, Matrix.trace_vecMulVec, dotProduct_comm, hv, one_mul]
  simp [smul_eq_mul, purity, pow_two, mul_assoc]

variable {Ω W : Type*} [Fintype Ω] [Fintype W] [DecidableEq W] {n : ℕ}

/-- The output uses the actual reduced states on the successively enlarged
radiation sets. No averaging of the input matrices is performed. -/
def cutState (order : W ≃ Fin (n+1)) {L : ℕ} {depth : Fin n → ℕ}
    (x : NativeHistory order L depth) (ρ : Density (Basis W)) (k : Marks (n+1)) :
    Density (Basis (Radiation order k.val)) :=
  ((nativePrefixDensity order x k.val ρ).reindex
    (cutBasisEquiv (physicalCut order k.val))).marginalRight

theorem raw_return (r : ℕ) (order : W ≃ Fin (n+1)) {L : Ω → ℕ}
    {depth : Ω → Fin n → ℕ} (x : ∀ w, NativeHistory order (L w) (depth w))
    (ρ : Ω → Density (Basis W)) (hρ : ∀ w, Native (ρ w).matrix) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
    ∀ (B : Marks (n+1) → Type) [∀ j, Fintype (B j)]
      (p : Marks (n+1) → Marks (n+1) → ℝ) (φ : Marks (n+1) → ∀ j, B j → ℂ),
      (∀ k j, 0 ≤ p k j) → (∀ k, (∑ j, p k j) = 1) → (∀ k, 1 - p k k ≤ ε^2) →
      (∀ k j, p k j ≠ 0 → ∑ b, star (φ k j b) * φ k j b = 1) →
      ∀ μ : Ω → ℝ,
      let σ := fun w => cutState order (x w) (ρ w)
      let M := fun w k => radiation (p k) (φ k) (σ w)
      Agreement r μ (fun w k => purity (σ w k))
        (fun w k => (Matrix.trace (M w k * M w k)).re) := by
  obtain ⟨δ,hd,h⟩ := native_return r order x ρ hρ
  obtain ⟨ε,he,he1,hgap⟩ := admissible_accuracy hd
  refine ⟨ε,he,he1,?_⟩
  intro B _ p φ hp hs hm hφ μ σ M
  have heq : (fun w k => (Matrix.trace (M w k * M w k)).re) =
      stagePurity (fun _ k => p k) (fun w k => purity (σ w k)) :=
    funext fun w => funext fun k => radiation_purity (p k) (φ k) (σ w) (hφ k)
  rw [heq]
  exact (h.2 ε he he1 hgap (fun _ => p) (fun _ => hp) (fun _ => hs) (fun _ => hm)).2 μ

theorem terminal_flag {I R K : Type*} [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] [Fintype K] [DecidableEq K]
    (p : Marks N → Marks N → ℝ) {ε : ℝ} (hp : ∀ k j, 0 ≤ p k j)
    (hs : ∀ k, (∑ j, p k j) = 1) (hm : ∀ k, 1 - p k k ≤ ε^2)
    (F : KrausFamily I I K) (X : Matrix (R × I) (R × I) ℂ) :
    let a := p (Fin.last N) (Fin.last N)
    let ideal := flagProj 0 ⊗ₖ X
    let out := (a : ℂ) • ideal + ((1-a : ℝ) : ℂ) •
      (flagProj 1 ⊗ₖ krausMap (F.withReference R).op X)
    (1/2 : ℝ) * traceNorm (out - ideal) ≤ ε^2 * traceNorm X := by
  let k := Fin.last N
  have h1 : p k k ≤ 1 := (Finset.single_le_sum (f:=p k)
    (fun j _ => hp k j) (Finset.mem_univ k)).trans_eq (hs k)
  exact (flagged_terminal_channel_half_diamond_bound (p k k) ε (hp k k) h1 (hm k) F X).2

#print axioms radiation_purity
#print axioms raw_return
#print axioms terminal_flag
end SixBirdsBH.Replica.Gravitational.NativePurityCone
