import SixBirdsBH.Replica.Gravitational.LaunchDecode
import SixBirdsBH.Replica.Gravitational.LaunchClocks

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Launch
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Replica.Gravitational.LogicalEmission NativePurityCone
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open Filter Set
open scoped Matrix Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {N : ℕ} {ε : ℝ}

open SixBirdsBH.Closure.NativeEvolution
variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {order : W ≃ Fin (n+1)}
    {B : Marks (n+1) → Type*} [∀ j, NormedAddCommGroup (B j)]
    [∀ j, InnerProductSpace ℂ (B j)]
variable {ε' : ℝ} {d : Design (n+1) ε'} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {r : Run d E} {s : Sectors r B}

namespace Spectrum
variable (p : Spectrum s)
variable {R : Type*} [Fintype R] [DecidableEq R]

/-- At every future time the successful unnormalized channel on
any reference is literally a positive scalar times the identity.
On failure the output is built by forgetting only the actual
radiation, preserving the reference and preparing the dummy. -/
theorem terminal (S : NativeSchedule order) (t : ℝ) (ht : d.T (n+1) ≤ t)
    (he : ε' < 1) (u : Basis W) (X : CMatrix (R × Basis W) (R × Basis W)) :
    let j := Fin.last (n+1)
    let ideal := flagProj 0 ⊗ₖ X
    let out := flagProj 0 ⊗ₖ p.success S t X + flagProj 1 ⊗ₖ p.failure S t u X
    0 < s.weight t j ∧
    ((s.weight t j:ℂ)⁻¹) • p.success S t X = X ∧
    (1/2 : ℝ)*traceNorm (out - ideal) ≤ ε'^2*traceNorm X := by
  intro j ideal out
  have hh : Run.At d j.val t := ⟨le_rfl,ht,fun h => False.elim (Nat.lt_irrefl _ h)⟩
  have hm := s.miss j t hh
  have hp : 0 < s.weight t j := by nlinarith [d.positive]
  have hu : s.weight t j ≤ 1 := (Finset.single_le_sum (f:=s.weight t)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans_eq (s.mass t)
  refine ⟨hp,?_,?_⟩
  · rw [p.succeeded,inv_smul_smul₀]
    exact_mod_cast hp.ne'
  · unfold out
    rw [p.succeeded,p.failed,Matrix.kronecker_smul,Matrix.kronecker_smul]
    exact (flagged_terminal_channel_half_diamond_bound _ _ hp.le hu hm (dummy u) X).2
end Spectrum

/-- Form estimate at the actual continuous bands. Here x is
the square root of the lead energy, y is the sector norm, and
v is the real interaction form. Only the single-lead field
Cauchy–Schwarz bound is required, at arbitrary occupations. -/
theorem positive (d : Design N ε) (a : ℝ) (ha : a^2 = d.form)
    (x y v : Fin N → ℝ)
    (hf : ∀ i, |v i| ≤ 2 * d.g i.val * a * x i * y i) :
    let E := fun i : Fin N => ((N - i.val:ℕ):ℝ)
    (∑ i, ((x i)^2 + E i * (y i)^2)) / 2 ≤
      ∑ i, ((x i)^2 + E i * (y i)^2 + v i) := by
  intro E
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : 1 ≤ E i := by
    dsimp [E]
    exact_mod_cast Nat.sub_pos_of_lt i.isLt
  have hl := (d.legal i.val).2.2 _ hi
  rw [← ha] at hl
  have hv := (neg_le_abs (v i)).trans (hf i)
  nlinarith [sq_nonneg (x i - 2*d.g i.val*a*y i),
    mul_le_mul_of_nonneg_right hl.le (sq_nonneg (y i))]

#print axioms Spectrum.terminal
#print axioms positive
end SixBirdsBH.Replica.Gravitational.Launch
