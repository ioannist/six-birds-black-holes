import SixBirdsBH.Replica.Gravitational.CenteredEditHeat

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


variable {A A' B B' C C' E E' : Coupling D}

theorem projection_le (D : ℕ) : ‖darkProj D‖ ≤ 1 := by
  rw [darkProj,Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  split <;> simp

theorem corner (D : ℕ) {z : ℂ} (hz : ‖z‖ ≤ M) (hg : 0 ≤ δ) :
    Stable 0 0 (z • darkProj D) (z • darkProj D) (2*M) δ := by
  have hm := (norm_nonneg _).trans hz
  have he : ‖z • darkProj D‖ ≤ 2*M := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (projection_le D)).trans (by linarith)
  refine ⟨Near.constant (by rw [norm_zero];positivity) hg,Near.constant he hg,?_⟩
  rw [sub_zero]
  refine Local.constant ⟨by positivity,fun Y => ?_⟩ hg
  rw [smul_mul_assoc,trace_smul,norm_smul]
  exact (mul_le_mul hz ((rank D).2 Y) (norm_nonneg _) hm).trans_eq (by ring)

theorem dark_diag (E : ListOf D) (f : ℝ → ℂ) :
    diagOf f (darkBohrEnergy E) = darkBohrCoupling (diagOf f E) + f 0 • darkProj D := by
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hi : i.val < 2 <;> simp [diagOf,darkBohrEnergy,darkBohrCoupling,darkProj,hi]
  simp [diagOf,darkBohrCoupling,darkProj,h]

theorem Window.dark {f : ℝ → ℂ} (hf : Window f U M)
    {E E' : ListOf D} (he : ∀ i, E i ∈ Icc 0 U) (hr : ∀ i, E' i ∈ Icc 0 U)
    (hu : 0 ≤ U) (hd : 0 < D) (hg : 0 ≤ δ) (hx : ‖E-E'‖ ≤ δ) :
    Stable (diagOf f E) (diagOf f E') (diagOf f (darkBohrEnergy E))
      (diagOf f (darkBohrEnergy E')) (66*M) δ := by
  have hh : Near (diagOf f E) (diagOf f E') M δ :=
    ⟨hf.diag he,hf.diag hr,hf.diff he hr hg (fun i =>
      (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (E-E') i).trans hx))⟩
  have h := (compress hh hd hg).add (corner D (hf.size 0 ⟨le_rfl,hu⟩) hg)
  rw [add_zero,add_zero,←dark_diag,←dark_diag,show 64*M+2*M=66*M by ring] at h
  exact h

#print axioms projection_le
#print axioms corner
#print axioms dark_diag
#print axioms Window.dark
end SixBirdsBH.Replica.Gravitational.CenteredEdit
