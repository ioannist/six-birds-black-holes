import SixBirdsBH.Replica.Gravitational.ControlledMMModes
import SixBirdsBH.Replica.Gravitational.ControlledMMEmptySector

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ControlledMM
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Closure.NativeEvolution
open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1500000
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

variable {X Y : CMatrix L I} (f : Pair X Y)

theorem selfadjoint (H : CMatrix L L) (hh : Hᴴ = H) (κ : ℝ) :
    (drive X Y H κ)ᴴ = drive X Y H κ := by
  have hp : (P X Y)ᴴ = P X Y := by simp [P]
  have hk : (K X Y κ)ᴴ = K X Y κ := by
    have h : star (Complex.I * (κ:ℂ)) = -(Complex.I*κ) := by simp
    rw [K,Matrix.conjTranspose_smul,Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose,h,neg_smul,← smul_neg,neg_sub]
  rw [drive,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul,hp,hh,hk,← Matrix.mul_assoc]
  abel

namespace Pair
include f
theorem switch (H : CMatrix L L) (κ : ℝ) :
    Xᴴ * (drive X Y H κ * X) = -(Xᴴ * (H*X)) ∧
    Yᴴ * (drive X Y H κ * Y) = -(Yᴴ * (H*Y)) := by
  obtain ⟨hl,hr⟩ := f.both H κ
  rw [Matrix.add_mul] at hl hr
  have hx := congrArg (fun A => Xᴴ * A) hl
  have hy := congrArg (fun A => Yᴴ * A) hr
  simp only [Matrix.mul_add, Matrix.mul_smul, f.sep, f.swap.sep, smul_zero] at hx hy
  exact ⟨eq_neg_of_add_eq_zero_right hx,eq_neg_of_add_eq_zero_right hy⟩
end Pair

theorem work (U : CMatrix I I) (hu : Uᴴ*U = 1) (κ : ℝ) :
    let T := photon I * U
    let B := drive (inlet I) T (free I) κ
    (inlet I)ᴴ * (B * inlet I) = 0 ∧
    Tᴴ * (B * T) = -((2:ℂ) • (1 : CMatrix I I)) := by
  intro T B
  have hg : (photon I)ᴴ * (free I * photon I) = (2:ℂ) • (1 : CMatrix I I) := by
    rw [packet,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
      (active I).right,(spare_right I).sep,smul_zero,add_zero]
  have he : Tᴴ * (free I * T) = (2:ℂ) • (1 : CMatrix I I) := by
    unfold T
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (free I),
      ← Matrix.mul_assoc (photon I)ᴴ,hg,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,hu]
  obtain ⟨h₁,h₂⟩ := ((active I).programmed hu).switch (free I) κ
  exact ⟨by simpa only [vacuum,Matrix.mul_zero,neg_zero] using h₁,
    h₂.trans (congrArg Neg.neg he)⟩

#print axioms selfadjoint
#print axioms Pair.switch
#print axioms work
end SixBirdsBH.Replica.Gravitational.ControlledMM
