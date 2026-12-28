import SixBirdsBH.Closure.Smoothness.RetimedInstalled
import SixBirdsBH.Closure.Smoothness.RetimedHold

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsQGGR SixBirdsBH.Evaporation WholeRadiationChart
open TaggedRadiationContact OccupiedContact
open scoped Matrix.Norms.Operator
set_option synthInstance.maxSize 1500
variable {R I J : Type} [Fintype R] [DecidableEq R] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]

def argument (θ : ℝ) : ℂ := -(θ:ℂ) * Complex.I

def during (D : Square J) (θ : ℝ) := NormedSpace.exp (argument θ • D)

theorem any_angle (D : Square J) (h : Dᴴ = D) (θ : ℝ) :
    (during D θ)ᴴ * during D θ = 1 := by
  have hh : argument θ • D ∈ skewAdjoint (Matrix J J ℂ) := by
    rw [skewAdjoint.mem_iff]
    change (argument θ • D)ᴴ = _
    rw [Matrix.conjTranspose_smul,h,show star (argument θ) = -argument θ by
      simp [argument],neg_smul]
  exact (Unitary.mem_iff.mp (NormedSpace.exp_mem_unitary_of_mem_skewAdjoint hh)).1

theorem turning (D : Square J) (v w : J → ℂ) (h : D *ᵥ v = w)
    (k : D *ᵥ w = v) (θ : ℝ) :
    during D θ *ᵥ v = (Real.cos θ : ℂ) • v + (-(Real.sin θ : ℂ)*Complex.I) • w := by
  have hp := eigen (argument θ • D) (v+w) (argument θ)
    (by rw [Matrix.smul_mulVec,Matrix.mulVec_add,h,k,add_comm])
  have hm := eigen (argument θ • D) (v-w) (-argument θ)
    (by rw [Matrix.smul_mulVec,Matrix.mulVec_sub,h,k,neg_smul,← smul_neg,neg_sub])
  rw [Matrix.mulVec_add,show Complex.exp (argument θ) =
    (Real.cos θ : ℂ)-(Real.sin θ : ℂ)*Complex.I by
      rw [argument,Complex.exp_mul_I]
      simp [sub_eq_add_neg]] at hp
  rw [Matrix.mulVec_sub,show Complex.exp (-argument θ) =
    (Real.cos θ : ℂ)+(Real.sin θ : ℂ)*Complex.I by
      rw [show -argument θ = (θ:ℂ)*Complex.I by unfold argument; ring,Complex.exp_mul_I]
      simp] at hm
  funext i
  have a := congrFun hp i
  have b := congrFun hm i
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at a b
  simp only [during,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination a / 2 + b / 2

variable (L B : Frame I J)

def moving (θ : ℝ) : Frame I J where
  V := during (TaggedRadiationContact.drive L B) θ * L.V
  iso := by
    rw [IsEncoding,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc
      (during _ _)ᴴ,any_angle _ (selfAdj L B),Matrix.one_mul]
    exact L.iso

theorem rotate (h : L.Vᴴ * B.V = 0) (θ : ℝ) :
    (moving L B θ).V = (Real.cos θ : ℂ) • L.V + (-(Real.sin θ : ℂ)*Complex.I) • B.V := by
  have hh : TaggedRadiationContact.drive L B * B.V = L.V := by
    rw [show TaggedRadiationContact.drive L B = TaggedRadiationContact.drive B L by
      unfold TaggedRadiationContact.drive; rw [add_comm]]
    exact turn B L (backwards L B h)
  ext a i
  have he := turning (TaggedRadiationContact.drive L B) (L.V *ᵥ ket i) (B.V *ᵥ ket i)
    (by rw [Matrix.mulVec_mulVec,turn L B h]) (by rw [Matrix.mulVec_mulVec,hh]) θ
  rw [Matrix.mulVec_mulVec,ket,Matrix.mulVec_single_one,Matrix.mulVec_single_one,
    Matrix.mulVec_single_one] at he
  exact congrFun he a

/-- The compensated exchange has zero generator expectation on every
    extension of its actual initial code, at every intermediate angle. -/
theorem zero_drive (h : L.Vᴴ * B.V = 0) (θ : ℝ) :
    (moving L B θ).Vᴴ * TaggedRadiationContact.drive L B * (moving L B θ).V = 0 := by
  let D := TaggedRadiationContact.drive L B
  let U := during D θ
  have hc : D * U = U * D := ((Commute.refl D).smul_right (argument θ)).exp_right.eq
  have hu : Uᴴ * U = 1 := any_angle _ (selfAdj L B) θ
  change (U * L.V)ᴴ * D * (U * L.V) = _
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc D,hc,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul]
  exact (congrArg (L.Vᴴ * ·) (turn L B h)).trans h
end Source

#print axioms Source.any_angle
#print axioms Source.turning
#print axioms Source.moving
#print axioms Source.rotate
#print axioms Source.zero_drive
end SixBirdsBH.Closure.Smoothness.NarrowStation
