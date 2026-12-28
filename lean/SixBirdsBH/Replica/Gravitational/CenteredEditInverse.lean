import SixBirdsBH.Replica.Gravitational.CenteredEditProduct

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

/-- Only need a bounded two-sided inverse, instantiated at a real
partition per level, never at an oscillating trace. -/
structure UnitAt (A B : Coupling D) (K : ℝ) : Prop where
  bound : ‖B‖ ≤ K
  left : B*A = 1
  right : A*B = 1

theorem flip (h : UnitAt A C K) (g : UnitAt B E K) :
    E-C = E * (-(B-A)) * C := by
  rw [neg_sub,mul_sub,sub_mul,mul_assoc,h.right,mul_one,g.left,one_mul]

def capPrice (K M : ℝ) := K + K*M*K

theorem Near.inverse (h : Near A A' M δ)
    (u : UnitAt A C K) (w : UnitAt A' C' K) (hg : 0 ≤ δ) :
    Near C C' (capPrice K M) δ := by
  have hk := (norm_nonneg _).trans u.bound
  have hm := h.nn
  have hu : K ≤ capPrice K M := le_add_of_nonneg_right (by positivity)
  refine ⟨u.bound.trans hu,w.bound.trans hu,?_⟩
  rw [flip w u]
  have hx : ‖-(A-A')‖ ≤ M*δ := by rw [norm_neg];exact h.change
  refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul u.bound hx (norm_nonneg _) hk)) w.bound (norm_nonneg _)
      (by positivity)).trans ?_)
  rw [show K*(M*δ)*K=K*M*K*δ by ring]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hk) hg

theorem Local.neg (h : Local A A' M δ) : Local (-A) (-A') M δ := by
  refine ⟨h.live.neg,h.ref.neg,?_⟩
  rw [show -A- -A' = -(A-A') by abel]
  exact h.change.neg

def inverseCost (K M : ℝ) :=
  let Z := capPrice K M
  Z + 2*(2*Z*M)*Z

theorem Stable.inverse (h : Stable A A' B B' M δ) (hg : 0 ≤ δ)
    (u : UnitAt A C K) (u' : UnitAt A' C' K)
    (w : UnitAt B E K) (w' : UnitAt B' E' K) :
    Stable C C' E E' (inverseCost K M) δ := by
  have ha := h.base.inverse u u' hg
  have hb := h.edit.inverse w w' hg
  have hz := ha.nn
  have hm := h.base.nn
  have hu : capPrice K M ≤ inverseCost K M := le_add_of_nonneg_right (by positivity)
  refine ⟨ha.weaken hg hu,hb.weaken hg hu,?_⟩
  rw [flip u w,flip u' w']
  exact ((h.shift.neg.left hb).right ha).weaken hg (le_add_of_nonneg_left hz)

#print axioms UnitAt
#print axioms flip
#print axioms capPrice
#print axioms Near.inverse
#print axioms Local.neg
#print axioms inverseCost
#print axioms Stable.inverse
end SixBirdsBH.Replica.Gravitational.CenteredEdit
