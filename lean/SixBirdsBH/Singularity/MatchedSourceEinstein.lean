import SixBirdsBH.Singularity.MatchedSourceOverlap

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

variable {g j : Form} {κ : ℝ}
def rev (g j T : Form) := T - ((j*T).trace/2) • g
def lag (j K : Form) (p : ℝ) := (j*K).trace/2-p
def material (g j K : Form) (p : ℝ) := K - lag j K p • g
def remainder (g j R T : Form) (κ : ℝ) := R - rev g j (κ • T)
def support (g j R T : Form) (κ p : ℝ) :=
  κ⁻¹ • material g j (kinetic g (remainder g j R T κ) p) p

theorem four (hi : j*g = 1) : (j*g).trace = 4 := by
  rw [hi,Matrix.trace_one]; norm_num

theorem rev_rev (hi : j*g = 1) (T : Form) : rev g j (rev g j T) = T := by
  simp only [rev,Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,
    smul_eq_mul,four hi]
  module

theorem returns (hi : j*g = 1) (A : Form) (p : ℝ) :
    material g j (kinetic g A p) p = rev g j A := by
  simp only [material,kinetic,lag,rev,Matrix.mul_add,Matrix.mul_smul,Matrix.trace_add,
    Matrix.trace_smul,smul_eq_mul,four hi]
  module

theorem rev_sub (X Y : Form) : rev g j (X-Y) = rev g j X - rev g j Y := by
  simp only [rev,Matrix.mul_sub,Matrix.trace_sub]
  module

/-- All κ factors in AL.3 are retained. The known source occurs once.
The result holds for the actual glued potential in any chart. -/
theorem pointwise (hi : j*g = 1) (R T : Form) (p : ℝ) (hk : κ ≠ 0) :
    rev g j R = κ • (T + support g j R T κ p) := by
  rw [support,returns hi,remainder,rev_sub,rev_rev hi,smul_add,smul_inv_smul₀ hk]
  abel

theorem fixed_labels (J U D : Form) (hu : U*J = 1) :
    Jᵀ * (Uᵀ*D*U) * J = D := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,hu,Matrix.mul_one,
    ← Matrix.mul_assoc,← Matrix.transpose_mul,hu,Matrix.transpose_one,Matrix.one_mul]

#print axioms four
#print axioms rev_rev
#print axioms returns
#print axioms rev_sub
#print axioms pointwise
#print axioms fixed_labels
end SixBirdsBH.Singularity.MatchedSource
