import SixBirdsBH.Closure.Smoothness.HeldExchange

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.HeldDiary
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 750000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}

open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate

def PAP (f r : Word F) (n : ℕ) : CMatrix (Delivered F n) (Rails F n) :=
  fun y a => ∏ i, localEntry (f i) (r i) (a i) (y.1 i) (y.2 i)

def shift (F : Type) [Fintype F] := (-Complex.I) ^ Fintype.card (Option F)

theorem shift_price (F : Type) [Fintype F] : star (shift F) * shift F = 1 := by
  rw [shift,star_pow,← mul_pow]
  simp

omit [DecidableEq F] in
theorem assembled (f r : Word F) :
    D f r n = shift F • PAP f r n := by
  ext y a
  simp only [D,relabel,Finset.prod_mul_distrib,PAP,Matrix.smul_apply,smul_eq_mul,shift]
  rw [Finset.prod_const, Finset.card_univ, mul_comm]

open scoped Kronecker in
def actual (f r : Word F) (Y : CMatrix (R × Rails F n) (R × Rails F n)) :=
  let U := (1 : CMatrix R R) ⊗ₖ PAP f r n
  U * Y * Uᴴ

/-- The extra phase in D cancels only after retaining the full matrix.
No loss of cross terms between success and failure. -/
theorem equal (f r : Word F) (Y : CMatrix (R × Rails F n) (R × Rails F n)) :
    actual f r Y = send f r Y := by
  simp only [actual,send,assembled,Matrix.kronecker_smul,Matrix.conjTranspose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,shift_price,one_smul]

theorem complete (f r : Word F) : (PAP f r n)ᴴ * PAP f r n = 1 := by
  have hh := isometry (n:=n) f r
  rwa [assembled,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,shift_price,one_smul] at hh

theorem consistent (f r : Word F) (h : n ≤ m) :
    PAP f r m * basisEncoding (OccupiedOverlap.raw h) =
      basisEncoding (OccupiedOverlap.retained h) * PAP f r n := by
  have hh := OccupiedOverlap.consistent h f r
  rw [assembled,assembled,Matrix.smul_mul,Matrix.mul_smul] at hh
  have hi := congrArg (fun X => star (shift F) • X) hh
  simpa only [smul_smul,shift_price,one_smul] using hi

#print axioms shift_price
#print axioms assembled
#print axioms equal
#print axioms complete
#print axioms consistent
end SixBirdsBH.Closure.Smoothness.HeldDiary
