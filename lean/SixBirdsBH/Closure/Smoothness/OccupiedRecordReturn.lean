import SixBirdsBH.Closure.Smoothness.OccupiedBank

/-! Local return after the occupied completion and native exchange.
The full comparison, including the actual raw remainder, has the same
trace price. Even the reduced flavor output recovers all on-code blocks. -/
noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Closure.Smoothness.OccupiedRecordReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedSlots OccupiedBank ProtectedRecovery FourDReadouts CompletedFlaggedBell
open NormalRecordPrices
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 2600000

variable {F R C : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype C] {n : ℕ} (f r : Word F)

def send (Y : CMatrix (R × Rails F n) (R × Rails F n)) :=
  let W := (1 : CMatrix R R) ⊗ₖ D f r n
  W * Y * Wᴴ

def attach (n : ℕ) (X : CMatrix (R × Word F) (R × Word F)) :=
  let W := lift R (clean (n:=n) r)
  W * X * Wᴴ

def read (Z : CMatrix (R × Delivered F n) (R × Delivered F n)) :=
  partialTraceRight (relocate (Equiv.prodAssoc R (Word F) (Remainders F n)).symm Z)

theorem ideal (X : CMatrix (R × Word F) (R × Word F)) :
    let E := lift R (occupy (F:=F) (n:=n))
    send f r (E * X * Eᴴ) = attach r n X := by
  let W := (1 : CMatrix R R) ⊗ₖ D f r n
  let B := lift R (clean (n:=n) r)
  let A := lift R (occupy (F:=F) (n:=n))
  have h : W * A = common F • B := by
    unfold W A B lift
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,code,Matrix.kronecker_smul]
  have hc : common F * star (common F) = 1 := by
    rw [mul_comm]
    have hh := unit (occupy (n:=n) f)
    rwa [fixed_phase] at hh
  change W * (A * X * Aᴴ) * Wᴴ = B * X * Bᴴ
  have he : W * (A * X * Aᴴ) * Wᴴ = (W*A) * X * (W*A)ᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [he,h,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,hc,one_smul]

theorem logical (X : CMatrix (R × Word F) (R × Word F)) : read (attach r n X) = X := by
  ext ⟨s,a⟩ ⟨t,b⟩
  simp only [read,partialTraceRight]
  rw [Finset.sum_eq_single (blank (n:=n) r)]
  · simp [attach,lift,clean,relocate,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply,Fintype.sum_prod_type,basisEncoding,
      mul_ite,ite_mul,apply_ite (starRingEnd ℂ)]
  · intro j _ hj
    simp [attach,lift,clean,relocate,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply,basisEncoding,hj]
  · simp

theorem keep (Y : CMatrix (R × Rails F n) (R × Rails F n)) :
    partialTraceProtected (send f r Y) = partialTraceProtected Y :=
  (fourD_protected_isometric_retrieval_with_refs _ (isometry f r) Y Y Y).2.2.2.1

theorem same (Y Z : CMatrix (R × Rails F n) (R × Rails F n)) :
    traceNorm (send f r Y - send f r Z) = traceNorm (Y-Z) := by
  have h := (fourD_protected_isometric_retrieval_with_refs _ (isometry f r) Y Z Y).2.2.1
  simpa only [send,Matrix.mul_sub,Matrix.sub_mul] using h

theorem ignore_waste (Y Z : CMatrix (R × Delivered F n) (R × Delivered F n)) :
    traceNorm (read Y - read Z) ≤ traceNorm (Y-Z) := by
  apply le_trans _ (partial_traceNorm_le (Equiv.prodAssoc R (Word F) (Remainders F n)).symm (Y-Z))
  apply le_of_eq
  congr 1
  ext i j
  simp [read,partialTraceRight,relocate,Finset.sum_sub_distrib]

theorem records (X : CQ C (R × Word F)) (Y : CQ C (R × Rails F n)) (e : ℝ)
    (h : halfDistance Y (fun j => lift R (occupy (F:=F) (n:=n)) * X j * (lift R (occupy (F:=F) (n:=n)))ᴴ) ≤ e) :
    (∀ j, read (attach r n (X j)) = X j) ∧
    (∀ j, partialTraceProtected (send f r (Y j)) = partialTraceProtected (Y j)) ∧
    halfDistance (fun j => send f r (Y j)) (fun j => attach r n (X j)) ≤ e ∧
    halfDistance (fun j => read (send f r (Y j))) X ≤ e := by
  have ht : halfDistance (fun j => send f r (Y j)) (fun j => attach r n (X j)) ≤ e := by
    simpa only [halfDistance,← ideal f r,same] using h
  refine ⟨fun j => logical r _,fun j => keep f r _,ht,?_⟩
  apply le_trans _ ht
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
  exact Finset.sum_le_sum fun j _ => by
    simpa only [logical] using ignore_waste (send f r (Y j)) (attach r n (X j))

#print axioms ideal
#print axioms logical
#print axioms keep
#print axioms same
#print axioms ignore_waste
#print axioms records
