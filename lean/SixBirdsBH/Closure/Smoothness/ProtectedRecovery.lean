import SixBirdsBH.Closure.Smoothness.ProtectedSlots
import SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate

/-! Complete the inverse on the manufactured output, including states
outside the one-excitation subspace. The auxiliary syndrome is absorbed
locally. No operation on the reference or train complement is used. -/
noncomputable section
open scoped Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Closure.Smoothness.ProtectedRecovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open FourDReadouts ProtectedSlots
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000

variable {I O R : Type}

def reset (f : I → O) (u : I) (y : O) : I × Option O := by
  classical
  exact if h : ∃ i, f i = y then (h.choose,none) else (u,some y)

theorem valid (f : I → O) (hf : Function.Injective f) (u i : I) :
    reset f u (f i) = (i,none) := by
  classical
  have h : ∃ j, f j = f i := ⟨i,rfl⟩
  rw [reset, dif_pos h, hf h.choose_spec]

theorem reset_injective (f : I → O) (u : I) : Function.Injective (reset f u) := by
  let g : I × Option O → O := fun p => p.2.getD (f p.1)
  have he : Function.LeftInverse g (reset f u) := by
    intro y
    unfold reset
    split
    · rename_i h
      exact h.choose_spec
    · rfl
  exact he.injective

variable [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R]

def lift (R : Type) [DecidableEq R] (f : I → O) :=
  (1 : CMatrix R R) ⊗ₖ basisEncoding f

def recover (f : I → O) (u : I) (Y : CMatrix (R × O) (R × O)) :=
  let U := lift R (reset f u)
  partialTraceRight (relocate (Equiv.prodAssoc R I (Option O)).symm (U * Y * Uᴴ))

theorem difference (f : I → O) (u : I) (X Y : CMatrix (R × O) (R × O)) :
    traceNorm (recover f u X - recover f u Y) ≤ traceNorm (X - Y) := by
  let U := lift R (reset f u)
  let a := (Equiv.prodAssoc R I (Option O)).symm
  have hi := fourD_protected_isometric_retrieval_with_refs (basisEncoding (reset f u))
    (basisEncoding_isometry _ (reset_injective f u)) X Y X
  have ht := partial_traceNorm_le a (U * (X-Y) * Uᴴ)
  have he : traceNorm (U * (X-Y) * Uᴴ) = traceNorm (X-Y) := hi.2.2.1
  apply le_trans _ (ht.trans_eq he)
  apply le_of_eq
  congr 1
  ext i j
  simp [recover,U,a,Matrix.mul_sub,Matrix.sub_mul,partialTraceRight,relocate,
    Finset.sum_sub_distrib]

theorem product (f : I → O) (hf : Function.Injective f) (u : I) :
    lift R (reset f u) * lift R f = lift R (fun x : I => (x,(none : Option O))) := by
  have he : basisEncoding (reset f u) * basisEncoding f =
      basisEncoding (fun x : I => (x,(none : Option O))) := by
    ext y x
    rw [mul_basisEncoding]
    simp only [basisEncoding, valid f hf]
  rw [lift,lift,lift,← Matrix.mul_kronecker_mul,Matrix.one_mul,he]

theorem exact_recovery (f : I → O) (hf : Function.Injective f) (u : I)
    (X : CMatrix (R × I) (R × I)) :
    recover f u (lift R f * X * (lift R f)ᴴ) = X := by
  let A := lift R (reset f u)
  let B := lift R f
  let C := lift R (fun x : I => (x,(none : Option O)))
  have he : A * (B * X * Bᴴ) * Aᴴ = C * X * Cᴴ := by
    have hc : A * B = C := product f hf u
    rw [← hc, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  unfold recover
  dsimp only
  rw [he]
  ext ⟨r,i⟩ ⟨s,j⟩
  simp [partialTraceRight, relocate, C, lift, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, basisEncoding,
    mul_ite, ite_mul, apply_ite (starRingEnd ℂ)]

/-- Every visible record separately, with the original unnormalized
weight. The input X may contain both quantum and classical side data. -/
theorem robust (f : I → O) (hf : Function.Injective f) (u : I)
    (X : CMatrix (R × I) (R × I)) (Y : CMatrix (R × O) (R × O)) :
    traceNorm (recover f u Y - X) ≤ traceNorm (Y - lift R f * X * (lift R f)ᴴ) := by
  simpa only [exact_recovery f hf] using difference f u Y (lift R f * X * (lift R f)ᴴ)

variable {F C : Type} [Fintype F] [DecidableEq F] [Fintype C] {n : ℕ}

theorem manufactured (u : Input F n)
    (X : C → CMatrix (R × Input F n) (R × Input F n))
    (Y : C → CMatrix (R × Cut F n) (R × Cut F n)) :
    let W := transfer R F n
    (∀ c, recover held u (W * X c * Wᴴ) = X c) ∧
    (1/2:ℝ) * ∑ c, traceNorm (recover held u (Y c) - X c) ≤
      (1/2:ℝ) * ∑ c, traceNorm (Y c - W * X c * Wᴴ) := by
  have hf : Function.Injective (held (F:=F) (n:=n)) := exchange.injective.comp raw_injective
  have he : transfer R F n = lift R (held (F:=F) (n:=n)) := by
    have h : path F n = basisEncoding held := by ext i x; exact path_entry i x
    rw [transfer, lift,h]
  dsimp only
  rw [he]
  exact ⟨fun c => exact_recovery _ hf _ _,mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun c _ => robust _ hf u (X c) (Y c))) (by norm_num)⟩

#print axioms valid
#print axioms reset_injective
#print axioms difference
#print axioms product
#print axioms exact_recovery
#print axioms robust
#print axioms manufactured
end SixBirdsBH.Closure.Smoothness.ProtectedRecovery
