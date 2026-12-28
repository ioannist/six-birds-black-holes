import SixBirdsBH.Instruments.Composition

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Instruments
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {I O Ω K : W → Type*} [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  [∀ w,Fintype (O w)] [∀ w,DecidableEq (O w)]
  [∀ w,Fintype (Ω w)] [∀ w,DecidableEq (Ω w)] [∀ w,Fintype (K w)]

/-- Finite tensor products distribute over all local choices, including empty
wire sets and zero local summands. No reached-support pruning is used. -/
theorem tensor_sum {J : W → Type*} [∀ w,Fintype (J w)]
    (A : ∀ w,J w → CMatrix (O w) (I w)) :
    (∑ h : ∀ w,J w,FiniteTensor.matrix (fun w => A w (h w)))=
      FiniteTensor.matrix (fun w => ∑ j,A w j) := by
  ext a b
  simp only [Matrix.sum_apply,FiniteTensor.matrix_apply]
  exact (Fintype.prod_sum (fun w j => A w j (a w) (b w))).symm

namespace Instrument

/-- Actual simultaneous independent local instruments. The input may be
entangled across wires; the construction does not assume product states. -/
def product (M : ∀ w,Instrument (I w) (O w) (Ω w) (K w)) :
    Instrument (∀ w,I w) (∀ w,O w) (∀ w,Ω w) (∀ w,K w) where
  op h k := FiniteTensor.matrix (fun w => (M w).op (h w) (k w))
  complete := by
    simp only [← FiniteTensor.matrix_conjTranspose,← FiniteTensor.matrix_mul]
    ext i j
    simp only [Matrix.sum_apply,FiniteTensor.matrix_apply]
    calc
      _=∑ h : ∀ w,Ω w,∏ w,∑ k : K w,(((M w).op (h w) k)ᴴ*(M w).op (h w) k) (i w) (j w) := by
        apply Finset.sum_congr rfl
        intro h _
        exact (Fintype.prod_sum (fun w k =>
          (((M w).op (h w) k)ᴴ*(M w).op (h w) k) (i w) (j w))).symm
      _=∏ w,∑ h : Ω w,∑ k : K w,(((M w).op h k)ᴴ*(M w).op h k) (i w) (j w) :=
        (Fintype.prod_sum (fun w h => ∑ k : K w,
          (((M w).op h k)ᴴ*(M w).op h k) (i w) (j w))).symm
      _=(1 : CMatrix (∀ w,I w) (∀ w,I w)) i j := by
        have he (w : W) : (∑ h : Ω w,∑ k : K w,
            (((M w).op h k)ᴴ*(M w).op h k) (i w) (j w))=(1 : CMatrix (I w) (I w)) (i w) (j w) := by
          simpa only [Matrix.sum_apply] using
            congrArg (fun P : CMatrix (I w) (I w) => P (i w) (j w)) (M w).complete
        simp_rw [he]
        exact congrArg (fun P : CMatrix (∀ w,I w) (∀ w,I w) => P i j) FiniteTensor.matrix_one

/-- Product-source factorization is a consequence, not a premise of product. -/
theorem product_branch (M : ∀ w,Instrument (I w) (O w) (Ω w) (K w))
    (h : ∀ w,Ω w) (P : ∀ w,CMatrix (I w) (I w)) :
    (product M).branch h (FiniteTensor.matrix P)=
      FiniteTensor.matrix (fun w => (M w).branch (h w) (P w)) := by
  simp only [branch,krausMap,product,← FiniteTensor.matrix_conjTranspose,
    ← FiniteTensor.matrix_mul]
  exact tensor_sum (I:=O) (O:=O) (fun w k => (M w).op (h w) k*P w*((M w).op (h w) k)ᴴ)

/-- The full entangled-input branch is the ordinary quantum entry contraction. -/
theorem product_recorded_entry (M : ∀ w,Instrument (I w) (O w) (Ω w) (K w))
    (ρ : Density (∀ w,I w)) (h g : ∀ w,Ω w) (a b : ∀ w,O w) :
    ((product M).recorded.apply ρ).matrix (h,a) (g,b)=
      if h=g then ∑ k : ∀ w,K w,∑ i,∑ j,
        (∏ w,(M w).op (h w) (k w) (a w) (i w))*ρ.matrix i j*
          star (∏ w,(M w).op (h w) (k w) (b w) (j w)) else 0 := by
  rw [recorded_entry]
  simp only [branch_entry,product,FiniteTensor.matrix_apply]

end Instrument
end SixBirdsBH.Instruments
