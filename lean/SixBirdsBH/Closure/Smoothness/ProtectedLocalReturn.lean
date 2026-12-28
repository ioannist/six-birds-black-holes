import SixBirdsBH.Closure.Smoothness.NormalRecordPrices

/-! The holder, replay and spent or reference factors are on the
untouched side of the local decoding channel, even off code. The comparison
state acts on probes through the two actual quadrature rows, before
any finite chart is identified with a matrix product. -/
noncomputable section
open scoped Matrix Kronecker InnerProductSpace Matrix.Norms.L2Operator
namespace SixBirdsBH.Closure.Smoothness.ProtectedLocalReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open CompletedFlaggedBell ProtectedSlots ProtectedModes ProtectedChartReturn
open NormalRecordPrices ProtectedRecovery
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1600000

variable {F R C : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype C] {n : ℕ}

abbrev Rest (R F : Type) (n : ℕ) := R × Holder × Rails F n
abbrev Origin (R F : Type) (n : ℕ) := Rest R F n × Word F
abbrev Display (R F : Type) (n : ℕ) := Rest R F n × Rails F n

def rawBasis : Origin R F n ≃ R × Input F n where
  toFun x := (x.1.1,x.1.2.1,x.2,x.1.2.2)
  invFun x := ((x.1,x.2.1,x.2.2.2),x.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

def endBasis : Display R F n ≃ R × Cut F n := (Equiv.prodAssoc _ _ _).trans
  (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _))

def output (x : Origin R F n) : Display R F n := (x.1,occupy x.2)
def E (R F : Type) [DecidableEq R] [Fintype F] [DecidableEq F] (n : ℕ) :=
  lift (Rest R F n) (occupy (F:=F) (n:=n))

theorem E_basis : E R F n = basisEncoding (output (R:=R) (F:=F) (n:=n)) := by
  ext ⟨r,y⟩ ⟨s,x⟩
  by_cases h : r = s <;>
    simp [E,lift, Matrix.kroneckerMap_apply, basisEncoding,output,h]

variable {H G : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (U : H →ₗ[ℂ] G) (q p : Rows F H) (q' p' : Rows F G)
    (P : Holder → H →ₗ[ℂ] H) (P' : Holder → G →ₗ[ℂ] G) (v : R → H)
    (hq : swapRows U q q') (hp : swapRows U p p')
    (hP : ∀ t u, U (P t u) = P' t (U u))

def ideal (X : CQ C (Origin R F n)) (T : C → G →ₗ[ℂ] G) : ℝ :=
  ∑ c, ((pull (U ∘ before q p P v ∘ rawBasis) (T c) * X c).trace).re

include hq hp hP in
theorem evaluate (X : CQ C (Origin R F n)) (T : C → G →ₗ[ℂ] G) :
    ideal U q p P v X T = prob (fun c => E R F n * X c * (E R F n)ᴴ)
      (fun c => pull (after U q' p' P' v ∘ endBasis) (T c)) := by
  refine Finset.sum_congr rfl fun c _ => ?_
  let B : CMatrix (Display R F n) (Display R F n) :=
    pull (after U q' p' P' v ∘ endBasis) (T c)
  have he : pull (U ∘ before q p P v ∘ rawBasis (R:=R) (n:=n)) (T c) =
      (E R F n)ᴴ * B * E R F n := by
    rw [E_basis,basisEncoding_compression]
    ext i j
    simp only [B,pull,Function.comp_apply,Matrix.submatrix_apply,
      physical U q p q' p' P P' v hq hp hP]
    rfl
  rw [he]
  change ((E R F n)ᴴ * B * E R F n * X c).trace.re =
    (B * (E R F n * X c * (E R F n)ᴴ)).trace.re
  rw [← Matrix.mul_assoc B (E R F n * X c) _,Matrix.trace_mul_comm (B * (E R F n * X c))]
  simp only [Matrix.mul_assoc]

variable {A : Type*} [Norm A]

include hq hp hP in
/-- The four terms of the full-state train comparison (1508) with
separate physical restrictions of the probe and the actual normal state.
The ready and row coefficients are those of this finite bank. -/
theorem local_return (X : CQ C (Origin R F n)) (Y : CQ C (Display R F n))
    (μ ν₁ ν₂ ν₃ ν : A → ℝ) (d c row ready exportCost : ℝ)
    (hexp : Price μ ν₃ exportCost) (hready : Price ν₃ ν₂ (c*ready))
    (hrow : Price ν₂ ν₁ (c*row)) (hload : Price ν₁ ν d)
    (π : CQ C (Display R F n) → A) (hπ : ∀ T, probes T → ‖π T‖ ≤ 1)
    (act : A → C → G →ₗ[ℂ] G)
    (hchart : ∀ T j, pull (after U q' p' P' v ∘ endBasis (n:=n)) (act (π T) j) = T j)
    (hactual : ∀ T, μ (π T) = prob Y T)
    (hcomp : ∀ T, ν (π T) = ideal U q p P v X (act (π T)))
    (u : Word F) :
    let W := E R F n
    let x := fun j => W * X j * Wᴴ
    (∀ j, recover occupy u (x j) = X j) ∧
    halfDistance Y x ≤ d + c*row + c*ready + exportCost ∧
    halfDistance (fun j => recover occupy u (Y j)) X ≤ d + c*row + c*ready + exportCost := by
  intro W x
  have ht := chain hexp (chain hready (chain hrow hload))
  have hi : halfDistance Y x ≤ d + c*row + c*ready + exportCost := by
    apply le_trans _ (show exportCost+(c*ready+(c*row+d)) ≤ d+c*row+c*ready+exportCost by linarith)
    apply restrict μ ν _ ht π hπ Y x hactual
    intro T
    rw [hcomp,evaluate U q p q' p' P P' v hq hp hP]
    simp only [hchart]
    rfl
  exact ⟨fun j => exact_recovery _ occupy_injective u _,hi,
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ =>
       robust _ (occupy_injective (n:=n)) u (X j) (Y j)))
       (by norm_num : (0:ℝ) ≤ 1/2)).trans hi⟩

#print axioms E_basis
#print axioms evaluate
#print axioms local_return
end SixBirdsBH.Closure.Smoothness.ProtectedLocalReturn
