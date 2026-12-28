import SixBirdsBH.Recovery.ClassicalRecovery
import SixBirdsBH.Recovery.ChannelOperator

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {I O K : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype K] [DecidableEq K]

/-- A measurement outcome prepares one fixed computational output. Every
outcome, including an unused source outcome, is assigned an ordinary output. -/
def prepareOp (M : FinitePOVM I K) (out : K → O) (p : K × I) : CMatrix O I :=
  fun i j => if i=out p.1 then M.effect p.1 p.2 j else 0

def measurePrepareFamily (M : FinitePOVM I K) (hproj : ∀ k,M.effect k*M.effect k=M.effect k)
    (out : K → O) : KrausFamily I O (K × I) where
  op := prepareOp M out
  complete := by
    ext i j
    have hh := congrArg (fun N : CMatrix I I => N i j) (projective_kraus_complete M hproj)
    simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply] at hh
    simpa [prepareOp,Fintype.sum_prod_type,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,apply_ite,ite_mul,mul_ite] using hh

theorem measurePrepare_map_raw (M : FinitePOVM I K)
    (hproj : ∀ k,M.effect k*M.effect k=M.effect k) (out : K → O) (P : CMatrix I I) :
    krausMap (measurePrepareFamily M hproj out).op P=
      ∑ k,Matrix.trace (M.effect k*P*(M.effect k)ᴴ) • (basisState (out k)).matrix := by
  ext i j
  simp only [krausMap,Fintype.sum_prod_type,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hi : i=out k <;> by_cases hj : j=out k <;>
    simp [measurePrepareFamily,prepareOp,hi,hj,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.trace,basisState,Density.pure,Matrix.vecMulVec,Matrix.smul_apply,
      apply_ite,ite_mul,mul_ite,eq_comm]

theorem measurePrepare_map (M : FinitePOVM I K)
    (hproj : ∀ k,M.effect k*M.effect k=M.effect k) (out : K → O) (P : CMatrix I I) :
    krausMap (measurePrepareFamily M hproj out).op P=
      ∑ k,Matrix.trace (M.effect k*P) • (basisState (out k)).matrix := by
  rw [measurePrepare_map_raw]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  rw [Matrix.trace_mul_comm (M.effect k*P) (M.effect k)ᴴ,← Matrix.mul_assoc,
    (M.positive k).isHermitian.eq,hproj k]

theorem trace_hermitian_product_real (E P : CMatrix I I) (hE : Eᴴ=E) (hP : Pᴴ=P) :
    (Matrix.trace (E*P)).im=0 := by
  have hs : star (Matrix.trace (E*P))=Matrix.trace (E*P) := by
    rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hP,hE,Matrix.trace_mul_comm]
  have hi := congrArg Complex.im hs
  simp only [Complex.star_def,Complex.conj_im] at hi
  linarith

theorem trace_effect_real (M : FinitePOVM I K) (k : K) (ρ : Density I) :
    Matrix.trace (M.effect k*ρ.matrix)=((outcomeProbability M k ρ : ℝ) : ℂ) := by
  apply Complex.ext
  · rfl
  · exact trace_hermitian_product_real _ _ (M.positive k).isHermitian.eq ρ.positive.isHermitian.eq

theorem outcomeProbability_sum (M : FinitePOVM I K) (ρ : Density I) :
    ∑ k,outcomeProbability M k ρ=1 := by
  have ht : ∑ k,outcomeProbability M k ρ=(Matrix.trace ((∑ k,M.effect k)*ρ.matrix)).re := by
    simp [outcomeProbability,Matrix.sum_mul,Matrix.trace_sum,Complex.re_sum]
  rw [ht,M.complete,Matrix.one_mul,ρ.trace_one]
  rfl

variable {D : Type*} [Fintype D] [DecidableEq D]

def classicalOutcome (out : D → O) (fallback : O) : Option D → O
  | none => fallback
  | some d => out d

theorem certain_outcome_none_zero (M : FinitePOVM I (Option D)) (ρ : Density I) (d : D)
    (h : ∀ a,outcomeProbability M (some a) ρ=if d=a then 1 else 0) :
    outcomeProbability M none ρ=0 := by
  have ht := outcomeProbability_sum M ρ
  rw [Fintype.sum_option] at ht
  simp_rw [h] at ht
  simp at ht
  linarith

/-- Total measure/prepare decoding, with no postselection. The unused outcome
has zero probability on the source, derived from completeness. -/
theorem certain_measurePrepare_return (M : FinitePOVM I (Option D))
    (hproj : ∀ k,M.effect k*M.effect k=M.effect k) (out : D → O) (fallback : O)
    (ρ : Density I) (d : D)
    (h : ∀ a,outcomeProbability M (some a) ρ=if d=a then 1 else 0) :
    krausMap (measurePrepareFamily M hproj (classicalOutcome out fallback)).op ρ.matrix=
      (basisState (out d)).matrix := by
  rw [measurePrepare_map,Fintype.sum_option]
  simp_rw [trace_effect_real]
  rw [certain_outcome_none_zero M ρ d h]
  simp only [Complex.ofReal_zero,zero_smul,zero_add]
  simp_rw [h]
  simp [classicalOutcome]

end SixBirdsBH.Recovery
