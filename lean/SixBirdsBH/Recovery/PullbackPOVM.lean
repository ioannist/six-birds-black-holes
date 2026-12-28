import SixBirdsBH.Recovery.QuantumChannel

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {I O Ω K : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype Ω] [DecidableEq Ω] [Fintype K]

/-- Actual Heisenberg pullback of a complete finite measurement through a
complete channel; the channel's Kraus index stays hidden. -/
def pullbackPOVM (D : KrausFamily I O K) (M : FinitePOVM O Ω) : FinitePOVM I Ω where
  effect t := ∑ k,(D.op k)ᴴ*M.effect t*D.op k
  positive t := by
    apply Matrix.posSemidef_sum
    intro k _
    simpa only [Matrix.conjTranspose_conjTranspose] using (M.positive t).mul_mul_conjTranspose_same (D.op k)ᴴ
  complete := by
    rw [Finset.sum_comm]
    simp only [← Matrix.mul_sum,← Matrix.sum_mul,M.complete,Matrix.mul_one]
    exact D.complete

theorem pullback_probability (D : KrausFamily I O K) (M : FinitePOVM O Ω) (t : Ω) (ρ : Density I) :
    outcomeProbability (pullbackPOVM D M) t ρ=outcomeProbability M t (D.apply ρ) := by
  unfold outcomeProbability
  apply congrArg Complex.re
  change Matrix.trace ((∑ k,(D.op k)ᴴ*M.effect t*D.op k)*ρ.matrix)=
    Matrix.trace (M.effect t*krausMap D.op ρ.matrix)
  rw [Matrix.sum_mul,Matrix.trace_sum]
  calc
    _=∑ k,Matrix.trace ((D.op k)ᴴ*(M.effect t*D.op k*ρ.matrix)) := by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      simp only [Matrix.mul_assoc]
    _=∑ k,Matrix.trace ((M.effect t*D.op k*ρ.matrix)*(D.op k)ᴴ) := by
      apply Finset.sum_congr rfl
      intro k _
      exact Matrix.trace_mul_comm _ _
    _=_ := by simp only [krausMap,Matrix.mul_sum,Matrix.trace_sum,Matrix.mul_assoc]

end SixBirdsBH.Recovery
