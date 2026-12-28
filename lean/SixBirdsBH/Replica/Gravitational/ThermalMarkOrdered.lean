import SixBirdsBH.Replica.Gravitational.ThermalMarkPrices
import SixBirdsBH.Replica.Gravitational.ThermalMarkCell

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The distinguished creation leg *before* projecting to invariant
vectors. Both bra and ket carry the same intermediate spectral filter.
Each exchange is between that leg and a single old particle. -/
structure Ordered (κ μ : ℝ) (c : Cell H) where
  K : Type
  [add : NormedAddCommGroup K]
  [ip : InnerProductSpace ℂ K]
  col : ℕ → H → K
  swap : ∀ i, Fin i → K → K
  bose : ∀ i, ∀ x ∈ c.b.row i, ∀ y ∈ c.b.row i,
    inner ℂ (c.b.L x) (c.b.L y) = inner ℂ (col i x) (col i y) +
      ∑ j : Fin i, inner ℂ (col i x) (swap i j (col i y))
  loop : ∀ i, ∀ x ∈ c.b.row i, ∀ y ∈ c.b.row i,
    Disintegrates (loopAtom κ μ) (‖x‖*‖y‖) ‖inner ℂ (col i x) (col i y) - inner ℂ x y‖
  exchange : ∀ i, ∀ x ∈ c.b.row i, ∀ y ∈ c.b.row i, ∀ j : Fin i,
    Disintegrates (swapAtom μ) (‖col i x‖*‖col i y‖) ‖inner ℂ (col i x) (swap i j (col i y))‖
  first : ∀ x ∈ c.b.row 0, c.r.Q 1 (c.b.L x) = c.b.L (c.r.Q 0 x)
  fresh : ∀ i > 0, ∀ x ∈ c.b.row i,
    Disintegrates (localAtom κ μ) (((i+1:ℕ):ℝ)*‖x‖^2)
      (‖c.r.Q (i+1) (c.b.L x) - c.b.L (c.r.Q i x)‖^2)

attribute [instance] Ordered.add Ordered.ip

namespace Ordered
variable {κ : ℝ} {c : Cell H} (o : Ordered κ μ c) {x y : H}

theorem length (h : Level κ μ 1) (hx : x ∈ c.b.row n) :
    ‖o.col n x‖ ≤ 2*‖x‖ := by
  have he := (o.loop n x hx x hx).bound (by positivity) zero_le_one (fun _ hz => loop_price h hz)
  have hh := (Complex.re_le_norm _).trans he
  rw [Complex.sub_re,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K] at hh
  simp only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re] at hh
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖x‖]) (by positivity)

include o

theorem bilinear (hs : Cheap μ) (h : Level κ μ 1) (hd : 0 ≤ δ) (hf : Level κ μ δ)
    (hx : x ∈ c.b.row n) (hy : y ∈ c.b.row n) :
    ‖inner ℂ x (c.b.diff y)‖ ≤ (δ + n*(4*rate μ)) * (‖x‖*‖y‖) := by
  have hp := rate_pos μ
  have hi := (o.loop n x hx y hy).bound (by positivity) hd (fun _ hz => loop_price hf hz)
  have hj (j : Fin n) : ‖inner ℂ (o.col n x) (o.swap n j (o.col n y))‖ ≤
      4*rate μ * (‖x‖*‖y‖) := by
    refine ((o.exchange n x hx y hy j).bound (by positivity) hp.le (fun _ hz =>
      swap_price hs hz)).trans ?_
    have ht := mul_le_mul_of_nonneg_left (mul_le_mul (o.length h hx) (o.length h hy)
      (norm_nonneg _) (by positivity)) hp.le
    linarith
  have hk := norm_sum_le_of_le Finset.univ (fun j _ => hj j)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hk
  change ‖inner ℂ x (c.b.R (c.b.L y) - y)‖ ≤ _
  rw [inner_sub_right,← c.b.adj,o.bose _ x hx y hy,add_sub_right_comm]
  exact (norm_add_le _ _).trans (by linarith)

theorem shift (hs : Cheap μ) (h : Level κ μ 1) (hd : 0 ≤ δ) (hf : Level κ μ δ)
    (hx : x ∈ c.b.row n) :
    ‖c.b.diff x‖ ≤ (δ+n*(4*rate μ))*‖x‖ := by
  have hp := rate_pos μ
  by_cases hn : c.b.diff x = 0
  · rw [hn,norm_zero];positivity
  have he : c.b.diff x ∈ c.b.row n :=
    Submodule.sub_mem _ (c.b.fall (c.b.rise hx)) hx
  have hh := o.bilinear hs h hd hf he hx
  rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] at hh
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
  linarith
end Ordered

#print axioms Ordered.length
#print axioms Ordered.bilinear
#print axioms Ordered.shift
end SixBirdsBH.Replica.Gravitational.ThermalMark
