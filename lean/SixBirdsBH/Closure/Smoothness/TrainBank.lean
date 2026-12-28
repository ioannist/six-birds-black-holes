import SixBirdsBH.Closure.Smoothness.TrainScale

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

open Module
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p : Prices} {a : ℝ}

/-- E is the real packet span with the physical Gram inner product.
F is the negative-frequency space, viewed as a real Hilbert space.
The drive map collects both histories and both quadratures at once.
T and G are the positive and negative input legs of the very same
backwards propagator. B is the diagonal Born output in the pass band. -/
structure Bank (E F : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p : Prices) (a : ℝ) where
  grid : Grid p.A p.l p.u (radius a) (pitch a)
  v : grid.Keys → E
  span : Submodule.span ℝ (Set.range v) = ⊤
  gram : Gram v
  L : E →ₗ[ℝ] (Fin p.k → ℝ)
  T : E →ₗ[ℝ] F
  G : F → F
  P : F → F
  B : grid.Keys → F
  u : Fin (finrank ℝ L.ker) → F
  w : Fin (finrank ℝ L.ker) → F
  bounded : ∀ x : E, ‖x‖ = 1 → ‖T x‖^2 ≤ p.C
  band : ∀ x, ‖P x‖ ≤ ‖x‖
  diagonal : ∀ i, p.η*(radius a)^4 ≤ ‖B i‖^2
  transfer : (∑ i, ‖B i-P (T (v i))‖^2) ≤ (p.A*p.l*p.η*scale a)/4
  bottom : ∀ x, ‖G x‖^2 ≤ p.C*‖x‖^2
  both : ∀ i, w i = T (clean L i)+G (u i)

namespace Bank
variable (b : Bank E F p a)
abbrev m := finrank ℝ b.L.ker

theorem dimension : 2*(b.m:ℝ)*pitch a ≤ p.width := by
  have ht := (cost_rank b.L).2.trans (finrank_le_of_span_eq_top b.span)
  have he : (b.m:ℝ) ≤ Fintype.card b.grid.Keys := by exact_mod_cast ht
  have h := (mul_le_mul_of_nonneg_right he b.grid.pitch.le).trans b.grid.size.2
  unfold Prices.width
  linarith

theorem load (ha : 0 < a) :
    p.A*p.l*p.η*scale a/4 ≤
      8*energy b.w+8*p.C*energy b.u+4*(p.k:ℝ)*p.C := by
  have h₀ := b.grid.weighted p.born.le
  rw [← power ha] at h₀
  exact (signal b.T b.P b.B b.band b.diagonal h₀ b.transfer).trans
    (clean_signal b.L b.T b.gram b.bounded p.signs.1.le b.u b.w b.G b.bottom b.both)

theorem occupation (h : p.Fits a) {X : ℝ}
    (hu : energy b.u ≤ 1+p.C) (hw : energy b.w ≤ X+p.C) :
    p.c₄*scale a ≤ X := by
  have h₀ := h.2.2.2.1
  unfold Prices.cost Prices.c₄ at h₀
  unfold Prices.c₄
  linarith [b.load h.1.1,mul_le_mul_of_nonneg_left hu p.signs.1.le]
end Bank

#print axioms Bank.dimension
#print axioms Bank.load
#print axioms Bank.occupation
end SixBirdsBH.Closure.Smoothness.CompactReader
