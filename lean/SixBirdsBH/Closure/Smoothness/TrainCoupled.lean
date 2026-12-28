import SixBirdsBH.Closure.Smoothness.TrainBank
import SixBirdsBH.Closure.Smoothness.TrainReader

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.CompactReader
open Filter Set Real Matrix
open scoped Topology BigOperators
set_option maxHeartbeats 1200000

open Module
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p : Prices} {a : ℝ}
variable {b : Bank E F p a} {r : Reader b.m}

/-- Hadamard remainders for the very same switched packet rows.
The real anomalous term includes the factor two. -/
structure Coupled (b : Bank E F p a) (r : Reader b.m) : Prop where
  old : energy b.u ≤ r.D.trace / 2 + p.C
  current : energy b.w ≤ r.X + p.C
  defect : ∀ v, ‖v‖ = 1 → |form r.D v| ≤ p.C*(pitch a)^2
  quadrature : ∀ v, ‖v‖ = 1 → ∃ n e : ℝ,
    0 ≤ n ∧ |e| ≤ p.C*pitch a ∧ form r.Q v = 1 + 2*n + e
  ceiling : ∀ v, ‖v‖ = 1 → form r.Q v ≤ p.C

namespace Bank
variable (b : Bank E F p a)

theorem prices (h : p.Fits a) :
    p.C*(pitch a)^2 ≤ 1/8 ∧
    2*(Fintype.card (Ax b.m) : ℝ)*(p.C*(pitch a)^2) ≤ 1 ∧
    (Fintype.card (Ax b.m) : ℝ)*(p.C*pitch a) ≤ p.width*p.C := by
  obtain ⟨hp,hr,ht⟩ := radii h.1
  have hc := p.signs.1
  have hd : (Fintype.card (Ax b.m) : ℝ) * pitch a ≤ p.width := by
    rw [Reader.size]
    push_cast
    exact b.dimension
  refine ⟨le_trans ?_ h.2.1,le_trans ?_ h.2.2.1,?_⟩
  · apply mul_le_mul_of_nonneg_left _ hc.le
    nlinarith
  · linarith [mul_le_mul_of_nonneg_right hd (mul_pos hc hp).le]
  · linarith [mul_le_mul_of_nonneg_right hd hc.le]
end Bank

namespace Coupled
variable (j : Coupled b r)

include j in
theorem occupied (h : p.Fits a) : p.c₄*scale a ≤ r.X := by
  have ht := r.baseline j.defect
  have hm := (b.prices h).2.1
  exact b.occupation h (by linarith [j.old]) j.current

include j in
theorem spectrum (h : p.Fits a) :
    2*r.X/p.C-(Fintype.card (Ax b.m) : ℝ)*(p.C*pitch a) ≤ -log r.pur ∧
    (↑(-log r.pur) : EReal) ≤ r.S := by
  have hv : ∀ v, ‖v‖ = 1 → 1-p.C*pitch a ≤ form r.Q v ∧ form r.Q v ≤ p.C := by
    intro v hv
    obtain ⟨n,e,hn,he,hr⟩ := j.quadrature v hv
    exact ⟨by linarith [(abs_le.mp he).1],j.ceiling v hv⟩
  exact compact r.train p.signs.1 (mul_pos p.signs.1 (radii h.1).1).le
    (by linarith [h.2.1]) hv r.trace r.entropy r.square r.positive r.overlap
end Coupled

#print axioms Bank.prices
#print axioms Coupled.occupied
#print axioms Coupled.spectrum
end SixBirdsBH.Closure.Smoothness.CompactReader
