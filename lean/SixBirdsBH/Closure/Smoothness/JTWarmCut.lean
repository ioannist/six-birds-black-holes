import SixBirdsBH.Closure.Smoothness.JTOnePass

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.JTCollector
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery
open Filter
open scoped Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {d η τ t r : ℝ}
open ProtectedSlots OccupiedNativeInlet OccupiedBank OccupiedContact
open OccupiedRecordReturn ProtectedRecovery CompletedFlaggedBell
open NormalRecordPrices NormalRecordExtension NormalRecordRestriction
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open ProtectedChartReturn HeldDiary
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

open scoped ComplexOrder MatrixOrder CStarAlgebra
variable {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
open Sectors
variable {e : Occ Unit → G}
variable {basis0 : Full Unit R → G} (h : Orthonormal ℂ basis0)
variable {σ : Density (Side Unit R)}
variable {μ : Tests Unit G →ₗ[ℂ] ℂ}

/-- The unscaled warm quadratures are charged *together*. N is
a uniform bound on the eighth moment fixed before any unknown input. -/
theorem warm (p q : Rail → K) (w : ℕ → ℝ) (N m E : ℝ)
    (hw : ∀ i, 0 ≤ w i) (hw₁ : HasSum (fun i : ℕ => i * w i) m)
    (hw₈ : HasSum (fun i : ℕ => ((i:ℝ)+1)^8 * w i) E)
    (he : E ≤ N)
    (h : (∑ i, ‖p i‖^2) + (∑ i, ‖q i‖^2) = 2*m+8) :
    (∑ i, ‖p i‖^2) ≤ strength N := by
  have hm : m ≤ E := by
    refine hasSum_le (fun i => mul_le_mul_of_nonneg_right ?_ (hw i)) hw₁ hw₈
    exact (show (i:ℝ) ≤ i+1 by linarith).trans (le_self_pow₀ (by simp) (by decide))
  have hz : 0 ≤ ∑ i, ‖q i‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold strength
  linarith

/-- Duhamel on the source times the actual joint warm preparation.
The signed rows z are the generator terms on this purification. -/
structure Passage (G H K : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (N : ℝ)
    (σ : Density (Side Unit R)) (src dst : Tests Unit G → ℝ) where
  e : Occ Unit → G
  orthogonal : Orthonormal ℂ e
  p : Rail → K
  q : Rail → K
  w : ℕ → ℝ
  m : ℝ
  E : ℝ
  weight : ∀ i, 0 ≤ w i
  number : HasSum (fun i : ℕ => i * w i) m
  eighth : HasSum (fun i : ℕ => ((i:ℝ)+1)^8 * w i) E
  bounded : E ≤ N
  oscillators : (∑ i, ‖p i‖^2) + (∑ i, ‖q i‖^2) = 2*m+8
  z : Rail → H
  product : ∀ i, ‖z i‖^2 = moment e i.2.1 i.2.2 (cells σ i.1).matrix * ‖p i‖^2
  response : Variation H dst src ‖squeeze N • ∑ i, z i‖

def originalState (b : Full Unit R → G) (σ : Density (Side Unit R)) :=
  source (b ∘ forget 0 ∘ inlet 0) (bellInput σ.matrix)

theorem at_every_cut {N : ℝ}
    (p : Passage G H K N σ (originalState basis0 σ) (fun u => (μ u).re))
    (f r : Word Unit) (n : ℕ) :
    1 - yes (completed h μ f r n) ≤ 2 * price := by
  have hu := warm p.p p.q p.w N p.m p.E p.weight p.number p.eighth p.bounded p.oscillators
  have v := paid p.response (noise p.orthogonal σ p.z p.p N hu p.product)
  exact (at_cut σ f r (cut h μ n)).trans (compression_price
    (h.comp _ (HeldDiary.inject n)) _ (code_fixed n) _ μ v)

/-- Positive residual-current scale chosen after the actuator
squeeze. The full-state tolerance must still fit this smaller scale. -/
def tone (N : ℝ) := min 1 (1/(2*max 1 ((squeeze N)⁻¹^2*strength N)))
def signal (N : ℝ) := 3 * tone N * Real.exp (-tone N / 4)/16
def margin (N : ℝ) := min price (signal N / 32)

theorem settings (N : ℝ) :
    0 < margin N ∧ margin N ≤ price ∧ margin N < signal N / 16 ∧
    tone N * ((squeeze N)⁻¹^2*strength N) ≤ 1/2 := by
  let B := (squeeze N)⁻¹^2*strength N
  have hm : 0 < max 1 B := by exact lt_of_lt_of_le one_pos (le_max_left _ _)
  have ht : 0 < tone N := lt_min one_pos (by change 0 < 1 / (2 * max 1 B); positivity)
  have hs : 0 < signal N := by unfold signal; positivity
  have hp : 0 < price := by norm_num [price]
  refine ⟨lt_min hp (by positivity),min_le_left _ _,(min_le_right _ _).trans_lt (by linarith),?_⟩
  have hh : tone N * (2 * max 1 B) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 2 * max 1 B)).mp (min_le_right _ _)
  change tone N * B ≤ 1/2
  linarith [mul_le_mul_of_nonneg_left (le_max_right 1 B) ht.le]

#print axioms warm
#print axioms Passage
#print axioms originalState
#print axioms at_every_cut
#print axioms tone
#print axioms signal
#print axioms margin
#print axioms settings
end SixBirdsBH.Closure.Smoothness.JTCollector
