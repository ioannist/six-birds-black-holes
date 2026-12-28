import SixBirdsBH.Replica.Gravitational.SoftClockGather

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 1500000

open ProbabilityTheory
variable {l a : ℝ} {D : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Conditional on the original raw coordinates. Simultaneously test any
linear combination of the diagonal coordinates and any linear combination
of the ordered pair coordinates. This specifies both whole blocks. -/
theorem conditional_projections (h : 0 < l) (ha : 0 < a)
    (v : Fin D → E) (t : ListOf D) (c : ListOf D) (d : Pair D → ℝ) :
    (noises D).map (fun z =>
      (∑ i, c i * ηAt i (gather h ha v (t,z)),
       ∑ p : Pair D, d p * field (gather h ha v (t,z)) p.1 p.2)) =
      (gaussianReal 0 ⟨‖∑ i, c i • v i‖^2,sq_nonneg _⟩).prod
      (gaussianReal 0 ⟨‖∑ p, d p • features h ha t p‖^2,sq_nonneg _⟩) := by
  let f (z : ListOf D) := ∑ i, c i * draw v z i
  let g (z : Pair D → ℝ) := ∑ p, d p * draw (features h ha t) z p
  have hf : Measurable f := by unfold f draw; fun_prop
  have hg : Measurable g := by unfold g draw; fun_prop
  have he (z : Seeds D) : (∑ i, c i * ηAt i (gather h ha v (t,z)),
       ∑ p : Pair D, d p * field (gather h ha v (t,z)) p.1 p.2) = Prod.map f g z := by
    obtain ⟨_,hη,hg'⟩ := gathered h ha v (t,z)
    simp only [hη,hg',Prod.map,f,g]
  simp_rw [he]
  rw [← isonormal v c,← isonormal (features h ha t) d]
  exact (Measure.map_prod_map _ _ hf hg).symm

/-- Literal old matrix built in the energy basis from the true t and the
two finite Gaussian projections. -/
def sourceMatrix (h : 0 < l) (ha : 0 < a) (v : Fin D → E) (s : ListOf D) (A : Coupling D)
    (x : Trial D) :=
  let t := x.1
  let z := oldZ l a t
  let X := bohrNativeAnnularModes (wallLaw l D) id l t
  let B := bohrMehlerBaseMatrix l z s A
  let W := bohrWindingIncrement X (bohrWardModeClipPrice l) (fun n => winding l a n z) B
  let R := fun i => bohrMehlerRatio l (z i) (z i) (s i) (s i)
  let Y := draw (features h ha t) x.2.2
  B + W + bohrPairDiagonal (draw v x.2.1) R +
    Complex.ofReal ((D : ℝ)⁻¹) • bohrWindingSchur (fun i j => Y (i,j)) B

theorem matrix_eq (h : 0 < l) (ha : 0 < a) (hd : 2 ≤ D)
    (v : Fin D → E) (s : ListOf D) (A : Coupling D) (x : Trial D) :
    byValues (selected h ha v) s A l a (gather h ha v x) = sourceMatrix h ha v s A x := by
  obtain ⟨hr,hη,hy⟩ := gathered h ha v x
  have hf : field (D := D) (gather h ha v x) =
      fun i j => draw (features h ha x.1) x.2.2 (i,j) :=
    funext fun i => funext (hy i)
  have he := (measured_source h ha hd v).2
  have hz := frozen_original l a _ he (gather h ha v x)
  have hx := centered_modes l _ he (gather h ha v x)
  rw [hr] at hz hx
  unfold frozen at hz
  simp only [byValues,oldB,originalBase,frozen,extra,bohrNativePairCoupling,bohrPairCoupling,
    bohrPairSchurIncrement,Complex.ofReal_zero,zero_smul,tsum_zero,smul_zero,add_zero,
    hz,hx,hη,hf,sourceMatrix]

#print axioms conditional_projections
#print axioms matrix_eq
end SixBirdsBH.Replica.Gravitational.SoftClock
