import SixBirdsBH.Replica.Gravitational.FullLeadCarrier

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open ContinuousLinearMap (adjoint)

namespace Carrier
variable {d : Gap} (p : Carrier d E H G)

theorem code (law : p.FieldLimit) (C : Code I →ₗᵢ[ℂ] Code Atom)
    (t : ℝ) (x : Code I) : Tendsto (fun r => adjoint (p.back t r) (p.out C t r x))
      (𝓝[>] (0:ℝ)) (𝓝 (p.target C t x)) := by
  refine (p.strong law t (p.entrance (C x))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (p.returned t hr C x).symm

/-- Fixed rescaled time, all nonresonant and multiphoton
components charged in the physical codomain. -/
theorem emitted (law : p.FieldLimit) (C : Code I →ₗᵢ[ℂ] Code Atom) (t : ℝ) :
    Tendsto (fun r => ‖(p.out C t r).toContinuousLinearMap -
      (p.back t r).comp (p.target C t).toContinuousLinearMap‖)
      (𝓝[>] (0:ℝ)) (𝓝 0) :=
  full_output (p.out C t) (p.target C t) (p.back t) (p.small t) (p.code law C t)

/-- Quantifiers in this order. The small coupling threshold
can depend on the scaled time and code, never on a reference,
input state or joint observable. -/
theorem channel (law : p.FieldLimit) (C : Code I →ₗᵢ[ℂ] Code Atom) (t : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), CompleteError (p.out C t r).toContinuousLinearMap
      ((p.back t r).comp (p.target C t).toContinuousLinearMap) ε :=
  all_leads (p.out C t) (p.target C t) (p.back t) (p.small t) (p.code law C t) hε

theorem finite_dates (law : p.FieldLimit) (C : Code I →ₗᵢ[ℂ] Code Atom)
    (dates : Finset ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ dates, CompleteError (p.out C t r).toContinuousLinearMap
      ((p.back t r).comp (p.target C t).toContinuousLinearMap) ε :=
  (eventually_all_finset dates).mpr fun t _ => p.channel law C t hε
end Carrier

#print axioms Carrier.code
#print axioms Carrier.emitted
#print axioms Carrier.channel
#print axioms Carrier.finite_dates
end SixBirdsBH.Replica.Gravitational.FullLead
