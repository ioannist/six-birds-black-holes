import SixBirdsBH.Replica.Gravitational.FullLeadBandApplication
import SixBirdsBH.Replica.Gravitational.FullLeadWeak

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

/-- Continuum representation. E is the physical atom and
positive reservoir. H adds the free, uncoupled negative line.
G is the asymptotic atom and detuning Fock space. All output
times are evaluated at a single fixed rescaled t. -/
structure Carrier (d : Gap) (E H G : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] where
  vacuum : Code Atom →ₗᵢ[ℂ] E
  entrance : Code Atom →ₗᵢ[ℂ] G
  attach : E →ₗᵢ[ℂ] H
  physical : ℝ → ℝ → E ≃ₗᵢ[ℂ] E
  extended : ℝ → ℝ → H ≃ₗᵢ[ℂ] H
  ren : ℝ → G ≃ₗᵢ[ℂ] G
  group : ℝ → G ≃ₗᵢ[ℂ] G
  J : ℝ → G →L[ℂ] H
  reducing : ∀ r t x, extended r t (attach x) = attach (physical r t x)
  empty : ∀ r, 0 < r → ∀ u, J r (entrance u) = attach (vacuum u)
  band : ∀ r, 0 < r → Partial (J r)

namespace Carrier
variable {d : Gap} (p : Carrier d E H G)

def comparison (t r : ℝ) (x : G) :=
  p.ren (t / r^2) (adjoint (p.J r) (p.extended r (t / r^2) (p.J r x)))

/-- The outstanding infinite-reservoir law. This uses only
weak matrix elements from the proof of Dereziński–De Roeck,
math-ph/0610054v2 §6.7 and (6.32), in the carrier of (4.11)–(4.15).
The creator sign is fixed by Gap.transition. No finite-code norm,
leakage or channel conclusion is included. -/
def FieldLimit : Prop :=
  d.Admissible → ∀ t x y, Tendsto (fun r => ⟪p.comparison t r x,y⟫_ℂ)
    (𝓝[>] (0:ℝ)) (𝓝 ⟪p.group t x,y⟫_ℂ)

theorem strong (law : p.FieldLimit) (t : ℝ) (x : G) :
    Tendsto (fun r => p.comparison t r x) (𝓝[>] (0:ℝ)) (𝓝 (p.group t x)) := by
  refine weak_unit _ _ ?_ (law d.applicable t x)
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [(p.group t).norm_map]
  exact fiber_bound (p.J r) (p.band r hr) _ _ _

def out (C : Code I →ₗᵢ[ℂ] Code Atom) (t r : ℝ) :=
  (p.physical r (t/r^2)).toLinearIsometry.comp (p.vacuum.comp C)
def target (C : Code I →ₗᵢ[ℂ] Code Atom) (t : ℝ) :=
  (p.group t).toLinearIsometry.comp (p.entrance.comp C)
def back (t r : ℝ) : G →L[ℂ] E :=
  if 0 < r then retract p.attach (p.J r) (p.ren (t/r^2)) else 0

theorem small (t r : ℝ) : ‖p.back t r‖ ≤ 1 := by
  unfold back
  split
  · exact trimmed _ _ (p.band r ‹0 < r›) _
  · simp

theorem returned (t : ℝ) {r : ℝ} (hr : 0 < r) (C : Code I →ₗᵢ[ℂ] Code Atom)
    (x : Code I) : adjoint (p.back t r) (p.out C t r x) =
      p.comparison t r (p.entrance (C x)) := by
  rw [back,if_pos hr,pullback,comparison,p.empty r hr,p.reducing]
  rfl
end Carrier

#print axioms Carrier
#print axioms Carrier.comparison
#print axioms Carrier.FieldLimit
#print axioms Carrier.strong
#print axioms Carrier.out
#print axioms Carrier.target
#print axioms Carrier.back
#print axioms Carrier.small
#print axioms Carrier.returned
end SixBirdsBH.Replica.Gravitational.FullLead
