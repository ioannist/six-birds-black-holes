import SixBirdsBH.Replica.Gravitational.LaunchTelescope

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Launch
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Replica.Gravitational.LogicalEmission NativePurityCone
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open Filter Set
open scoped Matrix Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {N : ℕ} {ε : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {B : Marks N → Type*} [∀ j, NormedAddCommGroup (B j)]
    [∀ j, InnerProductSpace ℂ (B j)] {d : Design N ε}

/-- Orthogonal decomposition by the ACTUAL progress sector
after returning from the interaction picture. The ideal is a
vector in one sector. No assumption on actual occupation. -/
structure Sectors (r : Run d E) (B : Marks N → Type*)
    [∀ j, NormedAddCommGroup (B j)] [∀ j, InnerProductSpace ℂ (B j)] where
  U : ℝ → E ≃ₗᵢ[ℂ] PiLp 2 B
  unit : ‖r.source‖ = 1
  support : ∀ (k : Marks N) t, Run.At d k.val t →
    ∀ j, j ≠ k → U t (r.ideal k.val t) j = 0

namespace Sectors
variable {r : Run d E} (s : Sectors r B)

def ψ (t : ℝ) (j : Marks N) : B j := s.U t r.source j
def weight (t : ℝ) (j : Marks N) : ℝ := ‖s.ψ t j‖^2

theorem mass (t : ℝ) : ∑ j, s.weight t j = 1 := by
  unfold weight ψ
  rw [← PiLp.norm_sq_eq_of_L2, LinearIsometryEquiv.norm_map, s.unit,one_pow]

theorem miss (k : Marks N) (t : ℝ) (ht : Run.At d k.val t) :
    1 - s.weight t k ≤ ε^2 := by
  have le : ‖s.U t (r.ideal k.val t - r.source)‖^2 ≤ ε^2 := by
    rw [LinearIsometryEquiv.norm_map]
    exact pow_le_pow_left₀ (norm_nonneg _) (r.whole _ _ ht) _
  rw [map_sub,PiLp.norm_sq_eq_of_L2] at le
  apply le_trans _ le
  rw [← s.mass t, ← Finset.sum_erase_eq_sub (Finset.mem_univ k)]
  refine le_trans (b := ∑ j ∈ Finset.univ.erase k,
    ‖(s.U t (r.ideal k.val t) - s.U t r.source) j‖^2) ?_ ?_
  · apply le_of_eq
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [PiLp.sub_apply,s.support k t ht j (Finset.mem_erase.mp hj).1, zero_sub, norm_neg]
    rfl
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
      sq_nonneg _

def date (d : Design N ε) (t : ℝ) (k : Marks N) :=
  if k.val = N then t else d.T k.val

theorem admissible {t : ℝ} (ht : d.T N ≤ t) (k : Marks N) :
    Run.At d k.val (date d t k) := by
  have hk : k.val ≤ N := Nat.le_of_lt_succ k.isLt
  refine ⟨hk, ?_, ?_⟩
  · unfold date
    split
    · rename_i h
      rwa [h]
    · exact le_rfl
  · intro h
    exact if_neg h.ne

def weights (t : ℝ) (k j : Marks N) := s.weight (date d t k) j
end Sectors

#print axioms Sectors
#print axioms Sectors.ψ
#print axioms Sectors.weight
#print axioms Sectors.mass
#print axioms Sectors.miss
#print axioms Sectors.admissible
#print axioms Sectors.weights
end SixBirdsBH.Replica.Gravitational.Launch
