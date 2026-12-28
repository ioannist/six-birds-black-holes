import SixBirdsBH.Singularity.RetirementConfined

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Pre
open Real
variable {Y : Type*} [TopologicalSpace Y] {s L : ℝ}

/-- Future causal directions of unit auxiliary norm over
a compact part of a smooth temporal slab. The three
functions are the multiplier pairing, time covector
and multiplier deformation on that direction. -/
structure UnitPatch (Y : Type*) [TopologicalSpace Y] where
  S : Set Y
  compact : IsCompact S
  E : Y → ℝ
  T : Y → ℝ
  D : Y → ℝ
  e : ContinuousOn E S
  t : ContinuousOn T S
  d : ContinuousOn D S
  energy : ∀ y ∈ S, 0 < E y
  time : ∀ y ∈ S, 0 < T y

namespace UnitPatch
variable (j : UnitPatch Y)

theorem prices :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ y ∈ j.S, |j.D y| ≤ A*j.E y*j.T y ∧ 1 ≤ A*j.E y := by
  have hc : ContinuousOn (fun y => |j.D y|/(j.E y*j.T y)) j.S :=
    j.d.abs.div (j.e.mul j.t) (fun y hy => (mul_pos (j.energy y hy) (j.time y hy)).ne')
  have hf : ContinuousOn (fun y => 1/j.E y) j.S :=
    continuousOn_const.div j.e (fun y hy => (j.energy y hy).ne')
  obtain ⟨K,hK⟩ := j.compact.bddAbove_image hc
  obtain ⟨P,hP⟩ := j.compact.bddAbove_image hf
  let A := max 0 (max K P)
  refine ⟨A,le_max_left _ _,fun y hy => ?_⟩
  have ha : K ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hb : P ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  rw [mul_assoc]
  exact ⟨(div_le_iff₀ (mul_pos (j.energy y hy) (j.time y hy))).mp
      ((hK ⟨y,hy,rfl⟩).trans ha),
    (div_le_iff₀ (j.energy y hy)).mp ((hP ⟨y,hy,rfl⟩).trans hb)⟩

def Installed (s L : ℝ) (E t n : ℝ → ℝ) :=
  ∀ x ∈ Ico s L, ∃ y ∈ j.S, 0 < n x ∧ E x = j.E y*n x ∧
    HasDerivAt t (j.T y*n x) x ∧ HasDerivAt E (j.D y*n x^2) x

theorem bounded {E t n : ℝ → ℝ} {T : ℝ} (hi : j.Installed s L E t n)
    (ht : ∀ x ∈ Ico s L, t x ≤ T) :
    ∃ A, ∀ x ∈ Ico s L, E x ≤ A ∧ n x ≤ A := by
  obtain ⟨C,hC,hc⟩ := j.prices
  let F := E s*exp (C*(T-t s))
  refine ⟨max F (C*F),fun x hx => ?_⟩
  have hh : Icc s x ⊆ Ico s L := fun y hy => ⟨hy.1,hy.2.trans_lt hx.2⟩
  have he : E x ≤ F := by
    refine finite_slab hx.1 hC ?_ (ht x hx) ?_
    · intro z hz
      obtain ⟨y,hy,hn,hu,_⟩ := hi _ (hh hz)
      exact hu.symm ▸ mul_pos (j.energy _ hy) hn
    intro z hz
    obtain ⟨y,hy,hn,hu,h₁,h₂⟩ := hi _ (hh hz)
    refine ⟨_,_,h₂,h₁,?_⟩
    rw [hu,abs_mul,abs_of_nonneg (sq_nonneg (n z))]
    exact (mul_le_mul_of_nonneg_right (hc _ hy).1 (sq_nonneg _)).trans_eq (by ring)
  obtain ⟨y,hy,hn,hu,_⟩ := hi _ hx
  have hv : n x ≤ C*E x := by
    rw [hu,← mul_assoc]
    exact le_mul_of_one_le_left hn.le (hc y hy).2
  exact ⟨he.trans (le_max_left _ _),
    (hv.trans (mul_le_mul_of_nonneg_left he hC)).trans (le_max_right _ _)⟩
end UnitPatch
end Pre

#print axioms Pre.UnitPatch.prices
#print axioms Pre.UnitPatch.bounded
end SixBirdsBH.Singularity.Retirement
