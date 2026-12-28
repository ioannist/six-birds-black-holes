import SixBirdsBH.Replica.Gravitational.ThermalMarkBody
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

variable {α : ℝ} {g : Grades H} {x y : H} {m : Meter g α} {b : Body m}
variable {c : Cell H} {a : Polar c.b}

theorem Meter.grade_bound (m : Meter g α) (hx : x ∈ g.row n) :
    m.T x ∈ g.row n ∧ ‖m.T x‖ ≤ 4*‖x‖ := by
  rw [m.grade hx]
  refine ⟨Submodule.smul_of_tower_mem _ _ (m.test.reduce hx),?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (damp_pos m.pos _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (damp_one m.pos _)).trans (m.test.norm_Y hx)

theorem Body.test_bound (b : Body m) (x : H) : ‖m.T x‖ ≤ 4*‖x‖ := by
  obtain ⟨f,hf,ht⟩ := b.core x
  apply le_of_tendsto_of_tendsto (b.tested.continuousAt.tendsto.comp ht |>.norm) (ht.norm.const_mul 4)
  exact Eventually.of_forall fun i => g.bound _ (hf i) (fun _ _ _ hu => m.grade_bound hu) (by norm_num)

/-- A sector identification before and after releasing the preparation.
The initial vector in the odd right cell has no matter vacuum there. -/
structure Match (a : Polar c.b) (m : Meter g α) : Prop where
  inside : ∀ i, c.b.row i ≤ g.row i
  extra : ∀ u ∈ c.b.row 0, c.r.Q 0 u = u
  bare : ∀ u ∈ c.b.row 0, m.test.Q 0 u = 0
  same : ∀ i ≠ 0, ∀ u ∈ c.b.row i, c.r.Q i u = m.test.Q i u
  disjoint : ∀ u ∈ c.b.row 0, inner ℂ u (a.W c.b.e) = 0

namespace Match

theorem eq (d : Match a m) (hn : n ≠ 0) (hx : x ∈ c.b.row n) :
    c.r.Y x = m.test.Y x := by
  have hh := c.r.right hx
  rw [d.same n hn _ (c.r.stay hx)] at hh
  have hr := m.test.left (d.inside n (c.r.stay hx))
  rw [hh] at hr
  simp only [Resolve.Y,LinearMap.smul_apply,LinearMap.sub_apply,hr]

theorem vacuum (d : Match a m) : m.T c.b.e = 0 := by
  have hi := d.inside _ c.b.start
  rw [m.grade hi,m.test.zero hi (d.bare _ c.b.start),smul_zero]

theorem price (d : Match a m) (hx : x ∈ c.b.cap D) :
    ‖c.r.Y x - m.test.Y x‖ ≤ ‖a.W c.b.e - x‖ := by
  obtain ⟨f,hf,rfl⟩ := c.b.toGrades.split hx
  rw [map_sum,map_sum,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos D))
      (fun i _ hi => sub_eq_zero.mpr (d.eq hi (hf i))),
    c.r.one (hf 0) (d.extra _ (hf 0)),
    m.test.zero (d.inside 0 (hf 0)) (d.bare _ (hf 0)),sub_zero,norm_sub_rev]
  let z := ∑ i ∈ Finset.range (D+1), f i
  have he : inner ℂ (f 0) (z - a.W c.b.e) = inner ℂ (f 0) (f 0) := by
    unfold z
    rw [inner_sub_right,d.disjoint _ (hf 0),sub_zero,inner_sum]
    exact Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos D))
       (fun i _ hi => c.b.perp (Ne.symm hi) (hf 0) (hf i))
  have hi := norm_inner_le_norm (𝕜 := ℂ) (f 0) (z-a.W c.b.e)
  rw [he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _),sq] at hi
  by_cases hu : f 0 = 0
  · rw [hu,norm_zero]; exact norm_nonneg _
  exact le_of_mul_le_mul_left hi (norm_pos_iff.mpr hu)

theorem initial (d : Match a m) (b : Body m) (hx : x ∈ c.b.cap D) :
    ‖m.T (a.W c.b.e) - a.W c.b.e‖ ≤
      6 * ‖a.W c.b.e - x‖ + α*D*4*‖x‖ + ‖c.r.Y x - x‖ := by
  have hu : c.b.cap D ≤ g.cap D := iSup_mono fun i => d.inside i
  have ht := m.close (hu hx)
  have he := b.test_bound (a.W c.b.e - x)
  rw [map_sub] at he
  let v := a.W c.b.e
  have h1 := norm_sub_le_norm_sub_add_norm_sub (m.T v) (m.T x) v
  have h2 := norm_sub_le_norm_sub_add_norm_sub (m.T x) (m.test.Y x) v
  have h3 := norm_sub_le_norm_sub_add_norm_sub (m.test.Y x) (c.r.Y x) v
  have h4 := norm_sub_le_norm_sub_add_norm_sub (c.r.Y x) x v
  rw [norm_sub_rev (m.test.Y x) (c.r.Y x)] at h3
  rw [norm_sub_rev x v] at h4
  linarith [d.price hx]
end Match

#print axioms Meter.grade_bound
#print axioms Body.test_bound
#print axioms Match.eq
#print axioms Match.vacuum
#print axioms Match.price
#print axioms Match.initial
end SixBirdsBH.Replica.Gravitational.ThermalMark
