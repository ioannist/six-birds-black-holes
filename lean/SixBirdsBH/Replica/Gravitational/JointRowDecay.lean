import SixBirdsBH.Replica.Gravitational.JointRowCeilings

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Joint
open Matrix Filter MeasureTheory MeasureTheory.Measure SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Topology ComplexConjugate Matrix.Norms.L2Operator
set_option maxHeartbeats 650000


open Real
variable {c L M B Ω : ℝ} {T : Type*} {l : Filter T} {A J₀ d K : T → ℝ}

/-- Only the explicit dyadic schedule, certified energy mesh and
dimension appear. Supplying the price limit would beg the question. -/
structure Schedule (l : Filter T) (c L : ℝ) (A J₀ d K : T → ℝ) : Prop where
  dimension : Tendsto A l atTop
  positive : 0 < c
  stage : ∀ᶠ i in l, 1 ≤ J₀ i ∧ J₀ i ≤ log (A i)
  mesh : ∀ᶠ i in l, 0 ≤ d i ∧ d i ≤ diameter L (head c (A i) (J₀ i)) (A i)
  count : ∀ᶠ i in l, K i = J₀ i * head c (A i) (J₀ i)

variable (s : Schedule l c L A J₀ d K)
include s
namespace Schedule

theorem upper :
    ∀ᶠ i in l, 1 ≤ K i ∧ K i * d i ^ 2 ≤ 4 * L^2 * exp (-log (log (A i))) := by
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp s.dimension)
  filter_upwards [s.stage,s.mesh,s.count,grows s.dimension s.positive,
    ht.eventually (eventually_ge_atTop (48*c))] with i hj hm hk hh hy
  rw [hk]
  have h₁ : 1 ≤ head c (A i) (J₀ i) := head_one hj.1
  refine ⟨one_le_mul_of_one_le_of_one_le hj.1 h₁,?_⟩
  have hr := head_half s.positive hh.1 hj.1 hj.2 hh.2.1 hy hh.2.2.2
  exact mesh_price hh.1 hj.1 hj.2 (zero_lt_one.trans_le h₁)
    (hr.trans (half_le_self (by linarith [hh.1])))
    (log_head s.positive hh.1 hj.1 hh.2.1 hh.2.2.1) hh.2.2.2 hm.1 hm.2

theorem product : Tendsto (fun i => K i * d i ^ 2) l (𝓝 0) := by
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp s.dimension)
  have he := (tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul (4*L^2)
  rw [mul_zero] at he
  exact squeeze_zero' (s.upper.mono fun i hi =>
    mul_nonneg (le_trans zero_le_one hi.1) (sq_nonneg _)) (s.upper.mono fun i hi => hi.2) he

theorem vanishes : Tendsto d l (𝓝 0) := by
  have hs : Tendsto (fun i => d i^2) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun i => sq_nonneg _) (s.upper.mono fun i hi =>
      le_mul_of_one_le_left (sq_nonneg _) hi.1) s.product
  have ht := hs.sqrt
  rw [sqrt_zero] at ht
  exact ht.congr' (s.mesh.mono fun _ hi => sqrt_sq hi.1)

theorem final_price (M B Ω : ℝ) :
    Tendsto (fun i => scaleCost M B Ω (d i) (K i)) l (𝓝 0) := by
  have ht := (((s.vanishes.div_const Ω).const_mul 6).add
    ((s.product.div_const (Ω^2)).const_mul 4)).const_mul ((1+M)*B)
  simp only [zero_div,mul_zero,add_zero] at ht
  exact ht.congr (fun i => by simp only [scaleCost,div_pow];ring)

end Schedule

#print axioms Schedule.upper
#print axioms Schedule.product
#print axioms Schedule.vanishes
#print axioms Schedule.final_price
end SixBirdsBH.Replica.Gravitational.Joint
