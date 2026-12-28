import SixBirdsBH.Singularity.RetirementArea

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Area
variable {A B : ℝ → ℝ} {a b x y r : ℝ}

theorem limit {l : Filter ℝ} (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b))
    (hf : ∀ᶠ u in l, 0 ≤ A u ∧ 0 ≤ B u) (hx : At a b x) :
    Tendsto (fun u => root (A u) (B u)) l (𝓝 x) := by
  have hn := zero_lt_one.trans_le hx.1
  let D := fun u => (A u-a)/x+(B u-b)/x^2
  have hd : Tendsto D l (𝓝 0) := by
    simpa [D] using (((ha.sub_const a).div_const x).add ((hb.sub_const b).div_const (x^2)))
  rw [tendsto_iff_dist_tendsto_zero]
  have hi : Tendsto (fun u => |D u|) l (𝓝 0) := by simpa using hd.abs
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hi
  filter_upwards [hf] with u hu
  have hs := solves hu.1 hu.2
  have hp := floor hu.1 hu.2 hs.1 hx.1
  rw [Real.dist_eq, show D u = _ from (sub hs hx).symm,abs_mul,abs_of_pos (zero_lt_one.trans_le hp)]
  exact le_mul_of_one_le_right (abs_nonneg _) hp

theorem vary {l : Filter ℝ} {X Y : ℝ → ℝ}
    (ha : Tendsto A l (𝓝 a)) (hb : Tendsto B l (𝓝 b))
    (hu : Tendsto X l (𝓝 x)) (hv : Tendsto Y l (𝓝 y)) (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun s => factor (A s) (B s) (X s) (Y s)) l (𝓝 (factor a b x y)) := by
  have hh := hu.mul hv
  exact ((ha.div hh (mul_pos hx hy).ne').const_add 1).add
    ((hb.mul (hu.add hv)).div (hh.pow 2) (pow_ne_zero _ (mul_pos hx hy).ne'))

def branch (A B : ℝ → ℝ) (r : ℝ) := root (A r) (B r)
theorem rate (ha : HasDerivAt A a r) (hb : HasDerivAt B b r) (hp : 0 < A r) (hq : 0 < B r) :
    HasDerivAt (branch A B) ((a/(branch A B r)+b/(branch A B r)^2) /
      factor (A r) (B r) (branch A B r) (branch A B r)) r := by
  let X := branch A B
  have hs : At (A r) (B r) (X r) := solves hp.le hq.le
  have hh : ∀ᶠ s in 𝓝 r, 0 ≤ A s ∧ 0 ≤ B s := by
    filter_upwards [ha.continuousAt.eventually (lt_mem_nhds hp),
      hb.continuousAt.eventually (lt_mem_nhds hq)] with s h₁ h₂
    exact ⟨le_of_lt h₁,le_of_lt h₂⟩
  have hx : Tendsto X (𝓝 r) (𝓝 (X r)) := limit ha.continuousAt hb.continuousAt hh hs
  have h₀ := zero_lt_one.trans_le hs.1
  have hf := vary ha.continuousAt hb.continuousAt hx tendsto_const_nhds h₀ h₀
  have hz := zero_lt_one.trans_le (floor hp.le hq.le hs.1 hs.1)
  rw [hasDerivAt_iff_tendsto_slope] at ha hb ⊢
  refine (((ha.div_const (X r)).add (hb.div_const ((X r)^2))).div
    (hf.mono_left nhdsWithin_le_nhds) hz.ne').congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hh] with s h
  have hy : At (A s) (B s) (X s) := solves h.1 h.2
  have hn := zero_lt_one.trans_le (floor h.1 h.2 hy.1 hs.1)
  simp only [Pi.div_apply,Pi.add_apply,slope_def_field]
  rw [div_eq_iff hn.ne']
  change _ = (X s-X r)/(s-r)*_
  rw [div_mul_eq_mul_div,sub hy hs]
  ring
end Area

#print axioms Area.limit
#print axioms Area.vary
#print axioms Area.rate
end SixBirdsBH.Singularity.Retirement
