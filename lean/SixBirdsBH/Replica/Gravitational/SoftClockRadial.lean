import SixBirdsBH.Replica.Gravitational.SoftClockSegment

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators
set_option maxHeartbeats 1500000

open Real

abbrev Cell := ℝ × (ℝ × ℝ)
abbrev plus : Measure ℝ := volume.restrict (Ioi 0)
abbrev cells (b : ℝ) : Measure Cell :=
  (volume.restrict (Ioo 0 b)).prod (plus.prod plus)

def inside (b : ℝ) := Ioo 0 b ×ˢ (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ))
def major (p : Cell) := exp (-p.2.1)*exp (-p.2.2)
def cotan (x : ℝ) := cosh x / sinh x
def radial (b : ℝ) (p : Cell) :=
  exp (-((cotan (p.1/2)+cotan ((b-p.1)/2))*(p.2.1+p.2.2)))

def leftX (p : Cell) := 2 * √(p.2.1*p.2.2) / sinh (p.1/2)
def rightX (b : ℝ) (p : Cell) := 2 * √(p.2.1*p.2.2) / sinh ((b-p.1)/2)

theorem legal (b : ℝ) : ∀ᵐ p ∂cells b, p ∈ inside b := by
  refine (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioo.prod
    (measurableSet_Ioi.prod measurableSet_Ioi))).mpr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with d hd
  have hu : ∀ᵐ z ∂plus.prod plus, z ∈ (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)) := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact ⟨hx,hy⟩
  exact hu.mono fun _ hz => ⟨hd,hz⟩

theorem major_int (b : ℝ) : Integrable major (cells b) ∧ (∫ p, major p ∂cells b) = max b 0 := by
  have he : Integrable (fun x : ℝ => exp (-x)) plus := integrableOn_exp_neg_Ioi 0
  have hu : (∫ x, exp (-x) ∂plus) = 1 := integral_exp_neg_Ioi_zero
  have hi : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Ioo 0 b)) :=
    integrableOn_const (measure_Ioo_lt_top.ne)
  have heq : major = fun p : Cell => 1 * (exp (-p.2.1)*exp (-p.2.2)) := by
    funext p
    rw [one_mul];rfl
  rw [heq]
  refine ⟨hi.mul_prod (he.mul_prod he),?_⟩
  unfold cells
  rw [integral_prod_mul (fun _ : ℝ => (1:ℝ)) (fun z : ℝ × ℝ => exp (-z.1)*exp (-z.2)),
    integral_prod_mul (fun x : ℝ => exp (-x)) (fun y : ℝ => exp (-y)),hu,integral_const]
  simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal']

theorem cotan_ge {x : ℝ} (hx : 0 < x) : 1 ≤ cotan x := by
  rw [cotan,one_le_div (sinh_pos_iff.mpr hx)]
  exact sub_nonneg.mp ((cosh_sub_sinh x).symm ▸ (exp_pos (-x)).le)

theorem price_cell {b : ℝ} {p : Cell} (hp : p ∈ inside b) :
    0 < leftX p ∧ 0 < rightX b p ∧ radial b p ≤ major p := by
  have hd : 0 < p.1/2 := half_pos hp.1.1
  have hj : 0 < (b-p.1)/2 := half_pos (sub_pos.mpr hp.1.2)
  have hx : 0 < p.2.1 := hp.2.1
  have hy : 0 < p.2.2 := hp.2.2
  refine ⟨div_pos (by positivity) (sinh_pos_iff.mpr hd),
    div_pos (by positivity) (sinh_pos_iff.mpr hj),?_⟩
  rw [radial,major,← Real.exp_add,Real.exp_le_exp]
  linarith [le_mul_of_one_le_left (add_pos hx hy).le
    (show 1 ≤ cotan (p.1/2) + cotan ((b-p.1)/2) by linarith [cotan_ge hd,cotan_ge hj])]

theorem radial_meas (b : ℝ) : Measurable (radial b) := by
  unfold radial cotan
  fun_prop

#print axioms legal
#print axioms major_int
#print axioms cotan_ge
#print axioms price_cell
#print axioms radial_meas
end SixBirdsBH.Replica.Gravitational.SoftClock
