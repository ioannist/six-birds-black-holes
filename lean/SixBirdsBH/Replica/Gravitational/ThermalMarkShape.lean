import SixBirdsBH.Replica.Gravitational.ThermalMarkMass

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open ThermalWindow
variable {κ x y s a : ℝ} {i : ℕ} {ι : Type*} {l : Filter ι} {m S X Y : ι → ℝ}

theorem continuous_G : Continuous G := by
  let f (z : ℝ) : ℂ := 2+(z:ℂ)*Complex.I
  have he : G = fun x => Complex.normSq (Complex.Gamma (f x)) :=
    funext fun _ => (vertical _).symm
  have hg : Continuous (fun x => Complex.Gamma (f x)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    have hp : 0 < (f x).re := by simp [f]
    exact (regular hp).comp (by unfold f;fun_prop : ContinuousAt f x)
  rw [he]
  exact Complex.continuous_normSq.comp hg

def constant (κ : ℝ) := ((8*π)^3 * 2 * π / 6) * exp (-16*κ*π^2)
def size (κ μ s : ℝ) :=
  μ^3 * exp (-(2*π*s)) * constant κ / (normalizer κ μ)^2
def relative (κ μ s x y : ℝ) := vertex κ μ x y / size κ μ s

theorem size_pos (hk : 0 < κ) (hm : 0 < μ) (s : ℝ) : 0 < size κ μ s := by
  have hh : 0 < normalizer κ μ := lt_of_lt_of_le (by positivity) (norm_lower hk hm)
  unfold size constant; positivity

theorem shape (hk : 0 < κ) (hm : 0 < μ) (hx : 0 < x+y) (s : ℝ) :
    relative κ μ s x y =
      ((1/μ^2 + ((x+y)/μ)^2)*2*π*((x+y)/μ)*
        exp (-π*((x-s)+(y-s))) / (1-exp (-(2*π*(x+y)))) * G (x-y) / 6 *
          exp (heat κ μ x y)) / constant κ := by
  have hh : 0 < normalizer κ μ := lt_of_lt_of_le (by positivity) (norm_lower hk hm)
  have hc : 0 < constant κ := by unfold constant;positivity
  have hw : 0 < 1-exp (-(2*π*(x+y))) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  have he : exp (-π*((x-s)+(y-s))) = exp (-π*(x+y))/exp (-(2*π*s)) := by
    rw [← exp_sub];congr 1;ring
  rw [relative,size,vertex,quartet,damp_G hx,he]
  field_simp

theorem heat_limit (κ : ℝ) (hm : Tendsto m l atTop)
    (hx : Tendsto (fun j => X j/m j) l (𝓝 (4*π)))
    (hy : Tendsto (fun j => Y j/m j) l (𝓝 (4*π))) :
    Tendsto (fun j => heat κ (m j) (X j) (Y j)) l (𝓝 (-16*κ*π^2)) := by
  have hv := ((hx.pow 2).add (hy.pow 2)).const_mul κ
  have hw := (tendsto_const_nhds (x := (1:ℝ))).add hm.inv_tendsto_atTop
  have ht := (hv.div (hw.const_mul 2) (by norm_num)).neg
  rw [show -(κ*((4*π)^2+(4*π)^2)/(2*(1+0))) = -16*κ*π^2 by ring] at ht
  refine ht.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop (0:ℝ))] with j hj
  simp only [Pi.div_apply,Pi.inv_apply,heat]
  field_simp; ring

#print axioms continuous_G
#print axioms constant
#print axioms size
#print axioms relative
#print axioms size_pos
#print axioms shape
#print axioms heat_limit
end SixBirdsBH.Replica.Gravitational.ThermalMark
