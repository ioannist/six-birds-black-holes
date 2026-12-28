import SixBirdsBH.Replica.Gravitational.ThermalWindowFloor

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalWindow
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {x y s t ν ω T : ℝ}

namespace Family
variable (d : Family)

def side (ν : ℝ) : Set ℝ := {s | 0 < s ∧ 0 < s^2-4*d.phi*ν}

def plus (ν : ℝ) := ∫⁻ s in d.side ν, ENNReal.ofReal (d.down s (d.low ν s))
def minus (ν : ℝ) := ∫⁻ s in d.side ν, ENNReal.ofReal (d.up s (d.low ν s))
def response (ν : ℝ) := if 0 ≤ ν then d.plus ν else d.minus (-ν)

theorem side_meas (ν : ℝ) : MeasurableSet (d.side ν) := by
  exact (measurableSet_lt measurable_const measurable_id').inter
    (measurableSet_lt measurable_const (by fun_prop : Measurable (fun s : ℝ => s^2-4*d.phi*ν)))

theorem detailed (hν : 0 < ν) :
    d.response ν = ENNReal.ofReal (exp (-d.β*ν)) * d.response (-ν) := by
  rw [response,response,if_pos hν.le,if_neg (by linarith : ¬ 0 ≤ -ν),neg_neg,plus,minus,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (d.side_meas ν) ?_
  intro s hs
  dsimp only
  rw [d.kms,d.real_gap hs.2.le,ENNReal.ofReal_mul (exp_pos _).le]

theorem response_ge (hv : ν ∈ Set.Icc (1/2:ℝ) (7/2)) :
    ENNReal.ofReal d.base ≤ d.response ν := by
  have hm := d.pos
  have hb := d.base_pos
  have hsub : d.window ⊆ d.side ν :=
    fun s hs => ⟨by linarith [(d.in_window hs).1],(d.strip hs hv).1⟩
  have he : (∫⁻ _s in d.window, ENNReal.ofReal (d.base / √d.μ)) =
      ENNReal.ofReal d.base := by
    rw [setLIntegral_const,window,Real.volume_Icc,add_sub_cancel_left,
      ← ENNReal.ofReal_mul (by positivity),div_mul_cancel₀ _ (by positivity)]
  rw [response,if_pos (show 0 ≤ ν by linarith [hv.1]),plus,← he]
  exact le_trans (setLIntegral_mono' measurableSet_Icc
    (fun s hs => ENNReal.ofReal_le_ofReal (d.on_strip hs hv)))
    (lintegral_mono' (Measure.restrict_mono hsub le_rfl) (fun _ => le_rfl))

end Family

#print axioms Family.side
#print axioms Family.plus
#print axioms Family.minus
#print axioms Family.response
#print axioms Family.side_meas
#print axioms Family.detailed
#print axioms Family.response_ge
end SixBirdsBH.Replica.Gravitational.ThermalWindow
