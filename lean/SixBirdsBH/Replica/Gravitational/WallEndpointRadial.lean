import SixBirdsBH.Replica.Gravitational.WallEndpointPositive

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {x y t s z a b u v lam L K : ℝ}
open BohrThermalEmissionContinuumReturn
variable (hl : 0 < lam)

variable {F G : ℝ → ℝ → ℝ} {M : ℝ} {W : Type*} [MeasurableSpace W]

@[fun_prop] theorem endpoint_meas (lam : ℝ) {f g : W → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun w => endpoint lam (f w) (g w)) :=
  besselA_meas (by unfold effective; fun_prop) hg

@[fun_prop] theorem radialTerm_meas (lam : ℝ) {B d Z V X Y : W → ℝ}
    (hb : Measurable B) (hd : Measurable d) (hz : Measurable Z) (hv : Measurable V)
    (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun w => radialTerm lam (B w) (d w) (Z w) (V w) (X w) (Y w)) := by
  unfold radialTerm argument height
  fun_prop

theorem radial_inner_meas (lam : ℝ) {B d Z X Y : W → ℝ}
    (hb : Measurable B) (hd : Measurable d) (hz : Measurable Z)
    (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun w => ∫ t in Ioi 0, radialTerm lam (B w) (d w) (Z w) t (X w) (Y w)) :=
  measurable_param (volume.restrict (Ioi 0))
    (fun w t => radialTerm lam (B w) (d w) (Z w) t (X w) (Y w))
    (radialTerm_meas lam (hb.comp measurable_fst) (hd.comp measurable_fst)
      (hz.comp measurable_fst) measurable_snd (hx.comp measurable_fst) (hy.comp measurable_fst))

@[fun_prop] theorem radial_meas (lam : ℝ) {B d X Y : W → ℝ}
    (hb : Measurable B) (hd : Measurable d) (hx : Measurable X) (hy : Measurable Y) :
    Measurable (fun w => radial lam (B w) (d w) (X w) (Y w)) :=
  measurable_param (volume.restrict (Ioi 0))
    (fun w z => ∫ t in Ioi 0, radialTerm lam (B w) (d w) z t (X w) (Y w))
    (radial_inner_meas lam (hb.comp measurable_fst) (hd.comp measurable_fst) measurable_snd
      (hx.comp measurable_fst) (hy.comp measurable_fst))

#print axioms endpoint_meas
#print axioms radialTerm_meas
#print axioms radial_inner_meas
#print axioms radial_meas
end SixBirdsBH.Replica.Gravitational.WallInverse
