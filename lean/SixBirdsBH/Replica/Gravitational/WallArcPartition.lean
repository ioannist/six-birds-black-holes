import SixBirdsBH.Replica.Gravitational.WallArcQuantiles

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

def width (i : Fin D) := cut hl hd (i.val+1) - cut hl hd i.val
def cell (f : ℝ → ℝ) (i : Fin D) :=
  ∫ x in cut hl hd i.val..cut hl hd (i.val+1), f x * bohrRawQDensity lam x

theorem widths : ∑ i, width hl hd i = 2*bohrRawRadius lam := by
  rw [show (∑ i, width hl hd i) =
    ∑ i ∈ Finset.range D, (cut hl hd (i+1)-cut hl hd i) from
    Fin.sum_univ_eq_sum_range (fun i => cut hl hd (i+1)-cut hl hd i) D,
    Finset.sum_range_sub,cut_last,cut_zero]
  ring

theorem cells (hf : Continuous f) :
    ∑ i, cell hl hd f i = ∫ x, f x ∂(qLaw hl : Measure ℝ) := by
  let G (x : ℝ) := f x * bohrRawQDensity lam x
  have hc : Continuous G := hf.mul (density_cont hl)
  have he : (∑ i, cell hl hd f i) =
      ∑ i ∈ Finset.range D, ∫ x in cut hl hd i..cut hl hd (i+1), G x :=
    Fin.sum_univ_eq_sum_range (fun i => ∫ x in cut hl hd i..cut hl hd (i+1), G x) D
  have ha := (bohr_raw_radius_lt_wall hl).1
  rw [he,intervalIntegral.sum_integral_adjacent_intervals
    (a := cut hl hd) (fun i _ => hc.intervalIntegrable _ _),cut_zero,cut_last,
    intervalIntegral.integral_of_le (by linarith : -bohrRawRadius lam ≤ bohrRawRadius lam),
    Measure.restrict_congr_set Ioc_ae_eq_Icc,density_expectation hl]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  unfold G
  rw [(bohr_raw_q_density_support hl).2 (le_of_not_ge (fun h => hx (abs_le.mp h))),mul_zero]

theorem on_cell (i : Fin D) {x : ℝ} (hx : x ∈ Icc (cut hl hd i.val) (cut hl hd (i.val+1))) :
    |x| ≤ bohrRawRadius lam ∧ |classicalLocation hl i-x| ≤ width hl hd i := by
  rw [←cut_classical hl hd]
  exact ⟨abs_le.mpr ⟨(cut_mem hl hd _).1.trans hx.1,hx.2.trans (cut_mem hl hd _).2⟩,
    by rw [abs_of_nonneg (sub_nonneg.mpr hx.2)];exact sub_le_sub_left hx.1 _⟩

#print axioms width
#print axioms cell
#print axioms widths
#print axioms cells
#print axioms on_cell
end SixBirdsBH.Replica.Gravitational.WallInverse
