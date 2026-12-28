import SixBirdsBH.Replica.Gravitational.WallArcExpansion
import SixBirdsBH.Replica.Gravitational.BohrWardClippedRank

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

def wall (lam : ℝ) :=
  bohrRawWallScale (canonicalHeatQ lam)*bohrRawWallFactor (canonicalHeatQ lam)
def potential (lam : ℝ) := bohrRawPotential (canonicalHeatQ lam)
abbrev law (lam : ℝ) (D : ℕ) :=
  bohrRawSpectrumLaw D (potential lam) (-wall lam) (wall lam)
def order (lam : ℝ) (X : Fin D → ℝ) := ∀ i, |X i| ≤ wall lam

include hl

theorem band_inside : bohrRawRadius lam < wall lam := (bohr_raw_radius_lt_wall hl).2.1

theorem radius_pos : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall hl).1

theorem wall_pos : 0 < wall lam := (radius_pos hl).trans (band_inside hl)

theorem regular : ContDiff ℝ 4 (potential lam) :=
  bohr_raw_potential_contDiff_four (exp_pos _) (exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))

theorem probability (hD : 2 ≤ D) : IsProbabilityMeasure (law lam D) :=
  (bohr_soft_actual_raw_spacing_normalized hD (Real.exp_pos _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))).1

omit hl in
theorem inside (lam : ℝ) (D : ℕ) : ∀ᵐ X ∂law lam D, order lam X := by
  let S := bohrOrderedSpectrum D (-wall lam) (wall lam)
  have he : ∀ᵐ X ∂(volume.restrict S), order lam X :=
    (ae_restrict_mem (bohrOrderedSpectrum_measurable D _ _)).mono fun _ hx i =>
      abs_le.mpr (hx.2 i)
  apply ae_smul_measure
  rw [ae_iff] at he ⊢
  exact withDensity_absolutelyContinuous _ _ he

theorem wall_int (hD : 2 ≤ D) {F : (Fin D → ℝ) → ℝ} (hc : Continuous F) :
    Integrable F (law lam D) := by
  haveI := probability hl hD
  have hm : ∀ᵐ X ∂law lam D, X ∈ box D (-wall lam) (wall lam) :=
    (inside lam D).mono fun _ hx i => abs_le.mp (hx i)
  have he : IntegrableOn F (box D (-wall lam) (wall lam)) (law lam D) :=
    ContinuousOn.integrableOn_compact (box_compact D _ _) hc.continuousOn
  unfold IntegrableOn at he
  rwa [restrict_eq_self_of_ae_mem hm] at he

theorem wall_cost (hd : 0 < D) (hx : order lam X) : cost hl X ≤ 4 * wall lam := by
  have ha := radius_pos hl
  have hw := band_inside hl
  have hd' : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  rw [cost,inv_mul_le_iff₀ (by positivity : 0 < (D:ℝ))]
  have hh (i : Fin D) : |X i - classicalLocation hl i| ≤ wall lam + bohrRawRadius lam :=
    (abs_sub _ _).trans (add_le_add (hx i) (raw_locations hl i).1)
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  nlinarith

#print axioms wall
#print axioms potential
#print axioms law
#print axioms order
#print axioms band_inside
#print axioms radius_pos
#print axioms wall_pos
#print axioms regular
#print axioms probability
#print axioms inside
#print axioms wall_int
#print axioms wall_cost
end SixBirdsBH.Replica.Gravitational.WallInverse
