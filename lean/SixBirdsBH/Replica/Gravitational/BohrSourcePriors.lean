import SixBirdsBH.Replica.Gravitational.BohrThermalEmissionContinuumReturn

/-! Initial Gibbs and energy-selected populations in the fixed-q kinetic return.
The spectral energy, dimension and before-input selection all belong to one draw. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational
open Finset Set Real
open BohrThermalEmissionContinuumReturn

namespace BohrSourcePriors

def weight (β Φ lam x : ℝ) := Real.exp (-(β * bohrSpectralEnergy Φ lam x))

theorem weight_bounds {β Φ lam : ℝ} (hb : 0 ≤ β) (hΦ : 0 < Φ) (hl : 0 < lam)
    {x : ℝ} (hx : x ∈ Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    Real.exp (-(β / (Φ * lam ^ 2))) ≤ weight β Φ lam x ∧ weight β Φ lam x ≤ 1 := by
  have hq : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hl)
  have ha : 0 < bohrRawRadius lam := div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq))
  have hlower : -1 ≤ x / bohrRawRadius lam := (le_div_iff₀ ha).mpr (by simpa using hx.1)
  have hupper : x / bohrRawRadius lam ≤ 1 := (div_le_iff₀ ha).mpr (by simpa using hx.2)
  have hd : 0 < 2 * Φ * lam ^ 2 := by positivity
  have hE : 0 ≤ bohrSpectralEnergy Φ lam x := div_nonneg (by linarith) hd.le
  have hcap : bohrSpectralEnergy Φ lam x ≤ 1/(Φ*lam^2) := by
    unfold bohrSpectralEnergy
    apply (div_le_iff₀ hd).mpr
    rw [show 1 / (Φ * lam ^ 2) * (2 * Φ * lam ^ 2) = 2 by field_simp]
    linarith
  constructor
  · apply Real.exp_le_exp.mpr
    rw [div_eq_mul_one_div β]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hcap hb)
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb hE))

/-- The selected Gibbs populations on the actual finite sample. An energy band
may be empty on a particular draw; the assertion below is on its positive mass
domain. The full thermal prior has a deterministic floor on every draw. -/
def population {D : ℕ} (w : Fin D → ℝ) (s : Finset (Fin D)) (i : Fin D) :=
  if i ∈ s then w i / ∑ j ∈ s, w j else 0

theorem normalized_selection {D : ℕ} (w : Fin D → ℝ) (s : Finset (Fin D))
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) {floor : ℝ}
    (hfloor : 0 < floor) (hZ : floor ≤ ∑ j ∈ s, w j) :
    (∑ i, population w s i) = 1 ∧ ∀ i, 0 ≤ population w s i ∧ population w s i ≤ 1/floor := by
  have hpos := hfloor.trans_le hZ
  constructor
  · simp [population, Finset.sum_ite_mem, ← Finset.sum_div, hpos.ne']
  · intro i
    by_cases h : i ∈ s
    · simp only [population,if_pos h]
      exact ⟨div_nonneg (hw i).1 hpos.le,
        (div_le_div_of_nonneg_right (hw i).2 hpos.le).trans (one_div_le_one_div_of_le hfloor hZ)⟩
    · simp [population,h,hfloor.le]

theorem thermal_prior {D : ℕ} (hD : 0 < D) {β Φ lam : ℝ}
    (hb : 0 ≤ β) (hΦ : 0 < Φ) (hl : 0 < lam)
    (z : Fin D → Icc (-bohrRawRadius lam) (bohrRawRadius lam)) :
    let w := fun i => weight β Φ lam (z i)
    let zmin := Real.exp (-(β / (Φ * lam^2)))
    (D : ℝ) * zmin ≤ ∑ i, w i ∧
    (∑ i, population w univ i) = 1 ∧
    ∀ i, 0 ≤ population w univ i ∧ population w univ i ≤ 1/((D : ℝ)*zmin) := by
  intro w zmin
  have hz : 0 < zmin := Real.exp_pos _
  have bound (i) := weight_bounds hb hΦ hl (z i).2
  have hsum : (D : ℝ)*zmin ≤ ∑ i, w i := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=univ) (fun i _ => (bound i).1)
  exact ⟨hsum,normalized_selection w univ (fun i => ⟨(Real.exp_pos _).le,(bound i).2⟩)
    (mul_pos (by exact_mod_cast hD) hz) hsum⟩

/-- Same-draw band conditioning. A proportion p of energies in the band
suffices for the uniform point-mass price, before any coupling is read. -/
theorem band_prior {D : ℕ} (hD : 0 < D) {β Φ lam : ℝ}
    (hb : 0 ≤ β) (hΦ : 0 < Φ) (hl : 0 < lam)
    (z : Fin D → Icc (-bohrRawRadius lam) (bohrRawRadius lam))
    (a b p : ℝ) (hp : 0 < p) :
    let E := fun i => bohrSpectralEnergy Φ lam (z i)
    let s := univ.filter (fun i => E i ∈ Icc a b)
    let w := fun i => weight β Φ lam (z i)
    let zmin := Real.exp (-(β / (Φ * lam^2)))
    (D : ℝ)*p ≤ s.card →
      ((D : ℝ)*p)*zmin ≤ ∑ j ∈ s, w j ∧
      (∑ i, population w s i) = 1 ∧
      ∀ i, 0 ≤ population w s i ∧ population w s i ≤ 1/((D : ℝ)*(p*zmin)) := by
  intro E s w zmin hs
  have hz : 0 < zmin := Real.exp_pos _
  have bound (i) := weight_bounds hb hΦ hl (z i).2
  have hsum : (s.card : ℝ)*zmin ≤ ∑ j ∈ s, w j := by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=s) (fun i _ => (bound i).1)
  have lower := (mul_le_mul_of_nonneg_right hs hz.le).trans hsum
  refine ⟨lower,?_⟩
  rw [← mul_assoc]
  exact normalized_selection w s (fun i => ⟨(Real.exp_pos _).le,(bound i).2⟩)
    (mul_pos (mul_pos (by exact_mod_cast hD) hp) hz) lower

end BohrSourcePriors
end SixBirdsBH.Replica.Gravitational
#print axioms SixBirdsBH.Replica.Gravitational.BohrSourcePriors.weight_bounds
#print axioms SixBirdsBH.Replica.Gravitational.BohrSourcePriors.normalized_selection
#print axioms SixBirdsBH.Replica.Gravitational.BohrSourcePriors.thermal_prior

#print axioms SixBirdsBH.Replica.Gravitational.BohrSourcePriors.band_prior
