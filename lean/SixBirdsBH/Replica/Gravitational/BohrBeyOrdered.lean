import SixBirdsBH.Replica.Gravitational.BohrSpectralQuantiles

/-! The ordered β=2 Gibbs weight of Bourgade–Erdős–Yau, equation (2.2). -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.BohrBeyOrdered
open MeasureTheory Set BohrSpectralQuantiles
open scoped ENNReal

private def pairs (D : ℕ) :=
  (Finset.univ : Finset (Fin D × Fin D)).filter (fun p => p.1 < p.2)

def energy {D : ℕ} (V : ℝ → ℝ) (x : Fin D → ℝ) :=
  (∑ i, V (x i) / 2) - (1/(D:ℝ)) * ∑ p ∈ pairs D, Real.log (x p.2 - x p.1)

/-- For every ordered point the published β=2 density is exactly the
project's Vandermonde density, with the same unnormalized mass. -/
theorem eq22_weight {D : ℕ} (hD : 0 < D) (V : ℝ → ℝ)
    {x : Fin D → ℝ} (hx : StrictMono x) :
    Real.exp (-2*(D:ℝ)*energy V x) = bohrRawDensityWeight V x := by
  have hd : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hg (p : Fin D × Fin D) (hp : p ∈ pairs D) : 0 < x p.2-x p.1 :=
    sub_pos.mpr (hx (Finset.mem_filter.mp hp).2)
  have he : -2*(D:ℝ)*energy V x = -(D:ℝ)*(∑ i, V (x i)) +
      ∑ p ∈ pairs D, 2 * Real.log (x p.2-x p.1) := by
    unfold energy
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    field_simp
    ring
  rw [he, Real.exp_add, Real.exp_sum, bohrRawDensityWeight, bohr_raw_vandermonde_ordered x hx]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [two_mul, Real.exp_add, Real.exp_log (hg p hp), pow_two]

/-- Normalize the literal ordered Gibbs density by the same partition
function used in the public hard-wall conditioning theorem. -/
theorem eq22_law {D : ℕ} (hD : 0 < D) (V : ℝ → ℝ) :
    let chamber := {x : Fin D → ℝ | StrictMono x}
    let w := (volume.restrict chamber).withDensity
      (fun x => ENNReal.ofReal (Real.exp (-2*(D:ℝ)*energy V x)))
    (w univ)⁻¹ • w = bohrGlobalRawLaw D V := by
  intro chamber w
  have hw : w = bohrGlobalRawWeight D V := by
    unfold w bohrGlobalRawWeight
    apply withDensity_congr_ae
    have hm : MeasurableSet chamber := by
      have hh : chamber = ⋂ i : Fin D, ⋂ j : Fin D, ⋂ _h : i < j, {x | x i < x j} := by
        ext x
        simp [chamber,StrictMono]
      rw [hh]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [eq22_weight hD V hx]
  rw [hw]
  rfl

/-- Equality between the cutoff in Theorem 2.4 at ξ=1/3 and the
per-slot radius consumed by the hard-wall transfer. -/
theorem eq211_radius {D : ℕ} (i : Fin D) :
    (D:ℝ)^(-(2/3:ℝ)+1/3) *
      ((min (i.val+1) (D+1-(i.val+1)) : ℕ):ℝ)^(-(1/3):ℝ) =
      bohrRawRigidityRadius i := by
  rw [show D+1-(i.val+1) = D-i.val by omega,
    show -(2/3:ℝ)+1/3 = -(1/3:ℝ) by norm_num]
  rfl


/-- BEY's left-edge location after reflection has cumulative mass (i+1)/D
in the reflected density, including the terminal rank. -/
theorem reflected_classical_rank {lam : ℝ} (hl : 0 < lam) {D : ℕ} (i : Fin D) :
    let a := bohrRawRadius lam
    let scale := bohrRawQEdgeScale lam
    ∃ γ ∈ Icc 0 (2*a*scale),
      (∫ y in 0..γ, bohrReflectedQDensity lam y) = (i.val+1:ℝ)/D := by
  intro a scale
  have hs : 0 < scale := (bohr_raw_q_reflected_edge hl).1
  have hD : 0 < (D:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  let p := (i.val+1:ℝ)/D
  have hp : p ∈ Icc 0 1 := ⟨by dsimp [p]; positivity,
    (div_le_one hD).mpr (by exact_mod_cast i.isLt)⟩
  have hpinv : 1-p ∈ Icc 0 1 := ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
  let x := quantile hl hpinv
  have h := quantile_spec hl hpinv
  change |x| ≤ a ∧ cumulative lam x = 1-p at h
  have hbounds := abs_le.mp h.1
  have hγ : scale*(a-x) ∈ Icc 0 (2*a*scale) := by
    refine ⟨mul_nonneg hs.le (sub_nonneg.mpr hbounds.2),?_⟩
    rw [mul_comm (2*a) scale]
    exact mul_le_mul_of_nonneg_left (by linarith [hbounds.1]) hs.le
  refine ⟨scale*(a-x),hγ,?_⟩
  rw [reflected_mass hl,h.2,sub_sub_cancel]

#print axioms reflected_classical_rank
#print axioms eq22_weight
#print axioms eq22_law
#print axioms eq211_radius

end SixBirdsBH.Replica.Gravitational.BohrBeyOrdered
