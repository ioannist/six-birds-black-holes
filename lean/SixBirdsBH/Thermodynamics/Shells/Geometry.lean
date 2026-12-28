import SixBirdsBH.Thermodynamics.Shells.Code
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Independent stationary RN geometry on the actual finite shell code.
The geometric area scale a remains free. Mass solves the RN lapse, not an
entropy/temperature matching equation. A selected positive root is an OUTER
root only under the explicitly proved charge/radius condition. The neutral
family is unconditional once a>0. No evaporation dynamics, temperature sign,
absolute area coefficient or work-term first law is asserted here.
Source construction only; root owns compiler checks and routine repairs. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
open SixBirdsQGGR

namespace SixBirdsBH.Thermodynamics.Shells

variable {K C : ℕ}

/-- Areal radius in G=c=kB=1; a is an independent positive area spacing. -/
def radius (a : ℝ) (s : Sector K C) : ℝ := Real.sqrt (area a s/(4*Real.pi))

def charge (chargeStep : ℝ) (s : Sector K C) : ℝ := chargeStep*s.2.val

def angularMomentum (_s : Sector K C) : ℝ := 0

def rnLapse (M Q x : ℝ) : ℝ := 1-2*M/x+Q^2/x^2

/-- The unique mass obtained by solving f(r)=0 at a nonzero areal radius. -/
def rnMass (r Q : ℝ) : ℝ := r/2+Q^2/(2*r)

def rnInner (r Q : ℝ) : ℝ := Q^2/r

def mass (a chargeStep : ℝ) (s : Sector K C) : ℝ :=
  rnMass (radius a s) (charge chargeStep s)

theorem geometric_area_pos (a : ℝ) (ha : 0<a) (s : Sector K C) : 0<area a s := by
  have hq : 0<quanta s := by simp [quanta]
  exact mul_pos ha (by exact_mod_cast hq)

theorem radius_pos (a : ℝ) (ha : 0<a) (s : Sector K C) : 0<radius a s := by
  apply Real.sqrt_pos.2
  exact div_pos (geometric_area_pos a ha s) (by positivity)

theorem radius_sq (a : ℝ) (ha : 0<a) (s : Sector K C) :
    (radius a s)^2=area a s/(4*Real.pi) := by
  exact Real.sq_sqrt (le_of_lt (div_pos (geometric_area_pos a ha s) (by positivity)))

theorem sphere_area_return (a : ℝ) (ha : 0<a) (s : Sector K C) :
    area a s=4*Real.pi*(radius a s)^2 := by
  rw [radius_sq a ha s]
  field_simp [ne_of_gt Real.pi_pos]

theorem rn_mass_pos (r Q : ℝ) (hr : 0<r) : 0<rnMass r Q := by
  unfold rnMass
  have hq : 0≤Q^2/(2*r) := div_nonneg (sq_nonneg Q) (by positivity)
  linarith

theorem mass_pos (a chargeStep : ℝ) (ha : 0<a) (s : Sector K C) :
    0 < mass a chargeStep s := rn_mass_pos _ _ (radius_pos a ha s)

theorem rn_mass_radius_identity (r Q : ℝ) (hr : 0<r) :
    2*rnMass r Q*r=r^2+Q^2 := by
  unfold rnMass
  field_simp [ne_of_gt hr]
  <;> ring

theorem rn_horizon (r Q : ℝ) (hr : 0<r) : rnLapse (rnMass r Q) Q r=0 := by
  unfold rnLapse rnMass
  field_simp [ne_of_gt hr]
  <;> ring

theorem rn_mass_unique (r Q M : ℝ) (hr : 0<r)
    (h : rnLapse M Q r=0) : M=rnMass r Q := by
  have hh := h
  unfold rnLapse at hh
  field_simp [ne_of_gt hr] at hh
  have hm := rn_mass_radius_identity r Q hr
  apply mul_right_cancel₀ (ne_of_gt hr)
  nlinarith

/-- Clear denominators before discussing roots: x=0 is excluded. -/
theorem rn_lapse_factor (r Q x : ℝ) (hr : 0<r) (hx : x≠0) :
    x^2*rnLapse (rnMass r Q) Q x=(x-r)*(x-rnInner r Q) := by
  unfold rnLapse rnMass rnInner
  field_simp [ne_of_gt hr,hx]
  <;> ring

theorem rn_root_alternatives (r Q x : ℝ) (hr : 0<r) (hx : x≠0)
    (h : rnLapse (rnMass r Q) Q x=0) : x=r ∨ x=rnInner r Q := by
  have hf := rn_lapse_factor r Q x hr hx
  rw [h,mul_zero] at hf
  rcases mul_eq_zero.mp hf.symm with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (sub_eq_zero.mp h)

theorem rn_inner_le (r Q : ℝ) (hr : 0<r) (hQ : |Q|≤r) : rnInner r Q≤r := by
  have hp : 0≤(r-|Q|)*(r+|Q|) :=
    mul_nonneg (sub_nonneg.mpr hQ) (by positivity)
  have hs : Q^2≤r^2 := by nlinarith [sq_abs Q]
  exact (div_le_iff₀ hr).2 (by nlinarith)

theorem rn_inner_lt (r Q : ℝ) (hr : 0<r) (hQ : |Q|<r) : rnInner r Q<r := by
  have hp : 0<(r-|Q|)*(r+|Q|) :=
    mul_pos (sub_pos.mpr hQ) (by positivity)
  have hs : Q^2<r^2 := by nlinarith [sq_abs Q]
  exact (div_lt_iff₀ hr).2 (by nlinarith)

theorem rn_inner_gt (r Q : ℝ) (hr : 0<r) (hQ : r < |Q|) : r < rnInner r Q := by
  have hp : 0<(|Q|-r)*(|Q|+r) :=
    mul_pos (sub_pos.mpr hQ) (by positivity)
  have hs : r^2<Q^2 := by nlinarith [sq_abs Q]
  exact (lt_div_iff₀ hr).2 (by nlinarith)

theorem rn_inner_horizon (r Q : ℝ) (hr : 0<r) (hi : rnInner r Q≠0) :
    rnLapse (rnMass r Q) Q (rnInner r Q)=0 := by
  have hf := rn_lapse_factor r Q (rnInner r Q) hr hi
  simp only [sub_self,mul_zero] at hf
  exact (mul_eq_zero.mp hf).resolve_left (pow_ne_zero 2 hi)

/-- Algebraic outer horizon of this stationary RN lapse: maximal positive root.
The physical RN interpretation is an imported GR recognition, not an Einstein
equation derivation inside this leaf. -/
def IsOuterLapseRoot (M Q r : ℝ) : Prop :=
  0<r ∧ rnLapse M Q r=0 ∧ ∀x,0<x → rnLapse M Q x=0 → x≤r

theorem rn_outer_horizon (r Q : ℝ) (hr : 0<r) (hQ : |Q|≤r) :
    IsOuterLapseRoot (rnMass r Q) Q r := by
  refine ⟨hr,rn_horizon r Q hr,?_⟩
  intro x hx hz
  rcases rn_root_alternatives r Q x hr (ne_of_gt hx) hz with h | h
  · exact h.le
  · rw [h]
    exact rn_inner_le r Q hr hQ

/-- Failure control: a root with |Q|>r is the INNER root, not an outer horizon. -/
theorem rn_not_outer (r Q : ℝ) (hr : 0<r) (hQ : r < |Q|) :
    ¬IsOuterLapseRoot (rnMass r Q) Q r := by
  intro h
  have hri := rn_inner_gt r Q hr hQ
  have hi : 0<rnInner r Q := lt_trans hr hri
  have hh := h.2.2 (rnInner r Q) hi
    (rn_inner_horizon r Q hr (ne_of_gt hi))
  exact (not_le_of_gt hri) hh

theorem rn_outer_iff (r Q : ℝ) (hr : 0<r) :
    IsOuterLapseRoot (rnMass r Q) Q r ↔ |Q|≤r := by
  constructor
  · intro h
    by_contra hn
    exact rn_not_outer r Q hr (lt_of_not_ge hn) h
  · exact rn_outer_horizon r Q hr

theorem rn_mass_square_discriminant (r Q : ℝ) (hr : 0<r) :
    (rnMass r Q)^2-Q^2=(r^2-Q^2)^2/(4*r^2) := by
  unfold rnMass
  field_simp [ne_of_gt hr]
  <;> ring

theorem rn_mass_ge_abs_charge (r Q : ℝ) (hr : 0<r) : |Q|≤rnMass r Q := by
  have hm := rn_mass_radius_identity r Q hr
  apply (mul_le_mul_iff_right₀ hr).mp
  nlinarith [sq_nonneg (r-|Q|),sq_abs Q]

/-- Match the source's conventional RN outer-radius formula, only after
earning the outer-root condition. -/
theorem rn_outer_radius_formula (r Q : ℝ) (hr : 0<r) (hQ : |Q|≤r) :
    rnMass r Q+Real.sqrt ((rnMass r Q)^2-Q^2)=r := by
  have hi := rn_inner_le r Q hr hQ
  have hm : rnMass r Q=(r+rnInner r Q)/2 := by
    unfold rnMass rnInner
    field_simp [ne_of_gt hr]
    <;> ring
  have hd : (rnMass r Q)^2-Q^2=((r-rnInner r Q)/2)^2 := by
    unfold rnMass rnInner
    field_simp [ne_of_gt hr]
    <;> ring
  rw [hd,Real.sqrt_sq_eq_abs,abs_of_nonneg (by linarith),hm]
  ring

theorem shell_horizon (a chargeStep : ℝ) (ha : 0<a) (s : Sector K C) :
    rnLapse (mass a chargeStep s) (charge chargeStep s) (radius a s)=0 :=
  rn_horizon _ _ (radius_pos a ha s)

theorem shell_outer_iff (a chargeStep : ℝ) (ha : 0<a) (s : Sector K C) :
    IsOuterLapseRoot (mass a chargeStep s) (charge chargeStep s) (radius a s) ↔
      |charge chargeStep s|≤radius a s := rn_outer_iff _ _ (radius_pos a ha s)

theorem radius_lower (a : ℝ) (ha : 0<a) (s : Sector K C) :
    Real.sqrt (a/(4*Real.pi))≤radius a s := by
  have hq : (1 : ℝ)≤(quanta s : ℝ) := by
    have hn : 1≤quanta s := by simp [quanta]
    exact_mod_cast hn
  have hA : a≤area a s := by unfold area; nlinarith
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hA (by positivity))

theorem charge_bound (chargeStep : ℝ) (s : Sector K C) :
    |charge chargeStep s| ≤ |chargeStep| * (C : ℝ) := by
  have hc : (s.2.val : ℝ)≤(C : ℝ) := by
    exact_mod_cast Nat.le_of_lt_succ s.2.isLt
  unfold charge
  rw [abs_mul,abs_of_nonneg (by positivity : (0 : ℝ)≤s.2.val)]
  exact mul_le_mul_of_nonneg_left hc (abs_nonneg chargeStep)

/-- Independently specified finite charge-range bound earns the OUTER root
condition for every shell. It is not a condition on entropy or temperature. -/
theorem catalog_strict_outer (a chargeStep : ℝ) (ha : 0<a)
    (hcharge : |chargeStep| * (C : ℝ) < Real.sqrt (a/(4*Real.pi))) (s : Sector K C) :
    |charge chargeStep s|<radius a s :=
  lt_of_lt_of_le (lt_of_le_of_lt (charge_bound chargeStep s) hcharge) (radius_lower a ha s)

theorem catalog_outer_horizon (a chargeStep : ℝ) (ha : 0<a)
    (hcharge : |chargeStep| * (C : ℝ) < Real.sqrt (a/(4*Real.pi))) (s : Sector K C) :
    IsOuterLapseRoot (mass a chargeStep s) (charge chargeStep s) (radius a s) :=
  (shell_outer_iff a chargeStep ha s).2 (catalog_strict_outer a chargeStep ha hcharge s).le

theorem mass_neutral (a : ℝ) (s : Sector K C) : mass a 0 s=radius a s/2 := by
  simp [mass,charge,rnMass]

theorem neutral_outer_horizon (a : ℝ) (ha : 0<a) (s : Sector K C) :
    IsOuterLapseRoot (mass a 0 s) 0 (radius a s) := by
  simpa only [mass,charge,zero_mul] using
    rn_outer_horizon (radius a s) 0 (radius_pos a ha s)
      (by simpa only [abs_zero] using (radius_pos a ha s).le)

/-- Exact Schwarzschild area/mass-square return, with arbitrary area spacing. -/
theorem neutral_area_mass_square (a : ℝ) (ha : 0<a) (s : Sector K C) :
    area a s=16*Real.pi*(mass a 0 s)^2 := by
  rw [mass_neutral,sphere_area_return a ha s]
  ring

/-- The finite direction is (first shell index increases, charge slot fixed). -/
def entropyDifference (i : Fin K) (q : Fin (C+1)) : ℝ :=
  entropy (i.succ,q)-entropy (i.castSucc,q)

theorem entropy_difference_log_two (i : Fin K) (q : Fin (C+1)) :
    entropyDifference i q=Real.log 2 := entropy_step i q

def massDifference (a chargeStep : ℝ) (i : Fin K) (q : Fin (C+1)) : ℝ :=
  mass a chargeStep (i.succ,q)-mass a chargeStep (i.castSucc,q)

/-- A directional finite quotient; physical use requires its denominator nonzero.
It is not a canonical Gibbs derivative or a Hawking calibration. -/
def directionalInverseTemperature (a chargeStep : ℝ) (i : Fin K) (q : Fin (C+1)) : ℝ :=
  entropyDifference i q/massDifference a chargeStep i q

theorem charge_fixed (chargeStep : ℝ) (i : Fin K) (q : Fin (C+1)) :
    charge chargeStep (i.succ,q)=charge chargeStep (i.castSucc,q) := rfl

theorem angular_momentum_fixed (i : Fin K) (q : Fin (C+1)) :
    angularMomentum (i.succ,q)=angularMomentum (i.castSucc,q) := rfl

theorem radius_step_sq (a : ℝ) (ha : 0<a) (i : Fin K) (q : Fin (C+1)) :
    (radius a (i.succ,q))^2-(radius a (i.castSucc,q))^2=a/(4*Real.pi) := by
  rw [radius_sq a ha (i.succ,q),radius_sq a ha (i.castSucc,q)]
  simp only [area,quanta,Fin.val_succ,Fin.val_castSucc]
  push_cast
  ring

theorem radius_step_pos (a : ℝ) (ha : 0<a) (i : Fin K) (q : Fin (C+1)) :
    radius a (i.castSucc,q)<radius a (i.succ,q) := by
  have h0 := radius_pos a ha (i.castSucc,q)
  have h1 := radius_pos a ha (i.succ,q)
  have hs := radius_step_sq a ha i q
  have hd : 0<a/(4*Real.pi) := div_pos ha (by positivity)
  nlinarith

theorem radius_step_exact (a : ℝ) (ha : 0<a) (i : Fin K) (q : Fin (C+1)) :
    radius a (i.succ,q)-radius a (i.castSucc,q) =
      a/(4*Real.pi*(radius a (i.succ,q)+radius a (i.castSucc,q))) := by
  have h0 := radius_pos a ha (i.castSucc,q)
  have h1 := radius_pos a ha (i.succ,q)
  have hs := radius_step_sq a ha i q
  have hpi : (4*Real.pi : ℝ)≠0 := by positivity
  have hr : radius a (i.succ,q)+radius a (i.castSucc,q)≠0 := by positivity
  apply (eq_div_iff (mul_ne_zero hpi hr)).2
  have he : ((radius a (i.succ,q))^2-(radius a (i.castSucc,q))^2)*(4*Real.pi)=a :=
    (eq_div_iff hpi).mp hs
  nlinarith

theorem rn_mass_difference (r0 r1 Q : ℝ) (h0 : 0<r0) (h1 : 0<r1) :
    rnMass r1 Q-rnMass r0 Q=(r1-r0)/2*(1-Q^2/(r0*r1)) := by
  unfold rnMass
  field_simp [ne_of_gt h0,ne_of_gt h1]
  <;> ring

theorem mass_difference_exact (a chargeStep : ℝ) (ha : 0<a)
    (i : Fin K) (q : Fin (C+1)) :
    massDifference a chargeStep i q =
      (radius a (i.succ,q)-radius a (i.castSucc,q))/2*
        (1-(charge chargeStep (i.castSucc,q))^2/
          (radius a (i.castSucc,q)*radius a (i.succ,q))) := by
  unfold massDifference mass
  rw [charge_fixed]
  exact rn_mass_difference _ _ _ (radius_pos a ha _) (radius_pos a ha _)

theorem mass_difference_pos (a chargeStep : ℝ) (ha : 0<a)
    (i : Fin K) (q : Fin (C+1))
    (hQ : |charge chargeStep (i.castSucc,q)|<radius a (i.castSucc,q)) :
    0 < massDifference a chargeStep i q := by
  have h0 := radius_pos a ha (i.castSucc,q)
  have h1 := radius_pos a ha (i.succ,q)
  have h01 := radius_step_pos a ha i q
  have hi := rn_inner_lt (radius a (i.castSucc,q))
    (charge chargeStep (i.castSucc,q)) h0 hQ
  have hsq : (charge chargeStep (i.castSucc,q))^2 <
      radius a (i.castSucc,q)*radius a (i.succ,q) := by
    have hh := (div_lt_iff₀ h0).mp hi
    have hp := mul_lt_mul_of_pos_left h01 h0
    nlinarith
  have hrat : (charge chargeStep (i.castSucc,q))^2/
      (radius a (i.castSucc,q)*radius a (i.succ,q))<1 :=
    (div_lt_one (mul_pos h0 h1)).2 hsq
  rw [mass_difference_exact a chargeStep ha i q]
  exact mul_pos (div_pos (sub_pos.mpr h01) (by norm_num)) (sub_pos.mpr hrat)

theorem directional_difference_return (a chargeStep : ℝ) (i : Fin K) (q : Fin (C+1))
    (hM : massDifference a chargeStep i q≠0) :
    directionalInverseTemperature a chargeStep i q*massDifference a chargeStep i q=
      entropyDifference i q := by
  exact div_mul_cancel₀ _ hM

/-- Actual exterior-reconstructible central mass operator on the physical code. -/
def massHamiltonian (a chargeStep : ℝ) :
    CMatrix (PhysicalInterior K C × PhysicalExterior K C)
      (PhysicalInterior K C × PhysicalExterior K C) :=
  (1 : CMatrix (PhysicalInterior K C) (PhysicalInterior K C)) ⊗ₖ
    exteriorSectorOperator (fun s : Sector K C => (mass a chargeStep s : ℂ))

def chargeHamiltonian (chargeStep : ℝ) :
    CMatrix (PhysicalInterior K C × PhysicalExterior K C)
      (PhysicalInterior K C × PhysicalExterior K C) :=
  (1 : CMatrix (PhysicalInterior K C) (PhysicalInterior K C)) ⊗ₖ
    exteriorSectorOperator (fun s : Sector K C => (charge chargeStep s : ℂ))

theorem massHamiltonian_hermitian (a chargeStep : ℝ) :
    (massHamiltonian (K:=K) (C:=C) a chargeStep).IsHermitian := by
  change (massHamiltonian a chargeStep)ᴴ=massHamiltonian a chargeStep
  unfold massHamiltonian
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    (exterior_sector_operator_hermitian (fun s : Sector K C => mass a chargeStep s)).eq]

theorem chargeHamiltonian_hermitian (chargeStep : ℝ) :
    (chargeHamiltonian (K:=K) (C:=C) chargeStep).IsHermitian := by
  change (chargeHamiltonian chargeStep)ᴴ=chargeHamiltonian chargeStep
  unfold chargeHamiltonian
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    (exterior_sector_operator_hermitian (fun s : Sector K C => charge chargeStep s)).eq]

theorem massHamiltonian_compression (a chargeStep : ℝ) :
    (code (K:=K) (C:=C))ᴴ * massHamiltonian (K:=K) (C:=C) a chargeStep *
      (code (K:=K) (C:=C)) =
      logicalSectorOperator (fun s : Sector K C => (mass a chargeStep s : ℂ)) := by
  exact sector_operator_compression _

theorem chargeHamiltonian_compression (chargeStep : ℝ) :
    (code (K:=K) (C:=C))ᴴ * chargeHamiltonian (K:=K) (C:=C) chargeStep *
      (code (K:=K) (C:=C)) =
      logicalSectorOperator (fun s : Sector K C => (charge chargeStep s : ℂ)) := by
  exact sector_operator_compression _

/-- Independent geometric mass is the expectation of the actual code operator. -/
theorem catalog_mass_readout (a chargeStep : ℝ) (x : Logical K C) :
    Matrix.trace (massHamiltonian a chargeStep*(catalog x).matrix)=
      (mass a chargeStep x.1 : ℂ) := by
  exact catalog_sector_expectation _ x

theorem catalog_charge_readout (chargeStep : ℝ) (x : Logical K C) :
    Matrix.trace (chargeHamiltonian chargeStep*(catalog x).matrix)=
      (charge chargeStep x.1 : ℂ) := by
  exact catalog_sector_expectation _ x

/-- The actual normalized uniform interior shell has the independently
geometric energy M_s; the exterior preparation is fixed, not counted. -/
theorem microcanonical_mass_readout (a chargeStep : ℝ) (s : Sector K C) :
    Matrix.trace (massHamiltonian a chargeStep*(microcanonicalCatalog s).matrix)=
      (mass a chargeStep s : ℂ) :=
  microcanonical_sector_expectation _ s

theorem microcanonical_charge_readout (chargeStep : ℝ) (s : Sector K C) :
    Matrix.trace (chargeHamiltonian chargeStep*(microcanonicalCatalog s).matrix)=
      (charge chargeStep s : ℂ) :=
  microcanonical_sector_expectation _ s

/-- The same independent mass readout on the accepted original-cut native
current; the geometric labels are not replaced at the radiation cut. -/
theorem native_mass_readout (a chargeStep : ℝ) (x : FixedCatalog K C) :
    Matrix.trace (nativeSectorReadout (fun s => (mass a chargeStep s : ℂ))*
      (nativeCurrent x).matrix)=(mass a chargeStep x.1 : ℂ) :=
  native_sector_expectation _ x

theorem native_charge_readout (chargeStep : ℝ) (x : FixedCatalog K C) :
    Matrix.trace (nativeSectorReadout (fun s => (charge chargeStep s : ℂ))*
      (nativeCurrent x).matrix)=(charge chargeStep x.1 : ℂ) :=
  native_sector_expectation _ x

#print axioms radius
#print axioms charge
#print axioms angularMomentum
#print axioms rnLapse
#print axioms rnMass
#print axioms rnInner
#print axioms mass
#print axioms geometric_area_pos
#print axioms radius_pos
#print axioms radius_sq
#print axioms sphere_area_return
#print axioms rn_mass_pos
#print axioms mass_pos
#print axioms rn_mass_radius_identity
#print axioms rn_horizon
#print axioms rn_mass_unique
#print axioms rn_lapse_factor
#print axioms rn_root_alternatives
#print axioms rn_inner_le
#print axioms rn_inner_lt
#print axioms rn_inner_gt
#print axioms rn_inner_horizon
#print axioms IsOuterLapseRoot
#print axioms rn_outer_horizon
#print axioms rn_not_outer
#print axioms rn_outer_iff
#print axioms rn_mass_square_discriminant
#print axioms rn_mass_ge_abs_charge
#print axioms rn_outer_radius_formula
#print axioms shell_horizon
#print axioms shell_outer_iff
#print axioms radius_lower
#print axioms charge_bound
#print axioms catalog_strict_outer
#print axioms catalog_outer_horizon
#print axioms mass_neutral
#print axioms neutral_outer_horizon
#print axioms neutral_area_mass_square
#print axioms entropyDifference
#print axioms entropy_difference_log_two
#print axioms massDifference
#print axioms directionalInverseTemperature
#print axioms charge_fixed
#print axioms angular_momentum_fixed
#print axioms radius_step_sq
#print axioms radius_step_pos
#print axioms radius_step_exact
#print axioms rn_mass_difference
#print axioms mass_difference_exact
#print axioms mass_difference_pos
#print axioms directional_difference_return
#print axioms massHamiltonian
#print axioms chargeHamiltonian
#print axioms massHamiltonian_hermitian
#print axioms chargeHamiltonian_hermitian
#print axioms massHamiltonian_compression
#print axioms chargeHamiltonian_compression
#print axioms catalog_mass_readout
#print axioms catalog_charge_readout
#print axioms microcanonical_mass_readout
#print axioms microcanonical_charge_readout
#print axioms native_mass_readout
#print axioms native_charge_readout

end SixBirdsBH.Thermodynamics.Shells
