import P287_RADIAL_EXIT_MESH
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! SOURCE-ONLY / UNCHECKED and OUTSIDE the initial two-leaf build controller.
Actual kinetic L derivatives on the explicit inward radial curve, not an ODE
or endpoint installed as a conclusion-bearing field. No Einstein/curvature or
physical observer recognition theorem is asserted by these coordinate laws. -/
noncomputable section
namespace SixBirdsBH.Research.RadialExit

def radialL (M r vdot rdot : ℝ) : ℝ := (-(1-2*M/r)*vdot^2+2*vdot*rdot)/2
def fullL (M r θ vdot rdot θdot φdot : ℝ) : ℝ :=
  radialL M r vdot rdot+r^2*(θdot^2+(Real.sin θ)^2*φdot^2)/2
def radius (r₀ κ τ : ℝ) : ℝ := r₀-κ*τ

theorem actual_radial_v_momentum (M r κ : ℝ) :
    HasDerivAt (fun x=>radialL M r x (-κ)) (-κ) 0 := by
  have hq:=((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (-(1-2*M/r)/2)
  have hl:=(hasDerivAt_id (0 : ℝ)).const_mul (-κ)
  convert hq.add hl using 1 <;> dsimp[radialL] <;>
    first | (funext x; dsimp; ring) | ring

theorem actual_radial_r_momentum (M r κ : ℝ) :
    HasDerivAt (fun x=>radialL M r 0 x) 0 (-κ) := by
  simpa[radialL]using hasDerivAt_const (-κ) (0 : ℝ)
theorem actual_radial_position_derivative (M r κ : ℝ) :
    HasDerivAt (fun x=>radialL M x 0 (-κ)) 0 r := by
  simpa[radialL]using hasDerivAt_const r (0 : ℝ)

/-- These are the actual partial derivatives of the FULL spherical kinetic
L at zero angular velocities, rather than omitting angular equations. -/
theorem actual_full_angular_derivatives (M r θ κ : ℝ) :
    HasDerivAt (fun x=>fullL M r θ 0 (-κ) x 0) 0 0 ∧
    HasDerivAt (fun x=>fullL M r θ 0 (-κ) 0 x) 0 0 ∧
    HasDerivAt (fun x=>fullL M r x 0 (-κ) 0 0) 0 θ := by
  constructor
  · have h:=((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (r^2/2)
    convert h using 1 <;> simp[fullL,radialL] <;> ring
  constructor
  · have h:=((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (r^2*(Real.sin θ)^2/2)
    convert h using 1 <;> simp[fullL,radialL] <;> ring
  · simpa[fullL,radialL]using hasDerivAt_const θ (0 : ℝ)

def actualMomentumV (M r κ : ℝ) : ℝ := deriv (fun x=>radialL M r x (-κ)) 0
def actualMomentumR (M r κ : ℝ) : ℝ := deriv (fun x=>radialL M r 0 x) (-κ)

/-- Parameter derivatives of ACTUAL canonical momenta are zero. Together with
the actual position derivatives this earns the two radial EL equations. -/
theorem actual_radial_EL (M r₀ κ τ : ℝ) :
    HasDerivAt (fun u=>actualMomentumV M (radius r₀ κ u) κ) 0 τ ∧
    HasDerivAt (fun u=>actualMomentumR M (radius r₀ κ u) κ) 0 τ ∧
    HasDerivAt (fun r=>radialL M r 0 (-κ)) 0 (radius r₀ κ τ) := by
  have hv (r : ℝ) : actualMomentumV M r κ=-κ := (actual_radial_v_momentum M r κ).deriv
  have hr (r : ℝ) : actualMomentumR M r κ=0 := (actual_radial_r_momentum M r κ).deriv
  simp_rw[hv,hr]
  exact ⟨hasDerivAt_const τ (-κ),hasDerivAt_const τ 0,actual_radial_position_derivative M _ κ⟩

theorem inward_radius_derivative (r₀ κ τ : ℝ) : HasDerivAt (radius r₀ κ) (-κ) τ := by
  convert (hasDerivAt_const τ r₀).sub ((hasDerivAt_id τ).const_mul κ) using 1 <;> simp[radius]
theorem preendpoint_radius_positive (r₀ κ τ : ℝ) (hκ : 0<κ) (hτ : τ<r₀/κ) :
    0<radius r₀ κ τ := by
  have h:τ*κ<r₀:=(lt_div_iff₀ hκ).mp hτ
  dsimp[radius];nlinarith

def screenArea (r₀ κ τ : ℝ) : ℝ := 4*Real.pi*(radius r₀ κ τ)^2
def expansion (r₀ κ τ : ℝ) : ℝ := -2*κ/radius r₀ κ τ
theorem screen_area_derivative (r₀ κ τ : ℝ) :
    HasDerivAt (screenArea r₀ κ) (-8*Real.pi*κ*radius r₀ κ τ) τ := by
  convert ((inward_radius_derivative r₀ κ τ).pow 2).const_mul (4*Real.pi) using 1 <;> dsimp[screenArea] <;> ring
theorem expansion_is_actual_area_rate (r₀ κ τ : ℝ) (hr : radius r₀ κ τ≠0) :
    deriv (screenArea r₀ κ) τ/screenArea r₀ κ τ=expansion r₀ κ τ := by
  rw[(screen_area_derivative r₀ κ τ).deriv]
  dsimp[screenArea,expansion]
  field_simp[hr,Real.pi_ne_zero]
  <;> ring
theorem expansion_focusing_equation (r₀ κ τ : ℝ) (hr : radius r₀ κ τ≠0) :
    HasDerivAt (expansion r₀ κ) (-(expansion r₀ κ τ)^2/2) τ := by
  have h:=(hasDerivAt_const τ (-2*κ)).div (inward_radius_derivative r₀ κ τ) hr
  convert h using 1 <;> dsimp[expansion] <;> field_simp[hr] <;> ring

theorem radial_null_and_Killing_normalization (M r κ : ℝ) :
    (-(1-2*M/r)*0^2+2*0*(-κ)=0) ∧
      -((-(1-2*M/r))*0+1*(-κ))=κ := by constructor <;> ring

def radialReadout (N : ℕ) (r₀ δ : ℝ) (s : SelfCarried.State Cap) : ℝ :=
  r₀-((N-s Cap.area : ℕ) : ℝ)*δ
/-- The actual state budget supplies the current radial mesh value on every
present-target round. No desired radius is a field of the operational state. -/
theorem actual_radius_readout (N : ℕ) (hN : 0<N) (r₀ δ κ : ℝ) (hκ : κ≠0)
    (j : ℕ) (hj : j<N) :
    radialReadout N r₀ δ ((run N hN).states j)=radius r₀ κ ((j : ℝ)*affineStep δ κ) := by
  unfold radialReadout
  rw[area_remaining,Nat.sub_sub_self (Nat.le_of_lt hj)]
  dsimp[radius,affineStep]
  field_simp[hκ]
  <;> ring

#print axioms actual_radial_v_momentum
#print axioms actual_radial_r_momentum
#print axioms actual_radial_position_derivative
#print axioms actual_full_angular_derivatives
#print axioms actual_radial_EL
#print axioms inward_radius_derivative
#print axioms preendpoint_radius_positive
#print axioms screen_area_derivative
#print axioms expansion_is_actual_area_rate
#print axioms expansion_focusing_equation
#print axioms radial_null_and_Killing_normalization
#print axioms actual_radius_readout
end SixBirdsBH.Research.RadialExit
