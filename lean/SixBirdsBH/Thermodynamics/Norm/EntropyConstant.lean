import SixBirdsBH.Thermodynamics.Branches
import Mathlib.Analysis.Calculus.MeanValue

/-! Arbitrary-function Schwarzschild derivative/area-law equivalence on the
CONNECTED positive-mass branch. No desired area law is an input field.
Mean-value constancy earns the additive constant; a declared reference fixes
it. Reverse transport uses equality on a neighborhood inside Ioi 0, not a
false equality of functions outside the branch. Relative normalization only:
this does not select the free shell area scale or import the C4 coefficient.
Source only; root owns compiler checks and routine repairs. -/
noncomputable section
open Filter Topology

namespace SixBirdsBH.Thermodynamics.Norm.EntropyConstant
open SixBirdsBH.Thermodynamics.Shells

/-- The accepted stationary Schwarzschild area/mass relation, as an actual
real function. Its source return is independently proved in Shells. -/
def areaMass (M : ℝ) : ℝ := 16*Real.pi*M^2

theorem weightedArea_hasDerivAt (lambda M : ℝ) :
    HasDerivAt (fun x => lambda*areaMass x) (32*Real.pi*lambda*M) M := by
  convert (((hasDerivAt_pow 2 M).const_mul (16*Real.pi)).const_mul lambda) using 1 <;>
    simp [areaMass] <;> ring

/-- Constructive invisibility of an additive entropy constant, for ANY
function and at ANY point, including equivalence of derivative existence. -/
theorem additive_constant_invisible (S : ℝ → ℝ) (C slope M : ℝ) :
    HasDerivAt (fun x => S x+C) slope M ↔ HasDerivAt S slope M := by
  constructor
  · intro h
    simpa only [add_sub_cancel_right] using h.sub_const C
  · intro h
    exact h.add_const C

/-- The main arbitrary-function equivalence. No continuity at M=0 and no
statement about a separate negative-mass component is included. -/
theorem derivative_iff_area_constant (S : ℝ → ℝ) (lambda : ℝ) :
    (∀ M,0 < M → HasDerivAt S (32*Real.pi*lambda*M) M) ↔
      ∃ C : ℝ,∀ M,0 < M → S M=lambda*areaMass M+C := by
  constructor
  · intro hS
    let g : ℝ → ℝ := fun M => S M-lambda*areaMass M
    have hg (M : ℝ) (hM : 0 < M) : HasDerivAt g 0 M := by
      convert (hS M hM).sub (weightedArea_hasDerivAt lambda M) using 1 <;>
        simp only [g,sub_self]
    have hgd : DifferentiableOn ℝ g (Set.Ioi (0 : ℝ)) :=
      fun M hM => (hg M hM).differentiableAt.differentiableWithinAt
    have hgz : (Set.Ioi (0 : ℝ)).EqOn (deriv g) 0 :=
      fun M hM => (hg M hM).deriv
    obtain ⟨C,hC⟩ :=
      (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).exists_is_const_of_deriv_eq_zero
        (isPreconnected_Ioi : IsPreconnected (Set.Ioi (0 : ℝ))) hgd hgz
    refine ⟨C,?_⟩
    intro M hM
    have hc := hC M hM
    change S M-lambda*areaMass M=C at hc
    linarith
  · rintro ⟨C,hC⟩ M hM
    have he : S =ᶠ[𝓝 M] (fun x => lambda*areaMass x+C) := by
      filter_upwards [Ioi_mem_nhds hM] with x hx
      exact hC x hx
    exact ((weightedArea_hasDerivAt lambda M).add_const C).congr_of_eventuallyEq he

/-- A reference shell fixes the otherwise invisible constant. The reverse
implication again requires the area law only ON the positive branch. -/
theorem reference_normalization (S : ℝ → ℝ) (lambda Mref Sref : ℝ)
    (hMref : 0 < Mref) :
    ((∀ M,0 < M → HasDerivAt S (32*Real.pi*lambda*M) M) ∧ S Mref=Sref) ↔
      ∀ M,0 < M → S M=lambda*areaMass M+(Sref-lambda*areaMass Mref) := by
  constructor
  · rintro ⟨hS,href⟩
    obtain ⟨C,hC⟩ := (derivative_iff_area_constant S lambda).mp hS
    have hcr := hC Mref hMref
    have hcval : C=Sref-lambda*areaMass Mref := by rw [href] at hcr; linarith
    intro M hM
    rw [hC M hM,hcval]
  · intro h
    refine ⟨(derivative_iff_area_constant S lambda).mpr ⟨_,h⟩,?_⟩
    have hr := h Mref hMref
    linarith

theorem reference_constant_unique (S : ℝ → ℝ) (lambda Mref Sref C : ℝ)
    (hMref : 0 < Mref) (href : S Mref=Sref)
    (hC : ∀ M,0 < M → S M=lambda*areaMass M+C) :
    C=Sref-lambda*areaMass Mref := by
  have h := hC Mref hMref
  rw [href] at h
  linarith

/-- Original proposal specialization. This is an equivalence relative to the
declared area/mass function; it does not establish a physical 1/4 coefficient. -/
theorem hawking_derivative_iff_area_constant (S : ℝ → ℝ) :
    (∀ M,0 < M → HasDerivAt S (8*Real.pi*M) M) ↔
      ∃ C : ℝ,∀ M,0 < M → S M=areaMass M/4+C := by
  have hc (M : ℝ) : 32*Real.pi*(1/4 : ℝ)*M=8*Real.pi*M := by ring
  have ha (M : ℝ) : (1/4 : ℝ)*areaMass M=areaMass M/4 := by ring
  simpa only [hc,ha] using derivative_iff_area_constant S (1/4)

/-- Source return: a declared reference at an ACTUAL positive neutral mass
anchors the law at EVERY original neutral shell of the same family. The
arbitrary function still has to satisfy the displayed derivative premise. -/
theorem actual_shell_reference_return {K C : ℕ} (S : ℝ → ℝ) (lambda a Sref : ℝ)
    (ha : 0 < a) (s sref : Sector K C)
    (hS : ∀ M,0 < M → HasDerivAt S (32*Real.pi*lambda*M) M)
    (href : S (mass a 0 sref)=Sref) :
    S (mass a 0 s)=lambda*area a s+(Sref-lambda*area a sref) := by
  have hh := (reference_normalization S lambda (mass a 0 sref) Sref
    (mass_pos a 0 ha sref)).mp ⟨hS,href⟩
  have hsArea : areaMass (mass a 0 s)=area a s :=
    (neutral_area_mass_square a ha s).symm
  have hrArea : areaMass (mass a 0 sref)=area a sref :=
    (neutral_area_mass_square a ha sref).symm
  simpa only [hsArea,hrArea] using hh (mass a 0 s) (mass_pos a 0 ha s)

/-- The excluded endpoint really is free: arbitrary V at all M≤0 is
compatible with the SAME derivative law at every positive mass. -/
theorem endpoint_free_control (lambda C V : ℝ) :
    (∀ M,0 < M → HasDerivAt
      (fun x : ℝ => if x ≤ 0 then V else lambda*areaMass x+C)
      (32*Real.pi*lambda*M) M) ∧
    (if (0 : ℝ) ≤ 0 then V else lambda*areaMass 0+C)=V := by
  constructor
  · apply (derivative_iff_area_constant _ lambda).mpr
    refine ⟨C,?_⟩
    intro M hM
    simp only [if_neg (not_le_of_gt hM)]
  · simp

#print axioms areaMass
#print axioms weightedArea_hasDerivAt
#print axioms additive_constant_invisible
#print axioms derivative_iff_area_constant
#print axioms reference_normalization
#print axioms reference_constant_unique
#print axioms hawking_derivative_iff_area_constant
#print axioms actual_shell_reference_return
#print axioms endpoint_free_control

end SixBirdsBH.Thermodynamics.Norm.EntropyConstant
