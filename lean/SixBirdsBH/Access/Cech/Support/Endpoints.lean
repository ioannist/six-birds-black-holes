import SixBirdsBH.Access.Cech.Support.Forest
import SixBirdsBH.Access.Cech.Support.Law

/-! Endpoint-level forest applicability and exact zero-H1 control. All four
maps are the actual coefficient marginalizations on the split physical cover.
The zero-class support control does not assert a converse PSD-gluing theorem. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Access.CechSupport
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Access.CechLinearGluing

def ARKernel := LinearMap.ker (LinearMap.id : PairCoeffs →ₗ[ℚ] PairCoeffs)

def forest_AB_to_A : ABKernel →ₗ[ℚ] ABKernel := LinearMap.id

def forest_BR_to_R : BRKernel →ₗ[ℚ] ABKernel where
  toFun x := ⟨flip x,by exact x.property⟩
  map_add' x y := rfl
  map_smul' a x := rfl

def forest_AR_to_A : ARKernel →ₗ[ℚ] ABKernel where
  toFun x := ⟨arA x,by
    change arA x.val=0
    have hx : x.val=0 := x.property
    calc
      arA x.val=arA 0 := congrArg arA hx
      _=0 := by ext b;norm_num [arA,Fintype.sum_bool]⟩
  map_add' x y := by apply Subtype.ext;ext b;simp [arA,Finset.sum_add_distrib]
  map_smul' a x := by apply Subtype.ext;ext b;simp [arA,Finset.mul_sum] <;> ring

def forest_AR_to_R : ARKernel →ₗ[ℚ] ABKernel where
  toFun x := ⟨arR x,by
    change arR x.val=0
    have hx : x.val=0 := x.property
    calc
      arR x.val=arR 0 := congrArg arR hx
      _=0 := by ext b;norm_num [arR,Fintype.sum_bool]⟩
  map_add' x y := by apply Subtype.ext;ext b;simp [arR,Finset.sum_add_distrib]
  map_smul' a x := by apply Subtype.ext;ext b;simp [arR,Finset.mul_sum] <;> ring

/-- All four forest endpoint restrictions meet the primary theorem's exact
surjectivity hypothesis on this changed physical source/interface. -/
theorem actual_four_forest_restrictions_surjective :
    Function.Surjective forest_AB_to_A ∧ Function.Surjective forest_BR_to_R ∧
    Function.Surjective forest_AR_to_A ∧ Function.Surjective forest_AR_to_R :=
  ⟨zero_edge_restriction_surjective _,zero_edge_restriction_surjective _,
    zero_edge_restriction_surjective _,zero_edge_restriction_surjective _⟩

abbrev ForestH1 := ForestG1 ⧸LinearMap.range forestDeltaG

theorem actual_forest_H1_zero (x : ForestH1) : x=0 := by
  refine Submodule.Quotient.induction_on _ x ?_
  intro e
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range forestDeltaG)).mpr
    (actual_forest_relative_solve e)

/-- This SAME original target family has a compatible support lift at the
positive AR00 event, but no positive quantum extension. Thus support-relative
class vanishing is not sufficient for quantum-state gluing. -/
theorem equal_anchor_not_quantum_converse :
    deltaF (sectionDirac false true false)=0 ∧
    ¬∃ρ : Density ThreeQubits,
      takeAB ρ.matrix=(bellDensity Qubit).matrix ∧
      takeBR ρ.matrix=(bellDensity Qubit).matrix ∧
      takeAR ρ.matrix=(maximallyMixed (Qubit × Qubit)).matrix := by
  refine ⟨equal_anchor_support_control.2,?_⟩
  rintro ⟨ρ,hAB,hBR,hAR⟩
  exact no_actual_quantum_global_extension ρ hAB hBR hAR

end SixBirdsBH.Access.CechSupport
