import SixBirdsBH.Recovery.PetzComponents.GoodAdjoint
import SixBirdsBH.Adequacy.QuantumLinear
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open scoped BigOperators Matrix InnerProductSpace InnerProduct
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Adequacy P2OriginalCompletedRecovery P2OriginalGoodAdjoint

namespace P2OriginalTracelessAdjoint

/-- The ACTUAL uniform fallback is orthogonal to every logical traceless direction. -/
theorem traceless_maximallyMixed_pairing {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] (v : HS.TracelessSpace I) :
    Matrix.trace ((HS.toMatrix v.val)ᴴ*(maximallyMixed I).matrix)=0 := by
  have hm : (maximallyMixed I).matrix=(Fintype.card I : ℂ)⁻¹ • (1 : CMatrix I I) := by
    ext i j
    by_cases he : i=j <;>
      simp [maximallyMixed,Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply,he]
  rw [HS.toMatrix_hermitian,hm,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,
    HS.traceless_trace,smul_zero]

section ActualOriginal
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : Nat} {order : ClassicalWires D F Z ≃ Fin n}

/-- Same original logical access map; no Schur alias or private provider is used. -/
def logicalAccess (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    HS.TracelessSpace (Basis D) →L[ℝ]
      HS.TracelessSpace (Basis (Selected (accessSet (order:=order) c J))) :=
  (accessEncodingChannel S c J).tracelessMap.toContinuousLinearMap

/-- The constructed ACTUAL complete Kraus family preserves traceless directions. -/
def completedRecovery (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    HS.TracelessSpace (Basis (Selected (accessSet (order:=order) c J))) →L[ℝ]
      HS.TracelessSpace (Basis D) :=
  (originalCompletedFamily S c J).tracelessMap.toContinuousLinearMap

/-- Full complex access Y is allowed: actual logical tracelessness kills the fallback. -/
theorem original_traceless_completed_pairing
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (v : HS.TracelessSpace (Basis D))
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _) :
    Matrix.trace ((krausMap (accessEncodingChannel S c J).op (HS.toMatrix v.val))ᴴ*Y)=
      ((Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ))*
        Matrix.trace ((HS.toMatrix v.val)ᴴ*krausMap (originalCompletedFamily S c J).op Y) := by
  classical
  have hR : Matrix.trace ((HS.toMatrix v.val)ᴴ*
      krausMap (originalCompletedFamily S c J).op Y)=
      Matrix.trace ((HS.toMatrix v.val)ᴴ*
        krausMap (goodRecovery (fun r a t => originalKet S c J (r,(a,t)))
          (originalAlpha S c J)) Y) := by
    rw [original_completed_map,Matrix.mul_add,Matrix.trace_add,
      Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
      traceless_maximallyMixed_pairing,mul_zero,add_zero]
  have h := original_good_hs_pairing S c J (HS.toMatrix v.val) Y
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul] at h
  exact h.trans (congrArg
    (fun z : ℂ => ((Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ))*z) hR.symm)

/-- Actual inherited real HS pairing; N and R are the SAME canonical traceless maps. -/
theorem original_traceless_real_pairing
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (v : HS.TracelessSpace (Basis D))
    (y : HS.TracelessSpace (Basis (Selected (accessSet (order:=order) c J)))) :
    inner ℝ (logicalAccess S c J v) y=
      ((Fintype.card (Basis D) : ℝ)*originalAlpha S c J)*
        inner ℝ v (completedRecovery S c J y) := by
  classical
  have h := original_traceless_completed_pairing S c J v (HS.toMatrix y.val)
  simp only [krausMap_adjoint,HS.toMatrix_hermitian] at h
  have hc : (Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ)=
      (((Fintype.card (Basis D) : ℝ)*originalAlpha S c J : ℝ) : ℂ) := by simp
  rw [hc] at h
  have hr := congrArg Complex.re h
  change inner ℝ ((accessEncodingChannel S c J).tracelessMap v).val y.val=
    ((Fintype.card (Basis D) : ℝ)*originalAlpha S c J)*
      inner ℝ v.val ((originalCompletedFamily S c J).tracelessMap y).val
  simpa only [HS.inner_eq_trace,KrausFamily.tracelessMap_matrix,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using hr

/-- The actual dα is positive, so reciprocal scaling is earned rather than supplied. -/
theorem original_scale_pos (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    0<(Fintype.card (Basis D) : ℝ)*originalAlpha S c J := by
  have hd : 0<(Fintype.card (Basis D) : ℝ) := by exact_mod_cast Fintype.card_pos
  exact mul_pos hd (originalAlpha_pos S c J)

/-- THE actual real-traceless adjoint law, with no Xi/success/spectral premise. -/
theorem original_traceless_adjoint (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    (logicalAccess S c J)†=
      ((Fintype.card (Basis D) : ℝ)*originalAlpha S c J) • completedRecovery S c J := by
  classical
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_right]
  simpa only [ContinuousLinearMap.smul_apply,inner_smul_right] using
    original_traceless_real_pairing S c J v y

/-- The SAME actual completed CPTP recovery restricted to trace-zero directions. -/
theorem original_recovery_is_scaled_traceless_adjoint
    (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    completedRecovery S c J=
      ((Fintype.card (Basis D) : ℝ)*originalAlpha S c J)⁻¹ • (logicalAccess S c J)† := by
  apply ContinuousLinearMap.ext
  intro y
  change completedRecovery S c J y=
    ((Fintype.card (Basis D) : ℝ)*originalAlpha S c J)⁻¹ • (((logicalAccess S c J)†) y)
  have hy := congrArg
    (fun (T : HS.TracelessSpace (Basis (Selected (accessSet (order:=order) c J))) →L[ℝ]
      HS.TracelessSpace (Basis D)) => T y)
    (original_traceless_adjoint S c J)
  change ((logicalAccess S c J)†) y=
    ((Fintype.card (Basis D) : ℝ)*originalAlpha S c J) • completedRecovery S c J y at hy
  rw [hy,smul_smul,inv_mul_cancel₀ (ne_of_gt (original_scale_pos S c J)),one_smul]

end ActualOriginal
end P2OriginalTracelessAdjoint

#print axioms P2OriginalTracelessAdjoint.traceless_maximallyMixed_pairing
#print axioms P2OriginalTracelessAdjoint.logicalAccess
#print axioms P2OriginalTracelessAdjoint.completedRecovery
#print axioms P2OriginalTracelessAdjoint.original_traceless_completed_pairing
#print axioms P2OriginalTracelessAdjoint.original_traceless_real_pairing
#print axioms P2OriginalTracelessAdjoint.original_scale_pos
#print axioms P2OriginalTracelessAdjoint.original_traceless_adjoint
#print axioms P2OriginalTracelessAdjoint.original_recovery_is_scaled_traceless_adjoint
