import SixBirdsBH.Recovery.PetzComponents.GoodAdjoint
import Mathlib.Analysis.Matrix.Order

noncomputable section
open scoped BigOperators Matrix ComplexOrder MatrixOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open P2OriginalCompletedRecovery P2OriginalGoodAdjoint

namespace P2OriginalSupportedPetz

section FiniteSource
variable {R A C : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]

theorem amplitude_left_support (ρ : Density (R × (A × C)))
    (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2)
      (star (fun p => ψ p.1 p.2.1 p.2.2))) (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=α • (accessMarginal ρ).matrix)
    (c : C) : accessSupport ρ α*amplitudeKraus ψ c=amplitudeKraus ψ c := by
  have h := support_complement_amplitude ρ ψ hp α hα hf
  have hz : (1-accessSupport ρ α)*amplitudeKraus ψ c=0 := by
    ext a r
    change (∑ b : A,(1-accessSupport ρ α) a b*ψ r b c)=0
    exact congrArg (fun M => M a (r,c)) h
  rw [Matrix.sub_mul,Matrix.one_mul] at hz
  exact (sub_eq_zero.mp hz).symm

theorem good_right_support (ρ : Density (R × (A × C)))
    (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2)
      (star (fun p => ψ p.1 p.2.1 p.2.2))) (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=α • (accessMarginal ρ).matrix)
    (c : C) : goodRecovery ψ α c*accessSupport ρ α=goodRecovery ψ α c := by
  have h := congrArg Matrix.conjTranspose (amplitude_left_support ρ ψ hp α hα hf c)
  simp only [Matrix.conjTranspose_mul,accessSupport_adjoint] at h
  simpa only [goodRecovery_as_smul,Matrix.smul_mul] using
    congrArg (fun M => inverseSqrt α • M) h

theorem good_support_compression (ρ : Density (R × (A × C)))
    (ψ : R → A → C → ℂ)
    (hp : ρ.matrix=Matrix.vecMulVec (fun p => ψ p.1 p.2.1 p.2.2)
      (star (fun p => ψ p.1 p.2.1 p.2.2))) (α : ℝ) (hα : 0<α)
    (hf : (accessMarginal ρ).matrix*(accessMarginal ρ).matrix=α • (accessMarginal ρ).matrix)
    (Y : CMatrix A A) :
    krausMap (goodRecovery ψ α) (accessSupport ρ α*Y*accessSupport ρ α)=
      krausMap (goodRecovery ψ α) Y := by
  have hr (c : C) := good_right_support ρ ψ hp α hα hf c
  have hl (c : C) : accessSupport ρ α*(goodRecovery ψ α c)ᴴ=(goodRecovery ψ α c)ᴴ := by
    have h := congrArg Matrix.conjTranspose (hr c)
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      accessSupport_adjoint] using h
  unfold krausMap
  apply Finset.sum_congr rfl
  intro c _
  calc
    _=(goodRecovery ψ α c*accessSupport ρ α)*Y*
        (accessSupport ρ α*(goodRecovery ψ α c)ᴴ) := by simp only [Matrix.mul_assoc]
    _=goodRecovery ψ α c*Y*(goodRecovery ψ α c)ᴴ := by rw [hr,hl]
end FiniteSource

theorem inverse_sqrt_square (a : ℝ) (ha : 0<a) :
    (Real.sqrt a)⁻¹*(Real.sqrt a)⁻¹=a⁻¹ := by
  rw [← mul_inv,← pow_two,Real.sq_sqrt (le_of_lt ha)]

def uniformRoot (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] : CMatrix I I :=
  (Real.sqrt (Fintype.card I : ℝ))⁻¹ • (1 : CMatrix I I)

theorem uniform_matrix_real (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    (maximallyMixed I).matrix=(Fintype.card I : ℝ)⁻¹ • (1 : CMatrix I I) := by
  have hm : (maximallyMixed I).matrix=(Fintype.card I : ℂ)⁻¹ • (1 : CMatrix I I) := by
    ext i j
    by_cases he : i=j <;>
      simp [maximallyMixed,Matrix.diagonal_apply,Matrix.smul_apply,Matrix.one_apply,he]
  have hc : (Fintype.card I : ℂ)⁻¹=(((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  simpa only [Complex.coe_smul] using hm.trans (congrArg (fun z : ℂ => z • (1 : CMatrix I I)) hc)

theorem uniformRoot_positive (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    (uniformRoot I).PosSemidef := by
  exact (Matrix.PosSemidef.one : (1 : CMatrix I I).PosSemidef).smul
    (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem uniformRoot_square (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    uniformRoot I*uniformRoot I=(maximallyMixed I).matrix := by
  have hd : 0<(Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [uniform_matrix_real]
  simp only [uniformRoot,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul]
  rw [inverse_sqrt_square _ hd]

theorem uniformRoot_is_CFCsqrt (I : Type*) [Fintype I] [DecidableEq I] [Nonempty I] :
    CFC.sqrt ((maximallyMixed I).matrix)=uniformRoot I :=
  CFC.sqrt_unique (uniformRoot_square I) (uniformRoot_positive I).nonneg

section ActualOriginal
variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {n : ℕ} {order : ClassicalWires D F Z ≃ Fin n}

def originalOutput (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) := (accessMarginal (coherentScheduleState S c J)).matrix

def flatInverse (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) := (originalAlpha S c J)⁻¹ • originalSupport S c J

def inverseRoot (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) := (Real.sqrt (originalAlpha S c J))⁻¹ • originalSupport S c J

def actualAdjoint (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J)))
      (Basis (Selected (accessSet (order:=order) c J)))) :
    CMatrix (Basis D) (Basis D) :=
  krausMap (fun k => ((accessEncodingChannel S c J).op k)ᴴ) Y

theorem originalOutput_positive (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : (originalOutput S c J).PosSemidef :=
  (accessMarginal (coherentScheduleState S c J)).positive

theorem originalSupport_positive (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : (originalSupport S c J).PosSemidef := by
  exact (accessMarginal (coherentScheduleState S c J)).positive.smul
    (inv_nonneg.mpr (le_of_lt (originalAlpha_pos S c J)))

theorem originalOutput_eq (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    originalOutput S c J=originalAlpha S c J • originalSupport S c J := by
  simp only [originalOutput,originalSupport,accessSupport,smul_smul,
    mul_inv_cancel₀ (ne_of_gt (originalAlpha_pos S c J)),one_smul]

theorem originalOutput_is_channel_reference (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    krausMap (accessEncodingChannel S c J).op (maximallyMixed (Basis D)).matrix=originalOutput S c J := by
  exact congrArg (fun ρ => ρ.matrix) (original_uniform_output S c J)

theorem actualAdjoint_compression (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _) :
    actualAdjoint S c J (originalSupport S c J*Y*originalSupport S c J)=actualAdjoint S c J Y := by
  classical
  unfold actualAdjoint
  rw [← original_scaled_good_is_actual_adjoint S c J (originalSupport S c J*Y*originalSupport S c J),
    ← original_scaled_good_is_actual_adjoint S c J Y]
  exact congrArg (fun M => ((Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ)) • M)
    (good_support_compression (coherentScheduleState S c J)
      (fun r a t => originalKet S c J (r,(a,t))) (originalKet_matrix S c J)
      (originalAlpha S c J) (originalAlpha_pos S c J) (originalAlpha_flat S c J) Y)

theorem actualAdjoint_real_smul (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) (a : ℝ)
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _) :
    actualAdjoint S c J (a • Y)=a • actualAdjoint S c J Y := by
  simpa only [actualAdjoint,Complex.coe_smul] using
    krausMap_smul (fun k => ((accessEncodingChannel S c J).op k)ᴴ) (a : ℂ) Y

theorem flatInverse_positive (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : (flatInverse S c J).PosSemidef :=
  (originalSupport_positive S c J).smul (inv_nonneg.mpr (le_of_lt (originalAlpha_pos S c J)))

theorem output_mul_inverse (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    originalOutput S c J*flatInverse S c J=originalSupport S c J := by
  rw [originalOutput_eq]
  simp only [flatInverse,Matrix.smul_mul,Matrix.mul_smul,originalSupport_square,
    smul_smul,inv_mul_cancel₀ (ne_of_gt (originalAlpha_pos S c J)),one_smul]

theorem inverse_mul_output (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    flatInverse S c J*originalOutput S c J=originalSupport S c J := by
  rw [originalOutput_eq]
  simp only [flatInverse,Matrix.smul_mul,Matrix.mul_smul,originalSupport_square,
    smul_smul,mul_inv_cancel₀ (ne_of_gt (originalAlpha_pos S c J)),one_smul]

theorem flatInverse_Penrose (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    originalOutput S c J*flatInverse S c J*originalOutput S c J=originalOutput S c J ∧
    flatInverse S c J*originalOutput S c J*flatInverse S c J=flatInverse S c J ∧
    (originalOutput S c J*flatInverse S c J)ᴴ=originalOutput S c J*flatInverse S c J ∧
    (flatInverse S c J*originalOutput S c J)ᴴ=flatInverse S c J*originalOutput S c J := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [output_mul_inverse,originalOutput_eq]
    simp only [Matrix.mul_smul,originalSupport_square]
  · rw [inverse_mul_output]
    simp only [flatInverse,Matrix.mul_smul,originalSupport_square]
  · rw [output_mul_inverse,originalSupport_adjoint]
  · rw [inverse_mul_output,originalSupport_adjoint]

theorem inverseRoot_positive (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : (inverseRoot S c J).PosSemidef :=
  (originalSupport_positive S c J).smul (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem inverseRoot_square (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    inverseRoot S c J*inverseRoot S c J=flatInverse S c J := by
  simp only [inverseRoot,flatInverse,Matrix.smul_mul,Matrix.mul_smul,
    originalSupport_square,smul_smul]
  rw [inverse_sqrt_square _ (originalAlpha_pos S c J)]

theorem inverseRoot_is_CFCsqrt (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    CFC.sqrt (flatInverse S c J)=inverseRoot S c J :=
  CFC.sqrt_unique (inverseRoot_square S c J) (inverseRoot_positive S c J).nonneg

theorem output_is_CFCsqrt (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    CFC.sqrt (originalOutput S c J)=Real.sqrt (originalAlpha S c J) • originalSupport S c J := by
  have hp := (originalSupport_positive S c J).smul (Real.sqrt_nonneg (originalAlpha S c J))
  have hs : (Real.sqrt (originalAlpha S c J) • originalSupport S c J)*
      (Real.sqrt (originalAlpha S c J) • originalSupport S c J)=originalOutput S c J := by
    rw [originalOutput_eq]
    simp only [Matrix.smul_mul,Matrix.mul_smul,originalSupport_square,smul_smul]
    rw [← pow_two,Real.sq_sqrt (le_of_lt (originalAlpha_pos S c J))]
  exact CFC.sqrt_unique hs hp.nonneg

theorem inverseRoot_support (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    originalSupport S c J*inverseRoot S c J=inverseRoot S c J ∧
      inverseRoot S c J*originalSupport S c J=inverseRoot S c J := by
  constructor <;> simp only [inverseRoot,Matrix.mul_smul,Matrix.smul_mul,originalSupport_square]

theorem inverseRoot_off_support (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    inverseRoot S c J*(1-originalSupport S c J)=0 ∧
      (1-originalSupport S c J)*inverseRoot S c J=0 := by
  constructor
  · rw [Matrix.mul_sub,Matrix.mul_one,(inverseRoot_support S c J).2,sub_self]
  · rw [Matrix.sub_mul,Matrix.one_mul,(inverseRoot_support S c J).1,sub_self]

theorem supported_root_inverse (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    CFC.sqrt (originalOutput S c J)*inverseRoot S c J=originalSupport S c J ∧
      inverseRoot S c J*CFC.sqrt (originalOutput S c J)=originalSupport S c J := by
  have hn : Real.sqrt (originalAlpha S c J)≠0 := ne_of_gt (Real.sqrt_pos.mpr (originalAlpha_pos S c J))
  constructor <;> simp only [output_is_CFCsqrt,inverseRoot,Matrix.smul_mul,Matrix.mul_smul,
    originalSupport_square,smul_smul,mul_inv_cancel₀ hn,inv_mul_cancel₀ hn,one_smul]

theorem inverseRoot_sandwich (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    inverseRoot S c J*originalOutput S c J*inverseRoot S c J=originalSupport S c J := by
  have hs := inverse_sqrt_square _ (originalAlpha_pos S c J)
  have hc : ((Real.sqrt (originalAlpha S c J))⁻¹*originalAlpha S c J)*
      (Real.sqrt (originalAlpha S c J))⁻¹=1 := by
    calc
      _=((Real.sqrt (originalAlpha S c J))⁻¹*(Real.sqrt (originalAlpha S c J))⁻¹)*originalAlpha S c J := by ring
      _=1 := by rw [hs,inv_mul_cancel₀ (ne_of_gt (originalAlpha_pos S c J))]
  rw [mul_assoc] at hc
  rw [originalOutput_eq]
  simp only [inverseRoot,Matrix.smul_mul,Matrix.mul_smul,originalSupport_square,
    smul_smul,hc,one_smul]

-- This is the ordinary positive-root Petz expression, NOT an alias for a scaled adjoint.
-- flatInverse is certified above by all FOUR Moore--Penrose identities, with zero off support.
def ordinaryPetz (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J)))
      (Basis (Selected (accessSet (order:=order) c J)))) : CMatrix (Basis D) (Basis D) :=
  CFC.sqrt ((maximallyMixed (Basis D)).matrix) *
    actualAdjoint S c J (CFC.sqrt (flatInverse S c J)*Y*CFC.sqrt (flatInverse S c J)) *
      CFC.sqrt ((maximallyMixed (Basis D)).matrix)

def ordinaryPetzKraus (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (k : (F → Bool) × ((Unit × Unit) × Basis (Unselected (accessSet (order:=order) c J)))) :
    CMatrix (Basis D) (Basis (Selected (accessSet (order:=order) c J))) :=
  CFC.sqrt ((maximallyMixed (Basis D)).matrix) * ((accessEncodingChannel S c J).op k)ᴴ *
    CFC.sqrt (flatInverse S c J)

theorem ordinaryPetz_as_kraus (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _) :
    ordinaryPetz S c J Y=krausMap (ordinaryPetzKraus S c J) Y := by
  have hS : (CFC.sqrt ((maximallyMixed (Basis D)).matrix))ᴴ=
      CFC.sqrt ((maximallyMixed (Basis D)).matrix) := by
    rw [uniformRoot_is_CFCsqrt]
    exact (uniformRoot_positive (Basis D)).isHermitian.eq
  have hQ : (CFC.sqrt (flatInverse S c J))ᴴ=CFC.sqrt (flatInverse S c J) := by
    rw [inverseRoot_is_CFCsqrt]
    exact (inverseRoot_positive S c J).isHermitian.eq
  unfold ordinaryPetz ordinaryPetzKraus actualAdjoint krausMap
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.conjTranspose_mul,hS,hQ,Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

theorem ordinaryPetz_positive (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _) (hY : Y.PosSemidef) :
    (ordinaryPetz S c J Y).PosSemidef := by
  rw [ordinaryPetz_as_kraus]
  exact krausMap_positive _ Y hY

theorem ordinaryPetz_real_coefficient (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _) :
    ordinaryPetz S c J Y=
      ((Fintype.card (Basis D) : ℝ)*originalAlpha S c J)⁻¹ • actualAdjoint S c J Y := by
  have hd : 0<(Fintype.card (Basis D) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hinner : inverseRoot S c J*Y*inverseRoot S c J=
      (originalAlpha S c J)⁻¹ • (originalSupport S c J*Y*originalSupport S c J) := by
    simp only [inverseRoot,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [inverse_sqrt_square _ (originalAlpha_pos S c J)]
  have hc : ((Real.sqrt (Fintype.card (Basis D) : ℝ))⁻¹*(originalAlpha S c J)⁻¹)*
      (Real.sqrt (Fintype.card (Basis D) : ℝ))⁻¹=
        ((Fintype.card (Basis D) : ℝ)*originalAlpha S c J)⁻¹ := by
    calc
      _=((Real.sqrt (Fintype.card (Basis D) : ℝ))⁻¹*
          (Real.sqrt (Fintype.card (Basis D) : ℝ))⁻¹)*(originalAlpha S c J)⁻¹ := by ring
      _=(Fintype.card (Basis D) : ℝ)⁻¹*(originalAlpha S c J)⁻¹ := by
        rw [inverse_sqrt_square _ hd]
      _=_ := by rw [mul_inv]
  rw [mul_assoc] at hc
  unfold ordinaryPetz
  simp only [uniformRoot_is_CFCsqrt,inverseRoot_is_CFCsqrt]
  rw [hinner,actualAdjoint_real_smul,actualAdjoint_compression]
  simp only [uniformRoot,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    Matrix.mul_one,smul_smul,hc]

theorem ordinaryPetz_scaled_actual_adjoint (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _) :
    ordinaryPetz S c J Y=
      ((Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ))⁻¹ • actualAdjoint S c J Y := by
  rw [ordinaryPetz_real_coefficient]
  have hc : ((((Fintype.card (Basis D) : ℝ)*originalAlpha S c J)⁻¹ : ℝ) : ℂ)=
      ((Fintype.card (Basis D) : ℂ)*(originalAlpha S c J : ℂ))⁻¹ := by simp
  simpa only [Complex.coe_smul] using congrArg (fun z : ℂ => z • actualAdjoint S c J Y) hc

-- SAME actual complete CPTP family, including its UNIFORM off-support extension.
theorem actual_completed_is_uniform_Petz (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _) :
    krausMap (originalCompletedFamily S c J).op Y=
      ordinaryPetz S c J Y+
        Matrix.trace ((1-originalSupport S c J)*Y) • (maximallyMixed (Basis D)).matrix := by
  rw [original_completed_map_actual_adjoint,ordinaryPetz_scaled_actual_adjoint]
  rfl

theorem ordinaryPetz_supported_trace (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z))
    (Y : CMatrix (Basis (Selected (accessSet (order:=order) c J))) _) :
    Matrix.trace (ordinaryPetz S c J Y)=Matrix.trace (originalSupport S c J*Y) := by
  have ht := trace_krausMap (originalCompletedFamily S c J).op
    (originalCompletedFamily S c J).complete Y
  rw [actual_completed_is_uniform_Petz,Matrix.trace_add,Matrix.trace_smul,
    (maximallyMixed (Basis D)).trace_one,smul_eq_mul,mul_one] at ht
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub] at ht
  linear_combination ht

end ActualOriginal
end P2OriginalSupportedPetz

#print axioms P2OriginalSupportedPetz.amplitude_left_support
#print axioms P2OriginalSupportedPetz.good_right_support
#print axioms P2OriginalSupportedPetz.good_support_compression
#print axioms P2OriginalSupportedPetz.inverse_sqrt_square
#print axioms P2OriginalSupportedPetz.uniformRoot
#print axioms P2OriginalSupportedPetz.uniform_matrix_real
#print axioms P2OriginalSupportedPetz.uniformRoot_positive
#print axioms P2OriginalSupportedPetz.uniformRoot_square
#print axioms P2OriginalSupportedPetz.uniformRoot_is_CFCsqrt
#print axioms P2OriginalSupportedPetz.originalOutput
#print axioms P2OriginalSupportedPetz.flatInverse
#print axioms P2OriginalSupportedPetz.inverseRoot
#print axioms P2OriginalSupportedPetz.actualAdjoint
#print axioms P2OriginalSupportedPetz.originalOutput_positive
#print axioms P2OriginalSupportedPetz.originalSupport_positive
#print axioms P2OriginalSupportedPetz.originalOutput_eq
#print axioms P2OriginalSupportedPetz.originalOutput_is_channel_reference
#print axioms P2OriginalSupportedPetz.actualAdjoint_compression
#print axioms P2OriginalSupportedPetz.actualAdjoint_real_smul
#print axioms P2OriginalSupportedPetz.flatInverse_positive
#print axioms P2OriginalSupportedPetz.output_mul_inverse
#print axioms P2OriginalSupportedPetz.inverse_mul_output
#print axioms P2OriginalSupportedPetz.flatInverse_Penrose
#print axioms P2OriginalSupportedPetz.inverseRoot_positive
#print axioms P2OriginalSupportedPetz.inverseRoot_square
#print axioms P2OriginalSupportedPetz.inverseRoot_is_CFCsqrt
#print axioms P2OriginalSupportedPetz.output_is_CFCsqrt
#print axioms P2OriginalSupportedPetz.inverseRoot_support
#print axioms P2OriginalSupportedPetz.inverseRoot_off_support
#print axioms P2OriginalSupportedPetz.supported_root_inverse
#print axioms P2OriginalSupportedPetz.inverseRoot_sandwich
#print axioms P2OriginalSupportedPetz.ordinaryPetz
#print axioms P2OriginalSupportedPetz.ordinaryPetzKraus
#print axioms P2OriginalSupportedPetz.ordinaryPetz_as_kraus
#print axioms P2OriginalSupportedPetz.ordinaryPetz_positive
#print axioms P2OriginalSupportedPetz.ordinaryPetz_real_coefficient
#print axioms P2OriginalSupportedPetz.ordinaryPetz_scaled_actual_adjoint
#print axioms P2OriginalSupportedPetz.actual_completed_is_uniform_Petz
#print axioms P2OriginalSupportedPetz.ordinaryPetz_supported_trace
