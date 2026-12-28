import SixBirdsBH.Adequacy.QuantumLinear
import SixBirdsBH.Recovery.BellMixtures
import SixBirdsNeedles.XiCore.Residual

noncomputable section
open scoped BigOperators Matrix InnerProductSpace
namespace SixBirdsBH.Adequacy
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsNeedles.XiCore

/-- A hidden three-way physical mixture of I,I,Z. Its coherence multiplier
is 1/3, so it is linearly invertible but its inverse is not a quantum channel. -/
def phaseBranch (b : Fin 3) : KrausFamily Qubit Qubit Unit :=
  isometryFamily (if b=2 then zMatrix else 1) (by
    by_cases hb : b=2
    · simp only [if_pos hb]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [IsEncoding,zMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ]
    · simp [hb,IsEncoding])

def noisyPhase : KrausFamily Qubit Qubit (Fin 3 × Unit) := uniformFamily phaseBranch

theorem noisyPhase_map_entry (P : CMatrix Qubit Qubit) (i j : Qubit) :
    krausMap noisyPhase.op P i j=if i=j then P i j else (1/3 : ℂ)*P i j := by
  rw [noisyPhase,uniformFamily_map]
  fin_cases i <;> fin_cases j <;>
    simp [phaseBranch,isometryFamily,krausMap,Matrix.sum_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.vecMul,dotProduct,zMatrix,Fin.sum_univ_succ,Qubit] <;> ring

theorem noisyPhase_map_injective : Function.Injective (krausMap noisyPhase.op) := by
  intro P Q h
  ext i j
  have he := congrArg (fun M : CMatrix Qubit Qubit => M i j) h
  dsimp only at he
  rw [noisyPhase_map_entry,noisyPhase_map_entry] at he
  by_cases hij : i=j
  · simpa only [if_pos hij] using he
  · simp only [if_neg hij] at he
    exact mul_left_cancel₀ (by norm_num : (1/3 : ℂ)≠0) he

def noisyPhaseChoi : Density (Qubit × Qubit) := (noisyPhase.withReference Qubit).apply (bellDensity Qubit)

theorem phaseBranch_zero : phaseBranch 0=isometryFamily (1 : CMatrix Qubit Qubit) (by simp [IsEncoding]) := by
  simp [phaseBranch]

theorem phaseBranch_choi_two_entry :
    (((phaseBranch 2).withReference Qubit).apply (bellDensity Qubit)).matrix (0,0) (1,1)=(-1/2 : ℂ) := by
  rw [KrausFamily.withReference_entry]
  norm_num [phaseBranch,isometryFamily,bell_density_entry,zMatrix,Fin.sum_univ_succ,Qubit]

theorem noisyPhase_no_coherent_recovery : ¬CoherentRecovery noisyPhaseChoi := by
  rintro ⟨k,M,hM⟩
  let ρ := fun b : Fin 3 => (M.withReference Qubit).apply
    (((phaseBranch b).withReference Qubit).apply (bellDensity Qubit))
  have havg : (bellDensity Qubit).matrix=(Fintype.card (Fin 3) : ℂ)⁻¹ • ∑ b,(ρ b).matrix := by
    have hh := congrArg Density.matrix hM
    change krausMap (M.withReference Qubit).op noisyPhaseChoi.matrix=(bellDensity Qubit).matrix at hh
    rw [noisyPhaseChoi,noisyPhase,uniformFamily_reference,krausMap_smul,krausMap_sum] at hh
    exact hh.symm
  have hall := uniform_bell_extreme ρ havg
  have hzero : (M.withReference Qubit).apply (bellDensity Qubit)=bellDensity Qubit := by
    have hh := hall 0
    dsimp only [ρ] at hh
    rw [phaseBranch_zero,isometryFamily_reference] at hh
    simpa [Density.encode] using hh
  have hid (P : CMatrix Qubit Qubit) : krausMap M.op P=P := by
    have hh := M.recovery_left_inverse (bellDensity Qubit) hzero P
    rwa [encodedOperator_bell] at hh
  let σ := ((phaseBranch 2).withReference Qubit).apply (bellDensity Qubit)
  have hσ : (M.withReference Qubit).apply σ=σ := by
    apply density_ext
    ext ⟨r,a⟩ ⟨s,b⟩
    have hh := M.referenceBlock_apply σ r s
    rw [hid] at hh
    exact (congrArg (fun P : CMatrix Qubit Qubit => P a b) hh).symm
  have he := (hσ.symm.trans (hall 2))
  have hc := congrArg (fun τ : Density (Qubit × Qubit) => τ.matrix (0,0) (1,1)) he
  dsimp only at hc
  change (((phaseBranch 2).withReference Qubit).apply (bellDensity Qubit)).matrix (0,0) (1,1)= (bellDensity Qubit).matrix (0,0) (1,1) at hc
  rw [phaseBranch_choi_two_entry,bell_density_entry] at hc
  norm_num [Qubit] at hc

/-- Linear exact adequacy can hold although no physical coherent recovery
exists. This is a general CPTP control, not a primary Clifford evaporation
counterexample and not a substitute for auditing that narrower converse. -/
theorem noisyPhase_zero_linear_residual :
    xi (ContinuousLinearMap.id ℝ (HS.TracelessSpace Qubit)) noisyPhase.tracelessMap.toContinuousLinearMap=0 := by
  have he := exact_adequacy (ContinuousLinearMap.id ℝ (HS.TracelessSpace Qubit)) noisyPhase.tracelessMap.toContinuousLinearMap
  apply (he.1.trans (he.2.1.trans he.2.2)).mpr
  intro v hv
  have hm : krausMap noisyPhase.op (HS.toMatrix v.val)=0 :=
    congrArg (fun w : HS.TracelessSpace Qubit => HS.toMatrix w.val) hv
  have hz : krausMap noisyPhase.op (0 : CMatrix Qubit Qubit)=0 := by simp [krausMap]
  have hh := noisyPhase_map_injective (hm.trans hz.symm)
  apply Subtype.ext
  exact HS.toMatrix_injective hh

end SixBirdsBH.Adequacy
