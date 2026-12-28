import SixBirdsBH.Interior.NonIsometric

/-! Actual phase-sensitive low-subspace return of the COMPLETE channel, not
merely return of its computational-basis densities. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Interior.NonIsometric
open SixBirdsQGGR SixBirdsBH.Recovery SixBirdsBH.Evaporation

theorem low_inclusion_isometry : IsEncoding lowInclusion := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lowInclusion,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ]

theorem channel_low_left : channelOp false*lowInclusion=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [channelOp,lowInclusion,Matrix.mul_apply,Fin.sum_univ_succ]

theorem channel_low_right : channelOp true*lowInclusion=0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [channelOp,lowInclusion,Matrix.mul_apply,Fin.sum_univ_succ]

/-- Every quantum operator, including every off-diagonal coherence, returns. -/
theorem channel_low_all_matrices (A : CMatrix (Fin 2) (Fin 2)) :
    krausMap channelOp (lowInclusion*A*lowInclusionᴴ)=A := by
  have he (k : Bool) : channelOp k*(lowInclusion*A*lowInclusionᴴ)*(channelOp k)ᴴ=
      (channelOp k*lowInclusion)*A*(channelOp k*lowInclusion)ᴴ := by
    simp [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  unfold krausMap
  simp_rw [he]
  simp [Fintype.sum_bool,channel_low_left,channel_low_right]
  rw [← Matrix.conjTranspose_mul,channel_low_left,Matrix.conjTranspose_one,Matrix.mul_one]

theorem channel_low_all_densities (ρ : Density (Fin 2)) :
    collisionFamily.apply (ρ.encode lowInclusion low_inclusion_isometry)=ρ := by
  apply density_ext
  exact channel_low_all_matrices ρ.matrix

/-- The low observable target is the compression by the actual inclusion. -/
def lowObservable : CMatrix (Fin 2) (Fin 2) := lowInclusionᴴ*O*lowInclusion

theorem low_observable_chart : lowObservable=Matrix.diagonal ![1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lowObservable,lowInclusion,O,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.diagonal_apply,Fin.sum_univ_succ,Matrix.cons_val,map_ofNat]

theorem actual_low_readout_transport (ρ : Density (Fin 2)) :
    Matrix.trace ((ρ.encode lowInclusion low_inclusion_isometry).matrix*O)=
      Matrix.trace ((collisionFamily.apply (ρ.encode lowInclusion low_inclusion_isometry)).matrix*lowObservable) := by
  rw [channel_low_all_densities]
  change Matrix.trace ((lowInclusion*ρ.matrix*lowInclusionᴴ)*O)=_
  rw [Matrix.trace_mul_comm,trace_encoded_pairing,Matrix.trace_mul_comm]
  rfl

end SixBirdsBH.Interior.NonIsometric
