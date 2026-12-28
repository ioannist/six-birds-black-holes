import SixBirdsBH.Singularity.Localization.Frame

/-! Every abstract finite complex subspace admits the actual orthonormal
matrix frame used by the localization theorem. No frame is an extra
recognition input to the resulting all-subspace theorem. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Singularity.Localization
open SixBirdsQGGR
variable {I C : Type*} [Fintype I] [DecidableEq I]

theorem every_subspace_has_orthonormal_frame (U : Submodule ℂ (I → ℂ)) :
    ∃ n : Nat,∃ Φ : CMatrix I (Fin n),Φᴴ*Φ=1 ∧ frameSpace Φ=U := by
  classical
  let e : EuclideanSpace ℂ I ≃ₗ[ℂ] (I → ℂ) := (EuclideanSpace.equiv I ℂ).toLinearEquiv
  let S : Submodule ℂ (EuclideanSpace ℂ I) := U.map e.symm.toLinearMap
  let B := stdOrthonormalBasis ℂ S
  let f : S →ₗ[ℂ] (I → ℂ) := e.toLinearMap.comp S.subtype
  let Φ : CMatrix I (Fin (Module.finrank ℂ S)) := fun i j => f (B j) i
  have hΦ : Φᴴ*Φ=1 := by
    ext j k
    have h := orthonormal_iff_ite.mp B.orthonormal j k
    change inner (𝕜 := ℂ) (B j : EuclideanSpace ℂ I) (B k : EuclideanSpace ℂ I)=
      (if j=k then 1 else 0) at h
    simpa [Φ,f,e,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm] using h
  refine ⟨Module.finrank ℂ S,Φ,hΦ,?_⟩
  have hcol (j : Fin (Module.finrank ℂ S)) : f (B j)∈U := by
    have hmem := (B j).property
    rcases hmem with ⟨v,hv,he⟩
    have hc : f (B j)=v := by
      change e (B j : EuclideanSpace ℂ I)=v
      rw [←he]
      exact e.apply_symm_apply v
    rw [hc]
    exact hv
  apply le_antisymm
  · rintro v ⟨a,rfl⟩
    have he : Φ*ᵥa=∑j,a j • f (B j) := by
      ext i
      simp [Φ,Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    change Φ*ᵥa∈U
    rw [he]
    exact U.sum_mem (fun j _ => U.smul_mem (a j) (hcol j))
  · intro v hv
    let s : S := ⟨e.symm v,⟨v,hv,rfl⟩⟩
    let a : Fin (Module.finrank ℂ S) → ℂ := fun j => B.repr s j
    refine ⟨a,?_⟩
    have hs := congrArg f (B.sum_repr s)
    simp only [map_sum,map_smul] at hs
    have hf : f s=v := by simp [f,s]
    rw [hf] at hs
    ext i
    have hi := congrFun hs i
    simpa [a,Φ,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using hi

/-- The original bound for EVERY abstract finite complex subspace, returning
its constructed projection and intrinsic dimension rather than requiring a
separately supplied frame witness. -/
theorem every_subspace_clipped_capacity [Fintype C]
    (U : Submodule ℂ (I → ℂ)) (cells : C → Finset I) (b : Nat)
    (hK : 0<Fintype.card C) (hN : 0<Fintype.card I)
    (hCard : ∀c,(cells c).card=b) (hSizes : Fintype.card C*b=Fintype.card I) :
    ∃ n : Nat,∃ Φ : CMatrix I (Fin n),Φᴴ*Φ=1 ∧ frameSpace Φ=U ∧
      Module.finrank ℂ U=n ∧
      localizationIndex U cells ≤ min 1 (symmetricCapacity Φ (Fintype.card C)) := by
  rcases every_subspace_has_orthonormal_frame U with ⟨n,Φ,hΦ,hU⟩
  refine ⟨n,Φ,hΦ,hU,?_,?_⟩
  · rw [←hU,frame_dimension Φ hΦ,Fintype.card_fin]
  · rw [←hU]
    exact actual_localization_clipped_capacity Φ hΦ cells b hK hN hCard hSizes

end SixBirdsBH.Singularity.Localization
