import SixBirdsBH.Singularity.Localization.Union
import SixBirdsBH.Singularity.Localization.Frame

/-! The actual coherent Bool-route union is represented by an explicit
orthonormal frame. Its trace and diagonal capacity are those of the rank-two
span projector, not the incoherent average of two rank-one source densities. -/
noncomputable section
open scoped BigOperators Matrix Topology
namespace SixBirdsBH.Singularity.Localization
open SixBirdsQGGR Filter

def unionFrameReal (j : Nat) (p : Sites j) (s : Fin 2) : ℝ :=
  if s=0 then 1/Real.sqrt (2*(cellCount j : ℝ)) else needle p/Real.sqrt 2
def unionFrame (j : Nat) : CMatrix (Sites j) (Fin 2) := fun p s => unionFrameReal j p s

theorem union_real_gram (j : Nat) (a b : Fin 2) :
    (∑p : Sites j,unionFrameReal j p a*unionFrameReal j p b)=if a=b then 1 else 0 := by
  have hk : (cellCount j : ℝ)≠0 := by exact_mod_cast ne_of_gt (cellCount_pos j)
  have hs : (Real.sqrt (2*(cellCount j : ℝ)))^2=2*(cellCount j : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
  have h2 : (Real.sqrt (2 : ℝ))^2=2 := by norm_num
  have hc (s : Fin 2) : s=0 ∨ s=1 := by omega
  rcases hc a with rfl|rfl <;> rcases hc b with rfl|rfl
  · change (∑p : Sites j,(1/Real.sqrt (2*(cellCount j : ℝ)))*(1/Real.sqrt (2*(cellCount j : ℝ))))=1
    have he : (1/Real.sqrt (2*(cellCount j : ℝ)))*(1/Real.sqrt (2*(cellCount j : ℝ)))=
        1/(2*(cellCount j : ℝ)) := by rw [←pow_two,div_pow,one_pow,hs]
    simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  · change (∑p : Sites j,(1/Real.sqrt (2*(cellCount j : ℝ)))*(needle p/Real.sqrt 2))=0
    simp_rw [div_mul_div_comm,one_mul]
    rw [←Finset.sum_div,needle_sum]
    simp
  · change (∑p : Sites j,(needle p/Real.sqrt 2)*(1/Real.sqrt (2*(cellCount j : ℝ))))=0
    simp_rw [div_mul_div_comm,mul_one]
    rw [←Finset.sum_div,needle_sum]
    simp
  · change (∑p : Sites j,(needle p/Real.sqrt 2)*(needle p/Real.sqrt 2))=1
    simp_rw [←pow_two,div_pow]
    rw [←Finset.sum_div,needle_sq_sum,h2]
    norm_num

theorem union_frame_orthonormal (j : Nat) : (unionFrame j)ᴴ*unionFrame j=1 := by
  ext a b
  change (∑p,star (unionFrameReal j p a : ℂ)*(unionFrameReal j p b : ℂ))=
    if a=b then 1 else 0
  simp only [Complex.star_def,Complex.conj_ofReal]
  have h := union_real_gram j a b
  split_ifs at * <;> exact_mod_cast h

theorem union_frame_zero (j : Nat) :
    (unionFrame j).col 0=((Real.sqrt (2*(cellCount j : ℝ)) : ℂ)⁻¹) • broadVector j := by
  ext p
  simp [Matrix.col,Matrix.transpose_apply,unionFrame,unionFrameReal,broadVector]

theorem union_frame_one (j : Nat) :
    (unionFrame j).col 1=((Real.sqrt 2 : ℂ)⁻¹) • needleVector j := by
  ext p
  simp [Matrix.col,Matrix.transpose_apply,unionFrame,unionFrameReal,needleVector,div_eq_mul_inv,mul_comm]

theorem union_frame_space (j : Nat) : frameSpace (unionFrame j)=routeUnion j := by
  rw [actual_coherent_span]
  have ha : broadVector j∈broadNeedleSpace j := Submodule.subset_span (by simp)
  have hw : needleVector j∈broadNeedleSpace j := Submodule.subset_span (by simp)
  have hcol (s : Fin 2) : (unionFrame j).col s∈frameSpace (unionFrame j) := by
    rw [frameSpace,Matrix.range_mulVecLin]
    exact Submodule.subset_span ⟨s,rfl⟩
  have hsa : (Real.sqrt (2*(cellCount j : ℝ)) : ℂ)≠0 := by
    have hk : (0 : ℝ)<cellCount j := by exact_mod_cast cellCount_pos j
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by positivity : (0 : ℝ)<2*cellCount j))
  have hsw : (Real.sqrt 2 : ℂ)≠0 := by norm_num
  apply le_antisymm
  · rw [frameSpace,Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro v ⟨s,rfl⟩
    have hc : s=0 ∨ s=1 := by omega
    rcases hc with rfl|rfl
    · rw [union_frame_zero]
      exact (broadNeedleSpace j).smul_mem _ ha
    · rw [union_frame_one]
      exact (broadNeedleSpace j).smul_mem _ hw
  · apply Submodule.span_le.mpr
    intro v hv
    rcases Set.mem_insert_iff.mp hv with h|h
    · subst v
      have h := (frameSpace (unionFrame j)).smul_mem (Real.sqrt (2*(cellCount j : ℝ)) : ℂ) (hcol 0)
      rw [union_frame_zero,smul_smul,mul_inv_cancel₀ hsa,one_smul] at h
      exact h
    · have he : v=needleVector j := by simpa using h
      subst v
      have h := (frameSpace (unionFrame j)).smul_mem (Real.sqrt 2 : ℂ) (hcol 1)
      rw [union_frame_one,smul_smul,mul_inv_cancel₀ hsw,one_smul] at h
      exact h

theorem union_actual_dimension (j : Nat) : Module.finrank ℂ (routeUnion j)=2 := by
  rw [←union_frame_space]
  simpa using frame_dimension (unionFrame j) (union_frame_orthonormal j)

theorem union_frame_diagonal (j : Nat) (p : Sites j) :
    (frameProjector (unionFrame j) p p).re=
      1/(2*(cellCount j : ℝ))+(needle p)^2/2 := by
  have hs : (Real.sqrt (2*(cellCount j : ℝ)))^2=2*(cellCount j : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
  have h2 : (Real.sqrt (2 : ℝ))^2=2 := by norm_num
  have he : (frameProjector (unionFrame j) p p).re=
      ∑s : Fin 2,(unionFrameReal j p s)^2 := by
    simp [frameProjector,unionFrame,Matrix.mul_apply,Matrix.conjTranspose_apply,
      ←Complex.ofReal_mul,←Complex.ofReal_sum,←pow_two] <;>
      simp only [←Complex.ofReal_pow,Complex.ofReal_re]
  rw [he,Fin.sum_univ_two]
  change (1/Real.sqrt (2*(cellCount j : ℝ)))^2+(needle p/Real.sqrt 2)^2=_
  rw [div_pow,div_pow,one_pow,hs,h2]

theorem union_actual_dispersion (j : Nat) :
    (∑p : Sites j,((frameProjector (unionFrame j) p p).re-
      (2 : ℝ)/(Fintype.card (Sites j) : ℝ))^2)=(1-(cellCount j : ℝ)⁻¹)/2 := by
  have hk : (cellCount j : ℝ)≠0 := by exact_mod_cast ne_of_gt (cellCount_pos j)
  have he (p : Sites j) : (frameProjector (unionFrame j) p p).re-
      (2 : ℝ)/(Fintype.card (Sites j) : ℝ)=
      (0 : ℝ)*needle p+(1/2)*((needle p)^2-(cellCount j : ℝ)⁻¹) := by
    rw [union_frame_diagonal]
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    ring
  simp_rw [he]
  rw [centered_needle_moments]
  ring

theorem union_actual_symmetric_capacity (j : Nat) :
    symmetricCapacity (unionFrame j) (cellCount j)=
      2/(cellCount j : ℝ)+Real.sqrt (1-(cellCount j : ℝ)⁻¹) := by
  have hk : (0 : ℝ)<cellCount j := by exact_mod_cast cellCount_pos j
  have hki : (cellCount j : ℝ)⁻¹≤1 := by
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (ne_of_gt (cellCount_pos j)))
  have hh : 0≤1-(cellCount j : ℝ)⁻¹ := by linarith
  have hs : ((cellCount j : ℝ)*2)/(cellCount j : ℝ)=2 := by field_simp
  simp only [symmetricCapacity,Fintype.card_fin,Nat.cast_ofNat]
  rw [union_actual_dispersion]
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
  rw [hs]
  congr 1
  have ha : (Real.sqrt 2*Real.sqrt ((1-(cellCount j : ℝ)⁻¹)/2))^2=
      1-(cellCount j : ℝ)⁻¹ := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ)≤2),Real.sq_sqrt (by positivity)]
    ring
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp
    (ha.trans (Real.sq_sqrt hh).symm)

end SixBirdsBH.Singularity.Localization
