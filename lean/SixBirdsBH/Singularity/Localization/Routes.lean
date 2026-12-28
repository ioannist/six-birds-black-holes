import SixBirdsBH.Singularity.Localization.Frame
import SixBirdsBH.Singularity.Localization.Scalar

/-! Actual complex route carriers for the SAME normalized growing sources
used by F36. The projected state family is not a classical label table. -/
noncomputable section
open scoped BigOperators Matrix Topology
namespace SixBirdsBH.Singularity.Localization
open SixBirdsQGGR Filter

def routeCell (j : Nat) (r : Fin (cellCount j)) : Finset (Sites j) := {r} ×ˢ Finset.univ
def routeVector (j : Nat) (plus : Bool) : Sites j → ℂ := fun p => normalizedRoute j plus p
def routeSpace (j : Nat) (plus : Bool) : Submodule ℂ (Sites j → ℂ) :=
  Submodule.span ℂ {routeVector j plus}
def routeUnion (j : Nat) : Submodule ℂ (Sites j → ℂ) := ⨆plus,routeSpace j plus
def broadVector (j : Nat) : Sites j → ℂ := fun _ => 1
def needleVector (j : Nat) : Sites j → ℂ := fun p => needle p

theorem route_vector_unit_energy (j : Nat) (plus : Bool) : energy (routeVector j plus)=1 := by
  simpa [energy,routeVector,Complex.normSq_ofReal,pow_two] using normalized_route_unit_norm j plus

theorem route_vector_nonzero (j : Nat) (plus : Bool) : routeVector j plus≠0 := by
  intro h
  have he := route_vector_unit_energy j plus
  rw [h] at he
  simp [energy] at he

theorem normalized_route_in_actual_carrier (j : Nat) (plus : Bool) :
    (fun p => (normalizedRoute j plus p : ℂ))∈routeSpace j plus :=
  Submodule.subset_span (by rfl)

theorem energy_smul {I : Type*} [Fintype I] (a : ℂ) (v : I → ℂ) :
    energy (a • v)=Complex.normSq a*energy v := by
  simp [energy,Complex.normSq_mul,Finset.mul_sum]

theorem cell_energy_smul {I : Type*} [Fintype I] (B : Finset I) (a : ℂ) (v : I → ℂ) :
    cellEnergy B (a • v)=Complex.normSq a*cellEnergy B v := by
  simp [cellEnergy,Complex.normSq_mul,Finset.mul_sum]

theorem cell_ratio_smul {I : Type*} [Fintype I] (B : Finset I) (a : ℂ) (ha : a≠0) (v : I → ℂ) :
    cellRatio B (a • v)=cellRatio B v := by
  unfold cellRatio
  rw [cell_energy_smul,energy_smul]
  exact mul_div_mul_left _ _ (ne_of_gt (Complex.normSq_pos.mpr ha))

theorem actual_route_cell_energy (j : Nat) (plus : Bool) (r : Fin (cellCount j)) :
    cellEnergy (routeCell j r) (routeVector j plus)=
      if r.val=0 then (1+(delta j)^2)/((cellCount j : ℝ)+(delta j)^2)
      else 1/((cellCount j : ℝ)+(delta j)^2) := by
  have hs := Real.sq_sqrt (le_of_lt (route_norm_sq_pos j))
  have hk : (0 : ℝ)<cellCount j := by exact_mod_cast cellCount_pos j
  have hd : (cellCount j : ℝ)+(delta j)^2≠0 := by positivity
  simp only [cellEnergy,routeCell,Finset.sum_product,Finset.sum_singleton,routeVector,
    Complex.normSq_ofReal,← pow_two,normalizedRoute,div_pow,hs]
  by_cases hr : r.val=0 <;> cases plus <;>
    simp [rawRoute,broad,needle,hr,Fin.sum_univ_succ,routeNormSq] <;> field_simp <;> ring

/-- Every nonzero complex coefficient direction of the actual line is
covered, not only the two real source vectors. -/
theorem route_localization_exact (j : Nat) (plus : Bool) :
    localizationIndex (routeSpace j plus) (routeCell j)=
      (1+(delta j)^2)/((cellCount j : ℝ)+(delta j)^2) := by
  have hk : (0 : ℝ)<cellCount j := by exact_mod_cast cellCount_pos j
  have hden : (0 : ℝ)<(cellCount j : ℝ)+(delta j)^2 := by positivity
  apply le_antisymm
  · apply localization_bound _ _ _ (by positivity)
    intro v hv hne r
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hv
    have han : a≠0 := by
      intro h
      apply hne
      rw [← ha,h,zero_smul]
    rw [← ha,cell_ratio_smul _ a han,cellRatio,route_vector_unit_energy,div_one,actual_route_cell_energy]
    split_ifs
    · exact le_rfl
    · exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (delta j)]) hden.le
  · have h := ratio_le_localization (routeSpace j plus) (routeCell j) (routeVector j plus)
      (normalized_route_in_actual_carrier j plus) (route_vector_nonzero j plus) 0
    rw [cellRatio,route_vector_unit_energy,div_one,actual_route_cell_energy] at h
    simpa using h

theorem needle_cubic (j : Nat) (p : Sites j) : (needle p)^3=needle p := by
  rcases p with ⟨r,s⟩
  by_cases hr : r.val=0 <;> fin_cases s <;> norm_num [needle,hr]
theorem needle_fourth (j : Nat) (p : Sites j) : (needle p)^4=(needle p)^2 := by
  rcases p with ⟨r,s⟩
  by_cases hr : r.val=0 <;> fin_cases s <;> norm_num [needle,hr]

/-- Universal moment identity behind the ACTUAL diagonal dispersion; the
weights A,B are arbitrary, not fitted to one table of states. -/
theorem centered_needle_moments (j : Nat) (A B : ℝ) :
    (∑p : Sites j,(A*needle p+B*((needle p)^2-(cellCount j : ℝ)⁻¹))^2)=
      2*A^2+2*B^2*(1-(cellCount j : ℝ)⁻¹) := by
  have hk : (cellCount j : ℝ)≠0 := by exact_mod_cast ne_of_gt (cellCount_pos j)
  have he (p : Sites j) :
      (A*needle p+B*((needle p)^2-(cellCount j : ℝ)⁻¹))^2=
      A^2*(needle p)^2+2*A*B*(needle p)^3-
      (2*A*B/(cellCount j : ℝ))*needle p+B^2*(needle p)^4-
      (2*B^2/(cellCount j : ℝ))*(needle p)^2+B^2/(cellCount j : ℝ)^2 := by ring
  simp_rw [he,needle_cubic,needle_fourth]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    needle_sum,needle_sq_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem actual_route_centered_diagonal (j : Nat) (plus : Bool) (p : Sites j) :
    (normalizedRoute j plus p)^2-1/(2*(cellCount j : ℝ))=
      ((if plus then 1 else -1)*delta j/((cellCount j : ℝ)+(delta j)^2))*needle p+
      ((delta j)^2/(2*((cellCount j : ℝ)+(delta j)^2)))*
        ((needle p)^2-(cellCount j : ℝ)⁻¹) := by
  have hk : (cellCount j : ℝ)≠0 := by exact_mod_cast ne_of_gt (cellCount_pos j)
  have hden : (cellCount j : ℝ)+(delta j)^2≠0 := by
    have hp : (0 : ℝ)<cellCount j := by exact_mod_cast cellCount_pos j
    positivity
  unfold normalizedRoute
  rw [div_pow,Real.sq_sqrt (le_of_lt (route_norm_sq_pos j))]
  cases plus <;> simp [rawRoute,broad,routeNormSq] <;> field_simp <;> ring

def routeDispersionSquared (j : Nat) (plus : Bool) : ℝ :=
  ∑p : Sites j,((normalizedRoute j plus p)^2-1/(2*(cellCount j : ℝ)))^2

theorem actual_route_dispersion (j : Nat) (plus : Bool) :
    routeDispersionSquared j plus=
      (2*(delta j)^2+(delta j)^4*(1-(cellCount j : ℝ)⁻¹)/2)/
        ((cellCount j : ℝ)+(delta j)^2)^2 := by
  have hk : (cellCount j : ℝ)≠0 := by exact_mod_cast ne_of_gt (cellCount_pos j)
  have hden : (cellCount j : ℝ)+(delta j)^2≠0 := by
    have hp : (0 : ℝ)<cellCount j := by exact_mod_cast cellCount_pos j
    positivity
  unfold routeDispersionSquared
  simp_rw [actual_route_centered_diagonal]
  rw [centered_needle_moments]
  cases plus <;> simp <;> field_simp [hk,hden] <;> ring

theorem actual_route_dispersion_scalar (j : Nat) (plus : Bool) :
    routeDispersionSquared j plus=
      SixBirdsBH.Singularity.Localization.ScalarBounds.routeDispersion (cellCount j) := by
  simpa [delta,SixBirdsBH.Singularity.Localization.ScalarBounds.routeDispersion] using actual_route_dispersion j plus

end SixBirdsBH.Singularity.Localization
