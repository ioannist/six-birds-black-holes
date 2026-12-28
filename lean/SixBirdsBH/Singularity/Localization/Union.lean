import SixBirdsBH.Singularity.Localization.Routes

/-! Actual coherent route span. The two normalized source vectors recover
the broad mode and a localized needle through complex linear combinations.
This is a subspace construction, not a mixture or a physical channel. -/
noncomputable section
open scoped BigOperators Matrix Topology
namespace SixBirdsBH.Singularity.Localization
open SixBirdsQGGR Filter

def broadNeedleSpace (j : Nat) : Submodule ℂ (Sites j → ℂ) :=
  Submodule.span ℂ {broadVector j,needleVector j}

theorem route_vector_decomposition (j : Nat) (plus : Bool) :
    routeVector j plus=
      ((Real.sqrt (routeNormSq j) : ℂ)⁻¹) • broadVector j+
      (((if plus then 1 else -1)*delta j/Real.sqrt (routeNormSq j) : ℝ) : ℂ) • needleVector j := by
  cases plus <;> ext p <;>
    simp [routeVector,normalizedRoute,rawRoute,broad,broadVector,needleVector,
      Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,div_eq_mul_inv] <;> ring

theorem broad_from_actual_routes (j : Nat) :
    broadVector j=((Real.sqrt (routeNormSq j)/2 : ℝ) : ℂ) •
      (routeVector j true+routeVector j false) := by
  have hs : (Real.sqrt (routeNormSq j) : ℂ)≠0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (route_norm_sq_pos j))
  ext p
  simp [routeVector,normalizedRoute,rawRoute,broad,broadVector,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
  field_simp
  ring

theorem needle_from_actual_routes (j : Nat) :
    needleVector j=((Real.sqrt (routeNormSq j)/(2*delta j) : ℝ) : ℂ) •
      (routeVector j true-routeVector j false) := by
  have hs : (Real.sqrt (routeNormSq j) : ℂ)≠0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (route_norm_sq_pos j))
  have hd : (delta j : ℂ)≠0 := by exact_mod_cast ne_of_gt (delta_pos j)
  ext p
  simp [routeVector,normalizedRoute,rawRoute,broad,needleVector,Complex.ofReal_div,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
  field_simp
  ring

theorem route_generators_in_union (j : Nat) (plus : Bool) :
    routeVector j plus∈routeUnion j :=
  (le_iSup (routeSpace j) plus) (normalized_route_in_actual_carrier j plus)

theorem broad_in_actual_union (j : Nat) : broadVector j∈routeUnion j := by
  rw [broad_from_actual_routes]
  exact (routeUnion j).smul_mem _ ((routeUnion j).add_mem
    (route_generators_in_union j true) (route_generators_in_union j false))

theorem needle_in_actual_union (j : Nat) : needleVector j∈routeUnion j := by
  rw [needle_from_actual_routes]
  exact (routeUnion j).smul_mem _ ((routeUnion j).sub_mem
    (route_generators_in_union j true) (route_generators_in_union j false))

/-- The equality is earned from the actual normalized routes and δ≠0. -/
theorem actual_coherent_span (j : Nat) : routeUnion j=broadNeedleSpace j := by
  apply le_antisymm
  · apply iSup_le
    intro plus
    apply Submodule.span_le.mpr
    intro v hv
    have he : v=routeVector j plus := by simpa using hv
    subst v
    rw [route_vector_decomposition]
    exact (broadNeedleSpace j).add_mem
      ((broadNeedleSpace j).smul_mem _ (Submodule.subset_span (by simp)))
      ((broadNeedleSpace j).smul_mem _ (Submodule.subset_span (by simp)))
  · apply Submodule.span_le.mpr
    intro v hv
    rcases Set.mem_insert_iff.mp hv with h|h
    · simpa only [h] using broad_in_actual_union j
    · have he : v=needleVector j := by simpa using h
      simpa only [he] using needle_in_actual_union j

theorem needle_vector_energy (j : Nat) : energy (needleVector j)=2 := by
  simpa [energy,needleVector,Complex.normSq_ofReal,pow_two] using needle_sq_sum j

theorem needle_vector_cell_energy (j : Nat) : cellEnergy (routeCell j 0) (needleVector j)=2 := by
  norm_num [cellEnergy,routeCell,needleVector,Complex.normSq_ofReal,needle,
    Finset.sum_product,Fin.sum_univ_succ]

theorem needle_vector_nonzero (j : Nat) : needleVector j≠0 := by
  intro h
  have he := needle_vector_energy j
  rw [h] at he
  simp [energy] at he

/-- Coherent span admits a needle even though each route individually
anti-localizes. The lower bound uses an actual member, not a stipulated η. -/
theorem actual_coherent_localization (j : Nat) :
    localizationIndex (routeUnion j) (routeCell j)=1 := by
  apply le_antisymm
  · exact localization_bound _ _ 1 (by norm_num) (fun _ _ hne _ => cell_ratio_le_one _ hne)
  · have h := ratio_le_localization (routeUnion j) (routeCell j) (needleVector j)
      (needle_in_actual_union j) (needle_vector_nonzero j) 0
    simpa [cellRatio,needle_vector_energy,needle_vector_cell_energy] using h

end SixBirdsBH.Singularity.Localization
