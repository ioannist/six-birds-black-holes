import SixBirdsBH.Singularity.Localization.Projector

/-! Actual finite projector/subspace/cell instance, parameterized by the
number of cells. Complex coefficient directions are unrestricted. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Singularity.Localization
open SixBirdsQGGR

variable (K : Nat) [NeZero K]
abbrev Grid := Fin K × Fin 2

def gridCell (r : Fin K) : Finset (Grid K) := {r} ×ˢ Finset.univ
theorem grid_cell_card (r : Fin K) : (gridCell K r).card=2 := by simp [gridCell]

def balancedSpace : Submodule ℂ (Grid K → ℂ) where
  carrier := {v | ∀r t s,v (r,s)=v (t,s)}
  zero_mem' := by
    change ∀r t s,(0 : Grid K → ℂ) (r,s)=0
    intro r t s
    rfl
  add_mem' := by intro v w hv hw r t s;change v (r,s)+w (r,s)=v (t,s)+w (t,s);rw [hv r t s,hw r t s]
  smul_mem' := by intro a v hv r t s;change a*v (r,s)=a*v (t,s);rw [hv r t s]

def balancedProjection : CMatrix (Grid K) (Grid K) :=
  fun p q => if p.2=q.2 then (K : ℂ)⁻¹ else 0

theorem balanced_projection_hermitian : (balancedProjection K)ᴴ=balancedProjection K := by
  ext ⟨r,s⟩ ⟨t,u⟩
  by_cases hs : s=u
  · subst u
    simp [balancedProjection,Matrix.conjTranspose_apply]
  · simp [balancedProjection,Matrix.conjTranspose_apply,hs,Ne.symm hs]

theorem balanced_projection_idempotent : balancedProjection K*balancedProjection K=balancedProjection K := by
  have hk : (K : ℂ)≠0 := by exact_mod_cast NeZero.ne K
  ext ⟨r,s⟩ ⟨t,u⟩
  by_cases hs : s=u
  · subst u
    simp [balancedProjection,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite]
    field_simp [hk]
  · simp [balancedProjection,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite,hs,Ne.symm hs]

theorem balanced_projection_fixes (v : Grid K → ℂ) (hv : v∈balancedSpace K) :
    balancedProjection K*ᵥv=v := by
  change ∀r t s,v (r,s)=v (t,s) at hv
  ext ⟨r,s⟩
  have he (t : Fin K) : v (t,s)=v (r,s) := hv t r s
  simp [Matrix.mulVec,dotProduct,balancedProjection,Fintype.sum_prod_type,ite_mul,mul_ite,he]
  have hk : (K : ℂ)≠0 := by exact_mod_cast NeZero.ne K
  field_simp [hk]

theorem balanced_projection_image (v : Grid K → ℂ) :
    balancedProjection K*ᵥv∈balancedSpace K := by
  intro r t s
  rfl

theorem balanced_projection_fixed_iff (v : Grid K → ℂ) :
    balancedProjection K*ᵥv=v ↔ v∈balancedSpace K := by
  constructor
  · intro h
    have hm := balanced_projection_image K v
    rw [h] at hm
    exact hm
  · exact balanced_projection_fixes K v

theorem balanced_projection_trace : Matrix.trace (balancedProjection K)=(2 : ℂ) := by
  have hk : (K : ℂ)≠0 := by exact_mod_cast NeZero.ne K
  simp [balancedProjection,Matrix.trace,Matrix.diag,Fintype.sum_prod_type,Fin.sum_univ_succ]
  field_simp [hk]

def balancedCoeffEquiv : balancedSpace K≃ₗ[ℂ](Fin 2 → ℂ) where
  toFun v := fun s => v.val (0,s)
  invFun a := ⟨fun p => a p.2,by intro r t s;rfl⟩
  left_inv v := by
    apply Subtype.ext
    funext p
    exact v.property 0 p.1 p.2
  right_inv a := rfl
  map_add' a b := rfl
  map_smul' a b := rfl

theorem balanced_dimension : Module.finrank ℂ (balancedSpace K)=2 := by
  rw [(balancedCoeffEquiv K).finrank_eq]
  simp

theorem grid_cell_energy (r : Fin K) (v : Grid K → ℂ) :
    cellEnergy (gridCell K r) v=∑s : Fin 2,Complex.normSq (v (r,s)) := by
  simp [cellEnergy,gridCell,Finset.sum_product]

theorem balanced_energy (v : Grid K → ℂ) (hv : v∈balancedSpace K) (r : Fin K) :
    energy v=(K : ℝ)*cellEnergy (gridCell K r) v := by
  change ∀r t s,v (r,s)=v (t,s) at hv
  have he (t : Fin K) : (∑s : Fin 2,Complex.normSq (v (t,s)))=cellEnergy (gridCell K r) v := by
    rw [grid_cell_energy]
    apply Finset.sum_congr rfl
    intro s _
    rw [hv t r s]
  simp only [energy,Fintype.sum_prod_type]
  simp_rw [he]
  simp

theorem balanced_cell_ratio (v : Grid K → ℂ) (hv : v∈balancedSpace K) (hne : v≠0) (r : Fin K) :
    cellRatio (gridCell K r) v=1/(K : ℝ) := by
  have he := balanced_energy K v hv r
  have hk : (K : ℝ)≠0 := by exact_mod_cast NeZero.ne K
  have hp := ne_of_gt (energy_pos hne)
  unfold cellRatio
  field_simp [hk,hp]
  linarith

theorem balanced_localization_exact :
    localizationIndex (balancedSpace K) (gridCell K)=1/(K : ℝ) := by
  have hk : (0 : ℝ)<K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  apply le_antisymm
  · apply localization_bound _ _ _ (by positivity)
    intro v hv hne r
    exact (balanced_cell_ratio K v hv hne r).le
  · let v : Grid K → ℂ := fun _ => 1
    have hv : v∈balancedSpace K := by
      change ∀r t s,v (r,s)=v (t,s)
      intro r t s
      rfl
    have hn : v≠0 := by
      intro h
      have he := congrFun h (0,0)
      norm_num [v] at he
    have he := ratio_le_localization (balancedSpace K) (gridCell K) v hv hn 0
    rw [balanced_cell_ratio K v hv hn 0] at he
    exact he

theorem balanced_cell_trace (r : Fin K) :
    (∑i∈gridCell K r,(balancedProjection K i i).re)=2/(K : ℝ) := by
  simp [gridCell,Finset.sum_product,balancedProjection,Fin.sum_univ_succ]
  ring

theorem balanced_diagonal_dispersion :
    (∑i : Grid K,((balancedProjection K i i).re-(2 : ℝ)/(K*2))^2)=0 := by
  have hk : (K : ℝ)≠0 := by exact_mod_cast NeZero.ne K
  have he : (2 : ℝ)/(K*2)=(K : ℝ)⁻¹ := by field_simp [hk] <;> ring
  simp [balancedProjection,he]

def balancedCapacity : ℝ := 2/(K : ℝ)+Real.sqrt 2*
  Real.sqrt (∑i : Grid K,((balancedProjection K i i).re-(2 : ℝ)/(K*2))^2)

theorem balanced_capacity_exact : balancedCapacity K=2/(K : ℝ) := by
  rw [balancedCapacity,balanced_diagonal_dispersion]
  simp

theorem balanced_capacity_strict (hK : 2<K) : balancedCapacity K<1 := by
  rw [balanced_capacity_exact]
  have hk : (0 : ℝ)<K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  exact (div_lt_one hk).mpr (by exact_mod_cast hK)

/-- Arbitrary MANY-route family of complex subspaces, with its coherent
span actually proved inside this strict-capacity constructed space. -/
theorem balanced_all_routes {R : Type*} (routes : R → Submodule ℂ (Grid K → ℂ))
    (hr : ∀r,routes r≤balancedSpace K) :
    localizationIndex (⨆r,routes r) (gridCell K)≤1/(K : ℝ) ∧
      ∀r,localizationIndex (routes r) (gridCell K)≤1/(K : ℝ) := by
  have hs : (⨆r,routes r)≤balancedSpace K := iSup_le hr
  have he := localization_monotone _ _ (gridCell K) hs
  rw [balanced_localization_exact] at he
  exact ⟨he,fun r => (route_span_ledger routes (gridCell K) r).trans he⟩

/-- Exact range identification for the actually constructed linear projector. -/
theorem balanced_projection_range :
    (balancedProjection K).mulVecLin.range=balancedSpace K := by
  ext v
  constructor
  · rintro ⟨w,rfl⟩
    exact balanced_projection_image K w
  · intro hv
    exact ⟨v,balanced_projection_fixes K v hv⟩

theorem balanced_projector_rank_two :
    Module.finrank ℂ ((balancedProjection K).mulVecLin.range)=2 := by
  rw [balanced_projection_range,balanced_dimension]

theorem balanced_capacity_strict_iff : balancedCapacity K<1 ↔ 2<K := by
  rw [balanced_capacity_exact]
  have hk : (0 : ℝ)<K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  rw [div_lt_one hk]
  norm_cast

theorem balanced_boundary_capacity_control : balancedCapacity 2=1 ∧
    localizationIndex (balancedSpace 2) (gridCell 2)=1/2 := by
  rw [balanced_capacity_exact,balanced_localization_exact]
  norm_num

theorem balanced_finite_capacity_needle_control : balancedCapacity 1=2 ∧
    localizationIndex (balancedSpace 1) (gridCell 1)=1 := by
  rw [balanced_capacity_exact,balanced_localization_exact]
  norm_num

/-- Explicit nonempty actual route family, independently generated by the two
complex coefficient directions that repeat identically across all cells. -/
def balancedDirection (s : Fin 2) : Grid K → ℂ := fun p => if p.2=s then 1 else 0

def balancedRoute (s : Fin 2) : Submodule ℂ (Grid K → ℂ) :=
  Submodule.span ℂ {balancedDirection K s}

theorem balanced_direction_mem (s : Fin 2) : balancedDirection K s∈balancedSpace K := by
  change ∀r t u,balancedDirection K s (r,u)=balancedDirection K s (t,u)
  intro r t u
  rfl

theorem balanced_direction_nonzero (s : Fin 2) : balancedDirection K s≠0 := by
  intro h
  have he := congrFun h (0,s)
  norm_num [balancedDirection] at he

theorem balanced_routes_within (s : Fin 2) : balancedRoute K s≤balancedSpace K := by
  apply Submodule.span_le.mpr
  rintro v (rfl : v=balancedDirection K s)
  exact balanced_direction_mem K s

theorem balanced_explicit_route_union : (⨆s : Fin 2,balancedRoute K s)=balancedSpace K := by
  apply le_antisymm
  · exact iSup_le (balanced_routes_within K)
  · intro v hv
    change ∀r t s,v (r,s)=v (t,s) at hv
    have h0 : balancedDirection K 0∈⨆s : Fin 2,balancedRoute K s :=
      Submodule.mem_iSup_of_mem 0 (Submodule.subset_span (by simp))
    have h1 : balancedDirection K 1∈⨆s : Fin 2,balancedRoute K s :=
      Submodule.mem_iSup_of_mem 1 (Submodule.subset_span (by simp))
    have he : v=v (0,0) • balancedDirection K 0+v (0,1) • balancedDirection K 1 := by
      funext p
      rcases p with ⟨r,s⟩
      rw [hv r 0 s]
      fin_cases s <;> simp [balancedDirection]
    rw [he]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

theorem balanced_explicit_union_localization :
    localizationIndex (⨆s : Fin 2,balancedRoute K s) (gridCell K)=1/(K : ℝ) := by
  rw [balanced_explicit_route_union,balanced_localization_exact]

end SixBirdsBH.Singularity.Localization
