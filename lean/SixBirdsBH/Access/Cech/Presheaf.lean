import Mathlib

/-! A finite signed OUTCOME-VALUE COMPARISON coefficient presheaf. These
restrictions are not quantum partial traces or support marginalization.
All signs are induced by one declared context gauge; identity/composition,
surjectivity and identity-probe access recognition are earned below. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Access.CechPresheaf

abbrev Atom := Fin 3
abbrev Context := Finset Atom
-- Atoms 0,1,2 name the AB,BR,AR comparison interfaces.
def A : Context := {0,2}
def B : Context := {0,1}
def R : Context := {1,2}
def AB : Context := {0}
def BR : Context := {1}
def AR : Context := {2}

theorem actual_cover : A∪B∪R=Finset.univ := by decide
theorem actual_pair_intersections : A∩B=AB ∧ B∩R=BR ∧ A∩R=AR := by decide
theorem actual_triple_empty : A∩B∩R=∅ := by decide
theorem distinct_contexts : A≠B ∧ B≠R ∧ A≠R := by decide

theorem nonempty_contexts : A≠∅ ∧ B≠∅ ∧ R≠∅ ∧ AB≠∅ ∧ BR≠∅ ∧ AR≠∅ := by decide

def coefficientSpace (U : Context) : Submodule ℚ ℚ where
  carrier := {x | U=∅ → x=0}
  zero_mem' := by simp
  add_mem' hx hy := by intro h;rw [hx h,hy h,add_zero]
  smul_mem' a x hx := by intro h;rw [hx h,smul_zero]

abbrev Stalk (U : Context) := coefficientSpace U

def gauge (U : Context) : ℚ := if U=B ∨ U=BR then -1 else 1

theorem gauge_nonzero (U : Context) : gauge U≠0 := by
  unfold gauge
  split_ifs <;> norm_num

theorem gauge_values : gauge A=1 ∧ gauge B= -1 ∧ gauge R=1 ∧
    gauge AB=1 ∧ gauge BR= -1 ∧ gauge AR=1 := by decide

theorem nonempty_of_subset {U V : Context} (h : V⊆U) (hv : V≠∅) : U≠∅ := by
  intro hu
  apply hv
  exact Finset.subset_empty.mp (hu ▸ h)

/-- Literal zero stalk on empty, full Q on each nonempty context. -/
def stalkCoordinates (U : Context) (hu : U≠∅) : Stalk U ≃ₗ[ℚ] ℚ where
  toFun x := x.val
  invFun q := ⟨q,by intro h;exact (hu h).elim⟩
  left_inv x := by apply Subtype.ext;rfl
  right_inv q := rfl
  map_add' x y := rfl
  map_smul' a x := rfl

theorem empty_stalk_zero (x : Stalk ∅) : x=0 := by
  apply Subtype.ext
  exact x.property rfl

theorem stalk_finite_dimensional (U : Context) : FiniteDimensional ℚ (Stalk U) := inferInstance

theorem nonempty_stalk_dimension (U : Context) (hu : U≠∅) : Module.finrank ℚ (Stalk U)=1 := by
  simpa using (stalkCoordinates U hu).finrank_eq

theorem empty_stalk_dimension : Module.finrank ℚ (Stalk ∅)=0 := by
  have he : coefficientSpace ∅=⊥ := by ext q;simp [coefficientSpace]
  change Module.finrank ℚ (coefficientSpace ∅)=0
  rw [he]
  simp

/-- Restriction signs are context-gauge ratios. Empty targets retain zero. -/
def restrict {U V : Context} (_h : V⊆U) : Stalk U →ₗ[ℚ] Stalk V where
  toFun x := ⟨if V=∅ then 0 else (gauge V/gauge U)*x.val,by intro hv;rw [if_pos hv]⟩
  map_add' x y := by
    apply Subtype.ext
    dsimp
    split_ifs <;> simp [mul_add]
  map_smul' a x := by
    apply Subtype.ext
    dsimp
    split_ifs <;> ring

theorem restriction_identity (U : Context) : restrict (Finset.Subset.refl U)=LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  by_cases hu : U=∅
  · have hx : x.val=0 := x.property hu
    simp [restrict,hu,hx]
  · simp [restrict,hu,div_self (gauge_nonzero U)]

theorem restriction_composition {U V W : Context} (hVU : V⊆U) (hWV : W⊆V) :
    (restrict hWV).comp (restrict hVU)=restrict (hWV.trans hVU) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  by_cases hw : W=∅
  · simp [restrict,hw]
  · have hv := nonempty_of_subset hWV hw
    simp only [LinearMap.comp_apply,restrict,LinearMap.coe_mk,AddHom.coe_mk,if_neg hw,if_neg hv]
    field_simp [gauge_nonzero] <;> ring

/-- Every restriction is onto its ACTUAL target stalk, including empty. -/
theorem restriction_surjective {U V : Context} (h : V⊆U) : Function.Surjective (restrict h) := by
  intro y
  by_cases hv : V=∅
  · refine ⟨0,?_⟩
    apply Subtype.ext
    have hy : y.val=0 := y.property hv
    simp [restrict,hv,hy]
  · have hu := nonempty_of_subset h hv
    refine ⟨⟨(gauge U/gauge V)*y.val,by intro he;exact (hu he).elim⟩,?_⟩
    apply Subtype.ext
    simp only [restrict,LinearMap.coe_mk,AddHom.coe_mk,if_neg hv]
    field_simp [gauge_nonzero] <;> ring

def probe (U : Context) : Stalk U →ₗ[ℚ] Stalk U := LinearMap.id

theorem probe_kernel_zero (U : Context) : LinearMap.ker (probe U)=⊥ := LinearMap.ker_id

theorem probe_compatibility {U V : Context} (h : V⊆U) :
    LinearMap.ker (probe U)≤LinearMap.ker ((probe V).comp (restrict h)) := by
  intro x hx
  have he : x=0 := hx
  rw [he]
  exact (LinearMap.ker _).zero_mem

abbrev AccessQuotient (U : Context) := Stalk U ⧸LinearMap.ker (probe U)
def accessRecognition (U : Context) : AccessQuotient U ≃ₗ[ℚ] Stalk U :=
  (probe U).quotKerEquivOfSurjective (fun y => ⟨y,rfl⟩)

theorem access_recognition_return (U : Context) (x : Stalk U) :
    accessRecognition U (Submodule.Quotient.mk x)=x := by
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ x

/-- A literal finite probe family in the primary source's V* sense. Its
single probe reads the rational coefficient; in nonempty coordinates it is
identity. The earlier endomorphism probe is its state-space recognition. -/
def scalarReadout (U : Context) : Stalk U →ₗ[ℚ] (Unit → ℚ) where
  toFun x := fun _ => x.val
  map_add' x y := rfl
  map_smul' a x := rfl

theorem scalar_readout_kernel_zero (U : Context) : LinearMap.ker (scalarReadout U)=⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  intro x y he
  apply Subtype.ext
  exact congrFun he ()

theorem scalar_readout_identity_coordinates (U : Context) (hu : U≠∅) (q : ℚ) :
    scalarReadout U ((stalkCoordinates U hu).symm q) ()=q := rfl

theorem scalar_readout_compatibility {U V : Context} (h : V⊆U) :
    LinearMap.ker (scalarReadout U)≤LinearMap.ker ((scalarReadout V).comp (restrict h)) := by
  rw [scalar_readout_kernel_zero]
  exact bot_le

abbrev PresentedAccess (U : Context) := Stalk U ⧸LinearMap.ker (scalarReadout U)
def presentedAccessRecognition (U : Context) : PresentedAccess U ≃ₗ[ℚ] Stalk U :=
  (LinearMap.ker (scalarReadout U)).quotEquivOfEqBot (scalar_readout_kernel_zero U)

theorem presented_access_return (U : Context) (x : Stalk U) :
    presentedAccessRecognition U (Submodule.Quotient.mk x)=x := by
  exact Submodule.quotEquivOfEqBot_apply_mk _ _ _

-- Actual six endpoint inclusions of the triple-free cover.
def AB_A : AB⊆A := by decide
def AB_B : AB⊆B := by decide
def BR_B : BR⊆B := by decide
def BR_R : BR⊆R := by decide
def AR_A : AR⊆A := by decide
def AR_R : AR⊆R := by decide

theorem actual_endpoint_signs (a : Stalk A) (b : Stalk B) (r : Stalk R) :
    (restrict AB_A a).val=a.val ∧ (restrict AB_B b).val= -b.val ∧
    (restrict BR_B b).val=b.val ∧ (restrict BR_R r).val= -r.val ∧
    (restrict AR_A a).val=a.val ∧ (restrict AR_R r).val=r.val := by
  rcases gauge_values with ⟨ha,hb,hr,hab,hbr,har⟩
  rcases nonempty_contexts with ⟨_,_,_,hnab,hnbr,hnar⟩
  simp [restrict,hnab,hnbr,hnar,ha,hb,hr,hab,hbr,har]

theorem actual_six_restrictions_surjective :
    Function.Surjective (restrict AB_A) ∧ Function.Surjective (restrict AB_B) ∧
    Function.Surjective (restrict BR_B) ∧ Function.Surjective (restrict BR_R) ∧
    Function.Surjective (restrict AR_A) ∧ Function.Surjective (restrict AR_R) :=
  ⟨restriction_surjective _,restriction_surjective _,restriction_surjective _,
    restriction_surjective _,restriction_surjective _,restriction_surjective _⟩

abbrev C0 := Stalk A × (Stalk B × Stalk R)
abbrev C1 := Stalk AB × (Stalk BR × Stalk AR)

def coboundary : C0 →ₗ[ℚ] C1 where
  toFun x := (restrict AB_A x.1-restrict AB_B x.2.1,
    (restrict BR_B x.2.1-restrict BR_R x.2.2,restrict AR_A x.1-restrict AR_R x.2.2))
  map_add' x y := by ext <;> simp [map_add] <;> ring
  map_smul' a x := by ext <;> simp [map_smul,smul_sub]

theorem actual_coboundary_coordinates (x : C0) :
    ((coboundary x).1.val,(coboundary x).2.1.val,(coboundary x).2.2.val)=
      (x.1.val+x.2.1.val,x.2.1.val+x.2.2.val,x.1.val-x.2.2.val) := by
  rcases actual_endpoint_signs x.1 x.2.1 x.2.2 with ⟨ha,hb,hc,hd,he,hf⟩
  change ((restrict AB_A x.1).val-(restrict AB_B x.2.1).val,
    (restrict BR_B x.2.1).val-(restrict BR_R x.2.2).val,
    (restrict AR_A x.1).val-(restrict AR_R x.2.2).val)=_
  rw [ha,hb,hc,hd,he,hf]
  simp

def C0coordinates : C0 ≃ₗ[ℚ] (ℚ × ℚ × ℚ) :=
  (stalkCoordinates A nonempty_contexts.1).prodCongr
    ((stalkCoordinates B nonempty_contexts.2.1).prodCongr
      (stalkCoordinates R nonempty_contexts.2.2.1))

def C1coordinates : C1 ≃ₗ[ℚ] (ℚ × ℚ × ℚ) :=
  (stalkCoordinates AB nonempty_contexts.2.2.2.1).prodCongr
    ((stalkCoordinates BR nonempty_contexts.2.2.2.2.1).prodCongr
      (stalkCoordinates AR nonempty_contexts.2.2.2.2.2))

/-- The actual stalk cochain differential becomes precisely the signed
rational comparison equation under the EARNED coordinate isomorphisms. -/
theorem full_coordinate_differential (x : ℚ × ℚ × ℚ) :
    C1coordinates (coboundary (C0coordinates.symm x))=
      (x.1+x.2.1,x.2.1+x.2.2,x.1-x.2.2) := by
  exact actual_coboundary_coordinates (C0coordinates.symm x)

/-- The declared coefficient state presheaf is an honest access presheaf
with identity readouts: no hidden kernel or additional recognition premise. -/
theorem honest_access_presheaf :
    (∀U,restrict (Finset.Subset.refl U)=LinearMap.id) ∧
    (∀U V W,(h : V⊆U) → (k : W⊆V) → (restrict k).comp (restrict h)=restrict (k.trans h)) ∧
    (∀U,LinearMap.ker (probe U)=⊥) ∧
    (∀U V,(h : V⊆U) → LinearMap.ker (probe U)≤LinearMap.ker ((probe V).comp (restrict h))) ∧
    (∀U V,(h : V⊆U) → Function.Surjective (restrict h)) :=
  ⟨restriction_identity,fun _ _ _ h k => restriction_composition h k,probe_kernel_zero,
    fun _ _ h => probe_compatibility h,fun _ _ h => restriction_surjective h⟩

end SixBirdsBH.Access.CechPresheaf
