import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max

/-! Actual spherical angular geometry and supertranslation parameters.
The half-turn is the concrete rotation diag(-1,-1,1), not an arbitrary graph
permutation. Physical smooth parameters are retained as a genuine smooth
subgroup, while the uniform approximation theorems use its continuous
completion. Finite sample reconstruction need not itself be smooth. -/
noncomputable section
open Filter Topology Metric
open scoped Manifold

namespace SixBirdsBH.SoftHair.BMS

abbrev Ambient := EuclideanSpace ℝ (Fin 3)
abbrev Sphere := Metric.sphere (0 : Ambient) 1

def ambientHalfTurn (x : Ambient) : Ambient := !₂[-x 0,-x 1,x 2]

theorem ambientHalfTurn_involutive : Function.Involutive ambientHalfTurn := by
  intro x
  ext i
  fin_cases i <;> simp [ambientHalfTurn]

theorem ambientHalfTurn_norm (x : Ambient) : ‖ambientHalfTurn x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq,ambientHalfTurn,Fin.sum_univ_three]

def ambientHalfTurnLI : Ambient ≃ₗᵢ[ℝ] Ambient where
  toFun := ambientHalfTurn
  invFun := ambientHalfTurn
  left_inv := ambientHalfTurn_involutive
  right_inv := ambientHalfTurn_involutive
  map_add' x y := by ext i; fin_cases i <;> simp [ambientHalfTurn, add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp [ambientHalfTurn]
  norm_map' := ambientHalfTurn_norm

def sphereHalfTurn (x : Sphere) : Sphere :=
  ⟨ambientHalfTurn x.val, by
    rw [mem_sphere_zero_iff_norm,ambientHalfTurn_norm]
    exact mem_sphere_zero_iff_norm.mp x.property⟩

theorem sphereHalfTurn_involutive : Function.Involutive sphereHalfTurn := by
  intro x
  apply Subtype.ext
  exact ambientHalfTurn_involutive x.val

theorem sphereHalfTurn_isometry : Isometry sphereHalfTurn := by
  apply Isometry.of_dist_eq
  intro x y
  change dist (ambientHalfTurn x.val) (ambientHalfTurn y.val) = dist x.val y.val
  exact ambientHalfTurnLI.isometry.dist_eq x.val y.val

theorem sphereHalfTurn_smooth : ContMDiff (𝓡 2) (𝓡 2) ⊤ sphereHalfTurn := by
  haveI : Fact (Module.finrank ℝ Ambient = 2+1) := ⟨by simp [Ambient]⟩
  have h : ContMDiff (𝓡 2) 𝓘(ℝ, Ambient) ⊤
      (fun x : Sphere => ambientHalfTurn x.val) :=
    ambientHalfTurnLI.contDiff.contMDiff.comp contMDiff_coe_sphere
  exact h.codRestrict_sphere (fun x => (sphereHalfTurn x).property)

def equatorEast : Sphere :=
  ⟨!₂[1,0,0], by simp [mem_sphere_zero_iff_norm,EuclideanSpace.norm_eq,Fin.sum_univ_three]⟩

def equatorWest : Sphere :=
  ⟨!₂[-1,0,0], by simp [mem_sphere_zero_iff_norm,EuclideanSpace.norm_eq,Fin.sum_univ_three]⟩

instance sphereInhabited : Inhabited Sphere := ⟨equatorEast⟩

theorem sphereHalfTurn_east : sphereHalfTurn equatorEast = equatorWest := by
  apply Subtype.ext
  ext i
  fin_cases i <;> norm_num [sphereHalfTurn,ambientHalfTurn,equatorEast,equatorWest] <;> rfl

theorem sphereHalfTurn_west : sphereHalfTurn equatorWest = equatorEast := by
  rw [← sphereHalfTurn_east,sphereHalfTurn_involutive]

theorem equatorEast_ne_west : equatorEast ≠ equatorWest := by
  intro h
  have he := congrArg (fun x : Sphere => x.val 0) h
  norm_num [equatorEast,equatorWest] at he

def angularMesh (j : ℕ) : ℝ := 1 / ((j : ℝ)+1)

theorem angularMesh_pos (j : ℕ) : 0 < angularMesh j := by
  unfold angularMesh
  positivity

theorem angularMesh_limit : Tendsto angularMesh atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Compactness of the actual sphere supplies an actual finite angular net. -/
theorem sphere_finite_net (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : Finset Sphere, ∀ x : Sphere, ∃ y ∈ s, dist x y < δ := by
  obtain ⟨t,_,ht,hcover⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set Sphere)).finite_cover_balls hδ
  refine ⟨ht.toFinset,?_⟩
  intro x
  have hx := hcover (Set.mem_univ x)
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp hx
  obtain ⟨hyt,hxy⟩ := Set.mem_iUnion.mp hy
  exact ⟨y,by simpa using hyt,hxy⟩

def rawSamples (j : ℕ) : Finset Sphere :=
  Classical.choose (sphere_finite_net (angularMesh j) (angularMesh_pos j))

theorem rawSamples_cover (j : ℕ) (x : Sphere) :
    ∃ y ∈ rawSamples j, dist x y < angularMesh j :=
  Classical.choose_spec (sphere_finite_net (angularMesh j) (angularMesh_pos j)) x

def anchoredSamples (j : ℕ) : Finset Sphere := insert equatorEast (insert equatorWest (rawSamples j))

/-- Orbit closure of the finite net and its two concrete moved anchors. -/
def edgeSamples (j : ℕ) : Finset Sphere :=
  anchoredSamples j ∪ (anchoredSamples j).image sphereHalfTurn

theorem sphereHalfTurn_mem_edgeSamples (j : ℕ) {x : Sphere} (hx : x ∈ edgeSamples j) :
    sphereHalfTurn x ∈ edgeSamples j := by
  rcases Finset.mem_union.mp hx with hx | hx
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_union_left _ (by simpa only [sphereHalfTurn_involutive y] using hy)

theorem edgeSamples_cover (j : ℕ) (x : Sphere) :
    ∃ y ∈ edgeSamples j, dist x y < angularMesh j := by
  obtain ⟨y,hy,hxy⟩ := rawSamples_cover j x
  exact ⟨y,Finset.mem_union_left _ (by simp [anchoredSamples,hy]),hxy⟩

theorem equatorEast_mem_edgeSamples (j : ℕ) : equatorEast ∈ edgeSamples j := by
  simp [edgeSamples,anchoredSamples]

theorem equatorWest_mem_edgeSamples (j : ℕ) : equatorWest ∈ edgeSamples j := by
  simp [edgeSamples,anchoredSamples]

abbrev Edge (j : ℕ) := {x : Sphere // x ∈ edgeSamples j}

def eastEdge (j : ℕ) : Edge j := ⟨equatorEast,equatorEast_mem_edgeSamples j⟩
def westEdge (j : ℕ) : Edge j := ⟨equatorWest,equatorWest_mem_edgeSamples j⟩

instance edgeInhabited (j : ℕ) : Inhabited (Edge j) := ⟨eastEdge j⟩

def sigma (j : ℕ) : Equiv.Perm (Edge j) where
  toFun i := ⟨sphereHalfTurn i.val,sphereHalfTurn_mem_edgeSamples j i.property⟩
  invFun i := ⟨sphereHalfTurn i.val,sphereHalfTurn_mem_edgeSamples j i.property⟩
  left_inv i := Subtype.ext (sphereHalfTurn_involutive i.val)
  right_inv i := Subtype.ext (sphereHalfTurn_involutive i.val)

theorem sigma_apply (j : ℕ) (i : Edge j) : (sigma j i).val = sphereHalfTurn i.val := rfl

theorem sigma_involutive (j : ℕ) : Function.Involutive (sigma j) := by
  intro i
  exact (sigma j).left_inv i

theorem sigma_east (j : ℕ) : sigma j (eastEdge j) = westEdge j :=
  Subtype.ext sphereHalfTurn_east

theorem sigma_west (j : ℕ) : sigma j (westEdge j) = eastEdge j :=
  Subtype.ext sphereHalfTurn_west

theorem sigma_moved (j : ℕ) : ∃ i : Edge j, sigma j i ≠ i := by
  refine ⟨eastEdge j,?_⟩
  intro h
  have hw : equatorWest = equatorEast := congrArg Subtype.val ((sigma_east j).symm.trans h)
  exact equatorEast_ne_west hw.symm

/-- Nearest sample exists in the actual nonempty finite sphere net. -/
theorem nearest_exists (j : ℕ) (x : Sphere) :
    ∃ i : Edge j, ∀ k : Edge j, dist x i.val ≤ dist x k.val := by
  obtain ⟨i,hi,hmin⟩ := (edgeSamples j).exists_min_image (fun y => dist x y)
    ⟨equatorEast,equatorEast_mem_edgeSamples j⟩
  exact ⟨⟨i,hi⟩,fun k => hmin k.val k.property⟩

def nearest (j : ℕ) (x : Sphere) : Edge j := Classical.choose (nearest_exists j x)

theorem nearest_min (j : ℕ) (x : Sphere) (i : Edge j) :
    dist x (nearest j x).val ≤ dist x i.val :=
  Classical.choose_spec (nearest_exists j x) i

theorem nearest_dist_lt (j : ℕ) (x : Sphere) :
    dist x (nearest j x).val < angularMesh j := by
  obtain ⟨y,hy,hxy⟩ := edgeSamples_cover j x
  exact (nearest_min j x ⟨y,hy⟩).trans_lt hxy

theorem reflected_nearest_dist_lt (j : ℕ) (x : Sphere) :
    dist x (sigma j (nearest j (sphereHalfTurn x))).val < angularMesh j := by
  rw [sigma_apply]
  have h := nearest_dist_lt j (sphereHalfTurn x)
  have hd := sphereHalfTurn_isometry.dist_eq (sphereHalfTurn x)
    (nearest j (sphereHalfTurn x)).val
  rw [sphereHalfTurn_involutive] at hd
  rwa [hd]

/-- The continuous completion of physical smooth real supertranslations. -/
abbrev Supertranslation := C(Sphere,ℝ)

/-- The actual smooth physical parameter subgroup on Mathlib's sphere
manifold; smoothness is not silently replaced by continuity. -/
def smoothParameters : AddSubgroup (Sphere → ℝ) where
  carrier := {f | ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ⊤ f}
  zero_mem' := contMDiff_const
  add_mem' := fun hf hg => hf.add hg
  neg_mem' := fun hf => hf.neg

abbrev SmoothSupertranslation := smoothParameters

def smoothToContinuous (f : SmoothSupertranslation) : Supertranslation :=
  ⟨f.val,(show ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ⊤ f.val from f.property).continuous⟩

theorem smoothToContinuous_injective : Function.Injective smoothToContinuous := by
  intro f g h
  apply Subtype.ext
  exact congrArg (fun F : Supertranslation => (F : Sphere → ℝ)) h

def rotateParameter (f : Supertranslation) : Supertranslation :=
  f.comp ⟨sphereHalfTurn,sphereHalfTurn_isometry.continuous⟩

theorem rotateParameter_apply (f : Supertranslation) (x : Sphere) :
    rotateParameter f x = f (sphereHalfTurn x) := rfl

theorem rotateParameter_involutive : Function.Involutive rotateParameter := by
  intro f
  ext x
  exact congrArg f (sphereHalfTurn_involutive x)

theorem rotateParameter_add (f g : Supertranslation) :
    rotateParameter (f+g) = rotateParameter f + rotateParameter g := rfl

theorem rotateParameter_smooth (f : SmoothSupertranslation) :
    ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ⊤ (rotateParameter (smoothToContinuous f)) :=
  f.property.comp sphereHalfTurn_smooth

/-- The physical retarded-time action u↦u+f(omega) on ℝ×S². -/
def nullShift (f : Supertranslation) (x : ℝ × Sphere) : ℝ × Sphere :=
  (x.1+f x.2,x.2)

theorem nullShift_zero (x : ℝ × Sphere) : nullShift 0 x = x := by
  simp [nullShift]

theorem nullShift_add (f g : Supertranslation) (x : ℝ × Sphere) :
    nullShift (f+g) x = nullShift f (nullShift g x) := by
  apply Prod.ext
  · simp [nullShift]
    ring
  · rfl

theorem nullShift_neg (f : Supertranslation) (x : ℝ × Sphere) :
    nullShift (-f) (nullShift f x) = x := by
  simp [nullShift]

theorem nullShift_faithful {f g : Supertranslation} (h : nullShift f = nullShift g) : f=g := by
  ext x
  have he := congrArg (fun A => (A (0,x)).1) h
  simpa [nullShift] using he

def rotateNull (x : ℝ × Sphere) : ℝ × Sphere := (x.1,sphereHalfTurn x.2)

theorem nullShift_rotation (f : Supertranslation) (x : ℝ × Sphere) :
    rotateNull (nullShift (rotateParameter f) x) = nullShift f (rotateNull x) := rfl

/-- The same physical vacuum-field shift C↦C+f, on continuous fields and
therefore on the explicitly retained smooth subgroup. -/
def vacuumShift (f C : Supertranslation) : Supertranslation := C+f

theorem vacuumShift_add (f g C : Supertranslation) :
    vacuumShift (f+g) C = vacuumShift f (vacuumShift g C) := by
  ext x
  simp [vacuumShift]
  ring

#print axioms Ambient
#print axioms Sphere
#print axioms ambientHalfTurn
#print axioms ambientHalfTurn_involutive
#print axioms ambientHalfTurn_norm
#print axioms ambientHalfTurnLI
#print axioms sphereHalfTurn
#print axioms sphereHalfTurn_involutive
#print axioms sphereHalfTurn_isometry
#print axioms sphereHalfTurn_smooth
#print axioms equatorEast
#print axioms equatorWest
#print axioms sphereInhabited
#print axioms sphereHalfTurn_east
#print axioms sphereHalfTurn_west
#print axioms equatorEast_ne_west
#print axioms angularMesh
#print axioms angularMesh_pos
#print axioms angularMesh_limit
#print axioms sphere_finite_net
#print axioms rawSamples
#print axioms rawSamples_cover
#print axioms anchoredSamples
#print axioms edgeSamples
#print axioms sphereHalfTurn_mem_edgeSamples
#print axioms edgeSamples_cover
#print axioms equatorEast_mem_edgeSamples
#print axioms equatorWest_mem_edgeSamples
#print axioms Edge
#print axioms eastEdge
#print axioms westEdge
#print axioms edgeInhabited
#print axioms sigma
#print axioms sigma_apply
#print axioms sigma_involutive
#print axioms sigma_east
#print axioms sigma_west
#print axioms sigma_moved
#print axioms nearest_exists
#print axioms nearest
#print axioms nearest_min
#print axioms nearest_dist_lt
#print axioms reflected_nearest_dist_lt
#print axioms Supertranslation
#print axioms smoothParameters
#print axioms SmoothSupertranslation
#print axioms smoothToContinuous
#print axioms smoothToContinuous_injective
#print axioms rotateParameter
#print axioms rotateParameter_apply
#print axioms rotateParameter_involutive
#print axioms rotateParameter_add
#print axioms rotateParameter_smooth
#print axioms nullShift
#print axioms nullShift_zero
#print axioms nullShift_add
#print axioms nullShift_neg
#print axioms nullShift_faithful
#print axioms rotateNull
#print axioms nullShift_rotation
#print axioms vacuumShift
#print axioms vacuumShift_add

end SixBirdsBH.SoftHair.BMS
