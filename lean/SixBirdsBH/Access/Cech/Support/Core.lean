import Mathlib

/-! Literal support-relative rational Cech cochains for contexts AB,BR,AR.
Bell-Y sections are indexed by their first bit (b,!b); AR has all four.
F(empty)=Q and restriction to empty is augmentation, so the relative B-edge
is the augmentation KERNEL (dimension one), not Q^2. No positivity or quantum
Born-law bridge is supplied as a field of this linear construction. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Access.CechSupport

abbrev BitCoeffs := Bool → ℚ
abbrev PairCoeffs := Bool × Bool → ℚ
abbrev Vertices := BitCoeffs × (BitCoeffs × PairCoeffs)
abbrev Edges := BitCoeffs × (BitCoeffs × BitCoeffs)
abbrev AnchorEdges := ℚ × (BitCoeffs × BitCoeffs)

def antiSection (b : Bool) : Bool × Bool := (b,!b)
def flip (x : BitCoeffs) : BitCoeffs := fun b => x (!b)
def arA (z : PairCoeffs) : BitCoeffs := fun a => ∑r,z (a,r)
def arR (z : PairCoeffs) : BitCoeffs := fun r => ∑a,z (a,r)
def augmentation (x : BitCoeffs) : ℚ := ∑b,x b

/-- This is the actual free-vector pushforward of the anti-section support. -/
theorem anti_second_is_marginal (x : BitCoeffs) (b : Bool) :
    flip x b=∑a,if (antiSection a).2=b then x a else 0 := by
  cases b <;> simp [flip,antiSection,Fintype.sum_bool]

def deltaF : Vertices →ₗ[ℚ] Edges where
  toFun v := (flip v.1-v.2.1,(v.1-arA v.2.2,flip v.2.1-arR v.2.2))
  map_add' v w := by ext b <;> simp [flip,arA,arR,Finset.sum_add_distrib] <;> ring
  map_smul' a v := by ext b <;> simp [flip,arA,arR,Finset.mul_sum] <;> ring

/-- Restrict each vertex to its intersection with the retained AR context. -/
def retain0 : Vertices →ₗ[ℚ] Vertices where
  toFun v := (v.1,(flip v.2.1,v.2.2))
  map_add' v w := by ext b <;> simp [flip]
  map_smul' a v := by ext b <;> simp [flip]

/-- B meets AR in EMPTY: literal marginalization is augmentation. -/
def retain1 : Edges →ₗ[ℚ] AnchorEdges where
  toFun e := (augmentation e.1,(e.2.1,e.2.2))
  map_add' v w := by ext b <;> simp [augmentation,Finset.sum_add_distrib]
  map_smul' a v := by ext b <;> simp [augmentation,Finset.mul_sum] <;> ring

def deltaAnchor : Vertices →ₗ[ℚ] AnchorEdges where
  toFun q := (augmentation q.1-augmentation q.2.1,(q.1-arA q.2.2,q.2.1-arR q.2.2))
  map_add' v w := by ext b <;> simp [augmentation,arA,arR,Finset.sum_add_distrib] <;> ring
  map_smul' a v := by ext b <;> simp [augmentation,arA,arR,Finset.mul_sum] <;> ring

/-- Naturality earns the derived kernel cochain complex. -/
theorem anchor_naturality (v : Vertices) : retain1 (deltaF v)=deltaAnchor (retain0 v) := by
  apply Prod.ext
  · simp [retain1,deltaF,deltaAnchor,retain0,augmentation,flip,Fintype.sum_bool]
    ring
  · apply Prod.ext <;> rfl

def G0 : Submodule ℚ Vertices := LinearMap.ker retain0
def G1 : Submodule ℚ Edges := LinearMap.ker retain1

theorem retain0_involution (v : Vertices) : retain0 (retain0 v)=v := by
  ext b <;> simp [retain0,flip]
theorem relative_vertices_zero : G0=⊥ := by
  apply LinearMap.ker_eq_bot.mpr
  intro v w he
  have hh := congrArg retain0 he
  simpa only [retain0_involution] using hh

def deltaG : G0 →ₗ[ℚ] G1 where
  toFun v := ⟨deltaF v,by
    change retain1 (deltaF v)=0
    rw [anchor_naturality]
    have hv : retain0 v=0 := v.property
    rw [hv,map_zero]⟩
  map_add' v w := by apply Subtype.ext;exact deltaF.map_add _ _
  map_smul' a v := by apply Subtype.ext;exact deltaF.map_smul _ _

theorem relative_differential_zero : deltaG=0 := by
  apply LinearMap.ext
  intro v
  have hv : (v : Vertices)=0 := by
    apply (LinearMap.ker_eq_bot.mp relative_vertices_zero)
    simpa only [map_zero] using v.property
  apply Subtype.ext
  change deltaF (v : Vertices)=0
  rw [hv,map_zero]

def point (b : Bool) : BitCoeffs := fun c => if c=b then 1 else 0
def pairPoint (a r : Bool) : PairCoeffs := fun p => if p=(a,r) then 1 else 0

def anchorLift : Vertices := (point false,(point false,pairPoint false true))
def anchorReading : Vertices := (point false,(point true,pairPoint false true))
def actualDatum : Edges := (point true-point false,(0,0))

theorem actual_anchor_lift : retain0 anchorLift=anchorReading := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · ext b;cases b <;> norm_num [retain0,anchorLift,anchorReading,flip,point]
    · rfl

theorem anchor_reading_closed : deltaAnchor anchorReading=0 := by
  apply Prod.ext
  · norm_num [deltaAnchor,anchorReading,augmentation,point,Fintype.sum_bool]
  · apply Prod.ext <;> ext b <;> cases b <;>
      norm_num [deltaAnchor,anchorReading,arA,arR,point,pairPoint,Fintype.sum_bool]

theorem actual_lift_differential : deltaF anchorLift=actualDatum := by
  apply Prod.ext
  · ext b;cases b <;> norm_num [deltaF,anchorLift,actualDatum,flip,point]
  · apply Prod.ext <;> ext b <;> cases b <;>
      norm_num [deltaF,anchorLift,actualDatum,flip,arA,arR,point,pairPoint,Fintype.sum_bool]

theorem datum_in_derived_kernel : actualDatum∈G1 := by
  change retain1 actualDatum=0
  rw [←actual_lift_differential,anchor_naturality,actual_anchor_lift,anchor_reading_closed]

def actualCocycle : G1 := ⟨actualDatum,datum_in_derived_kernel⟩
abbrev H1 := G1 ⧸LinearMap.range deltaG
def actualClass : H1 := Submodule.Quotient.mk actualCocycle

theorem actual_cocycle_nonzero : actualCocycle≠0 := by
  intro he
  have hh := congrArg (fun x : G1 => (x : Edges).1 false) he
  norm_num [actualCocycle,actualDatum,point] at hh

/-- Ordinary H1 of the DERIVED kernel complex is nonzero. The displayed
cocycle is deltaF(anchorLift), but anchorLift is outside G0. -/
theorem actual_relative_class_nonzero : actualClass≠0 := by
  intro he
  have hm : actualCocycle∈LinearMap.range deltaG := (Submodule.Quotient.mk_eq_zero (LinearMap.range deltaG)).mp he
  obtain ⟨v,hv⟩ := hm
  rw [relative_differential_zero] at hv
  exact actual_cocycle_nonzero hv.symm

theorem actual_absolute_datum_exact : actualDatum∈LinearMap.range deltaF :=
  ⟨anchorLift,actual_lift_differential⟩

/-- Compatible local free-vector lifts with the anchored reading would make
the derived relative cocycle a boundary. Their absence is proved, not assumed. -/
theorem no_compatible_anchor_lift :
    ¬∃v : Vertices,retain0 v=anchorReading ∧ deltaF v=0 := by
  rintro ⟨v,hret,hclosed⟩
  have he : v=anchorLift := by
    apply (LinearMap.ker_eq_bot.mp relative_vertices_zero)
    rw [hret,actual_anchor_lift]
  rw [he,actual_lift_differential] at hclosed
  have hh := congrArg (fun e : Edges => e.1 false) hclosed
  norm_num [actualDatum,point] at hh

/-- Same-presheaf B-edge forest restrictions are NOT surjective. This
hypothesis failure is retained rather than hidden by the split-B control. -/
theorem relative_B_restriction_not_surjective :
    ¬Function.Surjective (fun v : G0 => ((deltaG v : G1) : Edges).1) := by
  intro hs
  obtain ⟨v,hv⟩ := hs (point true-point false)
  rw [relative_differential_zero] at hv
  have hh := congrFun hv false
  norm_num [point] at hh

end SixBirdsBH.Access.CechSupport
