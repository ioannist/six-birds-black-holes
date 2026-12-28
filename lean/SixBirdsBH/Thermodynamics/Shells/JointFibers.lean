import SixBirdsBH.Thermodynamics.Shells.Geometry

/-! Fidelity of the physical (M,Q) shell labels. Under the explicit outer
radius bound and an injective charge labeling (or a single charge slot),
the actual fixed-exterior joint fiber is exactly the interior shell.
Neutral duplicate slots remain legal FINER shells, but their individual
counts must not be called the whole joint-(M,Q) degeneracy.
Source construction only; root owns compiler checks and routine repairs. -/
noncomputable section
open scoped BigOperators Matrix Kronecker
open SixBirdsQGGR

namespace SixBirdsBH.Thermodynamics.Shells
attribute [local instance] Classical.propDecidable

variable {K C : ℕ}

def jointReadout (a chargeStep : ℝ) (s : Sector K C) : ℝ × ℝ :=
  (mass a chargeStep s,charge chargeStep s)

/-- Physical joint labels separate sectors only after both the outer-root
applicability and the absence of duplicate charge slots are earned.
The disjunction includes the neutral family with C=0. -/
theorem sector_joint_injective (a chargeStep : ℝ) (ha : 0<a)
    (hslots : chargeStep≠0 ∨ C=0)
    (hbound : |chargeStep| * (C : ℝ) < Real.sqrt (a/(4*Real.pi))) :
    Function.Injective (jointReadout (K:=K) (C:=C) a chargeStep) := by
  intro s t hst
  have hM : mass a chargeStep s=mass a chargeStep t := congrArg Prod.fst hst
  have hQ : charge chargeStep s=charge chargeStep t := congrArg Prod.snd hst
  have hs := rn_outer_radius_formula (radius a s) (charge chargeStep s)
    (radius_pos a ha s) (catalog_strict_outer a chargeStep ha hbound s).le
  have ht := rn_outer_radius_formula (radius a t) (charge chargeStep t)
    (radius_pos a ha t) (catalog_strict_outer a chargeStep ha hbound t).le
  change mass a chargeStep s+Real.sqrt ((mass a chargeStep s)^2-
    (charge chargeStep s)^2)=radius a s at hs
  change mass a chargeStep t+Real.sqrt ((mass a chargeStep t)^2-
    (charge chargeStep t)^2)=radius a t at ht
  have hr : radius a s=radius a t := by rw [←hs,←ht,hM,hQ]
  have hA : area a s=area a t := by
    rw [sphere_area_return a ha s,sphere_area_return a ha t,hr]
  have hnR : (quanta s : ℝ)=(quanta t : ℝ) := by
    apply mul_left_cancel₀ (ne_of_gt ha)
    exact hA
  have hn : quanta s=quanta t := by exact_mod_cast hnR
  change s.1.val+1=t.1.val+1 at hn
  have hnFin : s.1=t.1 := Fin.ext (Nat.add_right_cancel hn)
  have hqFin : s.2=t.2 := by
    apply Fin.ext
    rcases hslots with hh | hC
    · have hqR : (s.2.val : ℝ)=(t.2.val : ℝ) := by
        apply mul_left_cancel₀ hh
        exact hQ
      exact_mod_cast hqR
    · have hslt := s.2.isLt
      have htlt := t.2.isLt
      omega
  exact Prod.ext hnFin hqFin

/-- ACTUAL fixed-exterior catalog fiber: every PhysicalInterior basis
label with the same consumed (M,Q), not a predicate fixing sector first. -/
abbrev JointFiber (a chargeStep : ℝ) (s : Sector K C) :=
  {x : PhysicalInterior K C // jointReadout a chargeStep x.1=jointReadout a chargeStep s}

def jointFiberEquiv (a chargeStep : ℝ) (ha : 0<a)
    (hslots : chargeStep≠0 ∨ C=0)
    (hbound : |chargeStep| * (C : ℝ) < Real.sqrt (a/(4*Real.pi))) (s : Sector K C) :
    JointFiber a chargeStep s ≃ Interior s where
  toFun x := by
    rcases x with ⟨⟨t,i⟩,he⟩
    have ht : t=s := sector_joint_injective a chargeStep ha hslots hbound he
    subst t
    exact i
  invFun i := ⟨⟨s,i⟩,rfl⟩
  left_inv x := by
    rcases x with ⟨⟨t,i⟩,he⟩
    have ht : t=s := sector_joint_injective a chargeStep ha hslots hbound he
    subst t
    rfl
  right_inv _ := rfl

theorem joint_fiber_card (a chargeStep : ℝ) (ha : 0<a)
    (hslots : chargeStep≠0 ∨ C=0)
    (hbound : |chargeStep| * (C : ℝ) < Real.sqrt (a/(4*Real.pi))) (s : Sector K C) :
    Fintype.card (JointFiber a chargeStep s)=2^quanta s :=
  (Fintype.card_congr (jointFiberEquiv a chargeStep ha hslots hbound s)).trans
    (interior_card s)

/-- The consumed density is the normalized uniform FULL physical joint
fiber at fixed exterior preparation. No extra sector conditioning remains. -/
theorem microcanonical_is_uniform_joint_fiber (a chargeStep : ℝ) (ha : 0<a)
    (hslots : chargeStep≠0 ∨ C=0)
    (hbound : |chargeStep| * (C : ℝ) < Real.sqrt (a/(4*Real.pi))) (s : Sector K C) :
    (microcanonicalCatalog s).matrix =
      (Fintype.card (JointFiber a chargeStep s) : ℝ)⁻¹ •
        ∑ x : JointFiber a chargeStep s,
          (catalog (⟨x.val.1,(x.val.2,0)⟩ : Logical K C)).matrix := by
  let e := jointFiberEquiv a chargeStep ha hslots hbound s
  have hsum :
      (∑ x : JointFiber a chargeStep s,
        (catalog (⟨x.val.1,(x.val.2,0)⟩ : Logical K C)).matrix) =
      ∑ i : Interior s,(catalog (⟨s,(i,0)⟩ : Logical K C)).matrix := by
    symm
    simpa only [e,jointFiberEquiv] using
      e.symm.sum_comp (fun x : JointFiber a chargeStep s =>
        (catalog (⟨x.val.1,(x.val.2,0)⟩ : Logical K C)).matrix)
  rw [hsum,joint_fiber_card a chargeStep ha hslots hbound s]
  simpa only [interior_card] using microcanonical_catalog_matrix s

/-- A scoped collision control, not a prohibition on declaring finer
neutral shells. With C>0 the charge slots 0 and 1 are distinct, but the
actual geometric (M,Q) readouts coincide at chargeStep=0. -/
theorem neutral_duplicate_slots (a : ℝ) (hC : 0<C) (r : Fin (K+1)) :
    ∃ s t : Sector K C,s≠t ∧ jointReadout a 0 s=jointReadout a 0 t := by
  let q0 : Fin (C+1) := 0
  let q1 : Fin (C+1) := ⟨1,by omega⟩
  refine ⟨(r,q0),(r,q1),?_,?_⟩
  · intro he
    have hv := congrArg (fun s : Sector K C => s.2.val) he
    dsimp [q0,q1] at hv
    omega
  · simp [jointReadout,mass_neutral,radius,area,quanta,charge]

#print axioms jointReadout
#print axioms sector_joint_injective
#print axioms JointFiber
#print axioms jointFiberEquiv
#print axioms joint_fiber_card
#print axioms microcanonical_is_uniform_joint_fiber
#print axioms neutral_duplicate_slots

end SixBirdsBH.Thermodynamics.Shells
