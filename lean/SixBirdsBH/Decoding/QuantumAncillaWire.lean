import SixBirdsBH.Decoding.QuantumEmptyOutput

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
variable {R : Type*} [Fintype R] [DecidableEq R]

theorem prepared_unit_entry (ρ : Density (R × Basis Unit)) (r s : R) (p q : Basis TwoUnitWires) :
    (((ancillaPrepare (W:=Unit) 1).withReference R).apply ρ).matrix (r,p) (s,q)=
      ρ.matrix (r,fun _ => p unitPhysical) (s,fun _ => q unitPhysical)*
        (if p unitFresh=0 ∧ q unitFresh=0 then 1 else 0) := by
  have h := congrArg (fun τ : Density ((R × Basis Unit) × Basis (Fin 1)) =>
    τ.matrix ((r,fun _ => p unitPhysical),fun i => p (.inr i))
      ((s,fun _ => q unitPhysical),fun i => q (.inr i)))
    (appendBasisFamily_reference (R:=R) (sumBasisEquiv Unit (Fin 1)) (zeroWord (Fin 1)) ρ)
  have hp : Sum.elim (fun _ : Unit => p unitPhysical) (fun i => p (.inr i))=p := by
    funext w; rcases w with u | i; cases u; rfl; rfl
  have hq : Sum.elim (fun _ : Unit => q unitPhysical) (fun i => q (.inr i))=q := by
    funext w; rcases w with u | i; cases u; rfl; rfl
  have hp0 : (fun i : Fin 1 => p (.inr i))=zeroWord (Fin 1) ↔ p unitFresh=0 := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; exact h
  have hq0 : (fun i : Fin 1 => q (.inr i))=zeroWord (Fin 1) ↔ q unitFresh=0 := by
    constructor
    · intro h; exact congrFun h 0
    · intro h; funext i; have hi : i=0 := Subsingleton.elim _ _; subst i; exact h
  change (((ancillaPrepare (W:=Unit) 1).withReference R).apply ρ).matrix
      (r,Sum.elim (fun _ : Unit => p unitPhysical) (fun i => p (.inr i)))
      (s,Sum.elim (fun _ : Unit => q unitPhysical) (fun i => q (.inr i)))=
    ρ.matrix (r,fun _ => p unitPhysical) (s,fun _ => q unitPhysical)*
      (basisState (zeroWord (Fin 1))).matrix (fun i => p (.inr i)) (fun i => q (.inr i)) at h
  rw [hp,hq] at h
  by_cases hpa : p unitFresh=0 <;> by_cases hqa : q unitFresh=0 <;>
    simpa [basisState,Density.pure,Matrix.vecMulVec,hp0,hq0,hpa,hqa] using h

theorem singleton_physical_with_ancilla (ρ : Density (R × Basis Unit)) :
    singletonQuantumOutput 1 unitPhysical ρ=ρ := by
  rw [singletonQuantumOutput,realized_quantum_empty,output_reference]
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  let τ := ((ancillaPrepare (W:=Unit) 1).withReference R).apply ρ
  let e := twoComplementEquiv unitPhysical unitFresh (by simp [unitPhysical,unitFresh]) two_unit_wires_cases
  change (∑ t : Basis (Unselected ({unitPhysical} : Finset TwoUnitWires)),
    τ.matrix (r,(outputChart {unitPhysical}).symm ((fun _ => a ()),t))
      (s,(outputChart {unitPhysical}).symm ((fun _ => b ()),t)))=_
  calc
    _=∑ t : Qubit,τ.matrix
      (r,(outputChart {unitPhysical}).symm ((fun _ => a ()),e.symm t))
      (s,(outputChart {unitPhysical}).symm ((fun _ => b ()),e.symm t)) :=
        (e.symm.sum_comp _).symm
    _=_ := by
      dsimp only [τ]
      simp_rw [prepared_unit_entry]
      norm_num [outputChart,e,twoComplementEquiv,unitPhysical,unitFresh,
        Fin.sum_univ_succ,Qubit,unit_function_eta,Sum.inr_ne_inl,Sum.inl_ne_inr]

theorem sum_unit_basis (f : Basis Unit → ℂ) :
    ∑ a,f a=∑ b : Qubit,f (unitBasisEquiv.symm b) := (unitBasisEquiv.symm.sum_comp f).symm

theorem singleton_fresh_with_ancilla (ρ : Density (R × Basis Unit)) :
    singletonQuantumOutput 1 unitFresh ρ=ρ.marginalRight.tensor (basisState (zeroWord Unit)) := by
  rw [singletonQuantumOutput,realized_quantum_empty,output_reference]
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  let τ := ((ancillaPrepare (W:=Unit) 1).withReference R).apply ρ
  let e := twoComplementEquiv unitFresh unitPhysical (by simp [unitPhysical,unitFresh])
    (fun w => (two_unit_wires_cases w).symm)
  change (∑ t : Basis (Unselected ({unitFresh} : Finset TwoUnitWires)),
    τ.matrix (r,(outputChart {unitFresh}).symm ((fun _ => a ()),t))
      (s,(outputChart {unitFresh}).symm ((fun _ => b ()),t)))=_
  calc
    _=∑ t : Qubit,τ.matrix
      (r,(outputChart {unitFresh}).symm ((fun _ => a ()),e.symm t))
      (s,(outputChart {unitFresh}).symm ((fun _ => b ()),e.symm t)) :=
        (e.symm.sum_comp _).symm
    _=_ := by
      dsimp only [τ]
      simp_rw [prepared_unit_entry]
      simp only [Density.tensor,Matrix.kronecker_apply,Density.marginalRight,partialTraceRight]
      rw [sum_unit_basis]
      by_cases ha : a ()=0 <;> by_cases hb : b ()=0 <;>
        simp [outputChart,e,twoComplementEquiv,unitPhysical,unitFresh,Fin.sum_univ_succ,Qubit,
          unitBasisEquiv,basisState,Density.pure,Matrix.vecMulVec,unit_zero_iff,ha,hb]

end SixBirdsBH.Decoding
