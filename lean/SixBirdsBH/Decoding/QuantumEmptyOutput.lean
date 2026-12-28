import SixBirdsBH.Decoding.QuantumOneSource
import SixBirdsBH.Decoding.QuantumInverse

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
variable {W R : Type*} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]

theorem quantum_empty_reference (ρ : Density (R × Basis W)) :
    ((multiProgram []).forget.withReference R).apply ρ=ρ := by
  change ((multiProgram (gateInstructions [])).forget.withReference R).apply ρ=ρ
  rw [gate_program_reference,isometryFamily_reference]
  simpa only [placedWordMatrix,Matrix.one_kronecker_one] using density_encode_identity ρ _

theorem realized_quantum_empty (a : ℕ) (out : Finset (AncillaWires W a)) (ρ : Density (R × Basis W)) :
    realizedQuantum a [] out ρ=((outputFamily out).withReference R).apply
      (((ancillaPrepare a).withReference R).apply ρ) := by
  rw [realized_quantum_return,quantum_empty_reference]

/-- A fixed output wire chart; both computational bit values keep their names. -/
def singletonWireEquiv (q : W) : Selected ({q} : Finset W) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨q,Finset.mem_singleton_self q⟩
  left_inv p := Subtype.ext (Finset.mem_singleton.mp p.property).symm
  right_inv u := Subsingleton.elim _ _

theorem unit_output_singleton (out : Finset W) (e : Selected out ≃ Unit) : ∃ q : W,out={q} := by
  let q := e.symm ()
  refine ⟨q.val,?_⟩
  ext w
  constructor
  · intro hw
    have he : (⟨w,hw⟩ : Selected out)=q := e.injective (Subsingleton.elim _ _)
    exact Finset.mem_singleton.mpr (congrArg Subtype.val he)
  · intro hw
    rw [Finset.mem_singleton.mp hw]
    exact q.property

theorem singleton_wire_chart_unique (q : W) (e : Selected ({q} : Finset W) ≃ Unit) :
    e=singletonWireEquiv q := Equiv.ext (fun _ => Subsingleton.elim _ _)

def singletonQuantumOutput (a : ℕ) (q : AncillaWires Unit a) (ρ : Density (R × Basis Unit)) :=
  (realizedQuantum a [] {q} ρ).reindex
    (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (singletonWireEquiv q)))

theorem unit_function_eta (a : Basis Unit) : (fun _ : Unit => a ())=a := by
  funext u
  cases u
  rfl

theorem unit_zero_iff (a : Basis Unit) : a=zeroWord Unit ↔ a ()=0 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; funext u; cases u; exact h

theorem singleton_no_ancilla_output (ρ : Density (R × Basis Unit)) : singletonQuantumOutput 0 () ρ=ρ := by
  letI : IsEmpty (Unselected ({()} : Finset Unit)) := ⟨fun p => p.property (by cases p.val; simp)⟩
  rw [singletonQuantumOutput,realized_quantum_empty,zero_ancilla_reference,output_reference]
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  simp [Density.reindex,Density.marginalRight,partialTraceRight,Matrix.submatrix_apply,
    referenceTraceChart,outputChart,singletonWireEquiv,wireBasisEquiv,Fintype.sum_unique]
  calc
    _=∑ _ : Basis (Unselected ({()} : Finset Unit)),ρ.matrix (r,a) (s,b) := by
      apply Finset.sum_congr rfl
      intro x _
      apply congrArg₂ (fun p q => ρ.matrix (r,p) (s,q))
      · funext u; cases u; rfl
      · funext u; cases u; rfl
    _=_ := by simp [Fintype.card_fun]

abbrev TwoUnitWires := Unit ⊕ Fin 1
def unitPhysical : TwoUnitWires := .inl ()
def unitFresh : TwoUnitWires := .inr 0

theorem two_unit_wires_cases (q : TwoUnitWires) : q=unitPhysical ∨ q=unitFresh := by
  rcases q with u | i
  · cases u; exact Or.inl rfl
  · have hi : i=0 := Subsingleton.elim _ _
    subst i; exact Or.inr rfl

def twoComplementEquiv (q other : TwoUnitWires) (hne : other≠q)
    (hc : ∀ w : TwoUnitWires,w=q ∨ w=other) : Basis (Unselected ({q} : Finset TwoUnitWires)) ≃ Qubit where
  toFun f := f ⟨other,by simpa using hne⟩
  invFun b _ := b
  left_inv f := by
    funext w
    have hw : w.val=other := (hc w.val).resolve_left (by simpa using w.property)
    have he : w=⟨other,by simpa using hne⟩ := Subtype.ext hw
    rw [he]
  right_inv _ := rfl

end SixBirdsBH.Decoding
