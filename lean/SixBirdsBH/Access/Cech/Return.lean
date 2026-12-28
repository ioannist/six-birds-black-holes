import SixBirdsBH.Access.Cech.Presheaf
import SixBirdsBH.Access.Cech.Numbers

/-! Transport the independently derived physical comparison datum into the
actual stalk Cech complex. All C1 cochains are closed because the literal
triple intersection has zero stalk. No fitted-differential or nonzero-class
recognition premise is supplied. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Access.CechComparisonReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Access.CechLinearGluing SixBirdsBH.Access.CechSupport
open SixBirdsBH.Access.CechPresheaf SixBirdsBH.Access.CechComparison

abbrev C2 := Stalk (A∩B∩R)
def tripleAB : A∩B∩R⊆AB := by rw [actual_triple_empty];exact Finset.empty_subset _
def tripleBR : A∩B∩R⊆BR := by rw [actual_triple_empty];exact Finset.empty_subset _
def tripleAR : A∩B∩R⊆AR := by rw [actual_triple_empty];exact Finset.empty_subset _

theorem triple_stalk_zero (x : C2) : x=0 :=
  Subtype.ext (x.property actual_triple_empty)

def deltaOne : C1 →ₗ[ℚ] C2 where
  toFun c := restrict tripleBR c.2.1-restrict tripleAR c.2.2+restrict tripleAB c.1
  map_add' x y := (triple_stalk_zero _).trans (triple_stalk_zero _).symm
  map_smul' a x := (triple_stalk_zero _).trans (triple_stalk_zero _).symm

theorem actual_C1_all_closed (c : C1) : deltaOne c=0 :=
  Subtype.ext ((deltaOne c).property actual_triple_empty)

theorem actual_complex : deltaOne.comp coboundary=0 := by
  apply LinearMap.ext
  intro x
  exact actual_C1_all_closed (coboundary x)

theorem coordinate_differential (x : C0) :
    C1coordinates (coboundary x)=delta (C0coordinates x) := by
  have h := full_coordinate_differential (C0coordinates x)
  rw [LinearEquiv.symm_apply_apply] at h
  exact h

theorem actual_two_edge_forest (c : C1) :
    (∃ x : C0,(C1coordinates (coboundary x)).2.1=(C1coordinates c).2.1 ∧
      (C1coordinates (coboundary x)).2.2=(C1coordinates c).2.2) ∧
    (∃ x : C0,(C1coordinates (coboundary x)).1=(C1coordinates c).1 ∧
      (C1coordinates (coboundary x)).2.2=(C1coordinates c).2.2) ∧
    (∃ x : C0,(C1coordinates (coboundary x)).1=(C1coordinates c).1 ∧
      (C1coordinates (coboundary x)).2.1=(C1coordinates c).2.1) := by
  obtain ⟨⟨x,hx1,hx2⟩,⟨y,hy1,hy2⟩,⟨z,hz1,hz2⟩⟩ := every_two_edge_forest (C1coordinates c)
  have lift (v : Vertex) : C1coordinates (coboundary (C0coordinates.symm v))=delta v := by
    rw [coordinate_differential,LinearEquiv.apply_symm_apply]
  exact ⟨⟨C0coordinates.symm x,
    (congrArg (fun e : Edge => e.2.1) (lift x)).trans hx1,
    (congrArg (fun e : Edge => e.2.2) (lift x)).trans hx2⟩,
    ⟨C0coordinates.symm y,
    (congrArg (fun e : Edge => e.1) (lift y)).trans hy1,
    (congrArg (fun e : Edge => e.2.2) (lift y)).trans hy2⟩,
    ⟨C0coordinates.symm z,
    (congrArg (fun e : Edge => e.1) (lift z)).trans hz1,
    (congrArg (fun e : Edge => e.2.1) (lift z)).trans hz2⟩⟩

def actualDatum : C1 := C1coordinates.symm physicalDatum

/-- This is the ordinary triple-free H1: every C1 cochain is closed, as
proved above from the actual empty-triple stalk and actual restrictions. -/
abbrev StalkH1 := C1 ⧸LinearMap.range coboundary
def actualClass : StalkH1 := Submodule.Quotient.mk actualDatum

theorem actual_datum_readout : C1coordinates actualDatum=physicalDatum :=
  C1coordinates.apply_symm_apply _

theorem actual_stalk_class_nonzero : actualClass≠0 := by
  intro hz
  obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range coboundary)).mp hz
  have hc : delta (C0coordinates x)=physicalDatum :=
    (coordinate_differential x).symm.trans
      ((congrArg C1coordinates hx).trans actual_datum_readout)
  apply physical_class_nonzero
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range delta)).mpr ⟨C0coordinates x,hc⟩

theorem coordinate_solver_return (x : Vertex) (hx : delta x=physicalDatum) :
    coboundary (C0coordinates.symm x)=actualDatum := by
  apply C1coordinates.injective
  rw [coordinate_differential,LinearEquiv.apply_symm_apply,hx,actual_datum_readout]

/-- Positive real global data return an actual cochain in the constructed
Q-valued access presheaf, before nonzero-class contradiction is used. -/
theorem actual_positive_law_constructs_solver (μ : Bool → Bool → Bool → ℝ)
    (hn : ∀a b r,0≤μ a b r)
    (hAB : ∀a,(∑r,μ a a r)=0) (hBR : ∀b,(∑a,μ a b b)=0)
    (hm : 0<∑b,μ false b true) :
    ∃ x : C0,coboundary x=actualDatum := by
  obtain ⟨v,hv⟩ := positive_law_constructs_solver μ hn hAB hBR hm
  exact ⟨C0coordinates.symm v,coordinate_solver_return v hv⟩

theorem actual_quantum_stalk_class_zero (ρ : Density ThreeQubits)
    (hAB : takeAB ρ.matrix=(bellDensity Qubit).matrix)
    (hBR : takeBR ρ.matrix=(bellDensity Qubit).matrix)
    (hAR : takeAR ρ.matrix=(maximallyMixed (Qubit × Qubit)).matrix) : actualClass=0 := by
  apply (Submodule.Quotient.mk_eq_zero (LinearMap.range coboundary)).mpr
  apply actual_positive_law_constructs_solver (globalYMass ρ) (actual_global_Y_nonnegative ρ)
  · intro a;rw [actual_Y_AB_marginal,hAB,actual_bell_Y_mass];simp
  · intro b;rw [actual_Y_BR_marginal,hBR,actual_bell_Y_mass];simp
  · rw [actual_Y_AR_marginal,hAR,actual_independent_Y_mass];norm_num

theorem actual_quantum_stalk_nongluing (ρ : Density ThreeQubits)
    (hAB : takeAB ρ.matrix=(bellDensity Qubit).matrix)
    (hBR : takeBR ρ.matrix=(bellDensity Qubit).matrix)
    (hAR : takeAR ρ.matrix=(maximallyMixed (Qubit × Qubit)).matrix) : False :=
  actual_stalk_class_nonzero (actual_quantum_stalk_class_zero ρ hAB hBR hAR)

end SixBirdsBH.Access.CechComparisonReturn
