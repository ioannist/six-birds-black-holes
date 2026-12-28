import SixBirdsBH.Access.Cech.Support.Quantum

/-! A rational signed local system on the original triple-free triangle.
Its restriction maps are isomorphisms. Inhomogeneous edge data are derived
from actual Bell Y-support equations and the fixed positive AR01 event.
No relative-kernel surjectivity or char-2 substitution is used. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Access.CechComparison
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Access.CechLinearGluing
open SixBirdsBH.Access.CechSupport

abbrev Vertex := ℚ × ℚ × ℚ
abbrev Edge := ℚ × ℚ × ℚ

/-- Readout signs fixed by the actual anti-support equations: a+b=1,
b+r=1, and the anchored difference a-r=-1. -/
def delta : Vertex →ₗ[ℚ] Edge where
  toFun x := (x.1+x.2.1,x.2.1+x.2.2,x.1-x.2.2)
  map_add' x y := by
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.snd_add];ring
    · apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring
  map_smul' a x := by apply Prod.ext; simp [mul_add]; apply Prod.ext <;> simp [mul_add,mul_sub]

def cycle : Edge →ₗ[ℚ] ℚ where
  toFun c := c.1-c.2.1-c.2.2
  map_add' x y := by simp;ring
  map_smul' a x := by simp [mul_sub]

theorem cycle_delta_zero (x : Vertex) : cycle (delta x)=0 := by
  change (x.1+x.2.1)-(x.2.1+x.2.2)-(x.1-x.2.2)=0
  ring

def physicalDatum : Edge := (1,1,-1)
abbrev H1 := Edge ⧸ LinearMap.range delta
def physicalClass : H1 := Submodule.Quotient.mk physicalDatum

theorem physical_cycle_nonzero : cycle physicalDatum=1 := by norm_num [cycle,physicalDatum]

theorem physical_class_nonzero : physicalClass≠0 := by
  intro hz
  obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range delta)).mp hz
  have hh := congrArg cycle hx
  rw [cycle_delta_zero,physical_cycle_nonzero] at hh
  norm_num at hh

/-- All six actual endpoint restrictions are identity or negation, not the
zero-to-augmentation-kernel maps of the earlier relative construction. -/
def endpoint (negative : Bool) : ℚ →ₗ[ℚ] ℚ :=
  if negative then -LinearMap.id else LinearMap.id

theorem endpoint_surjective (negative : Bool) : Function.Surjective (endpoint negative) := by
  intro q
  cases negative
  · exact ⟨q,rfl⟩
  · exact ⟨-q,by simp [endpoint]⟩

theorem actual_restrictions (x : Vertex) :
    delta x=(endpoint false x.1-endpoint true x.2.1,
      endpoint false x.2.1-endpoint true x.2.2,
      endpoint false x.1-endpoint false x.2.2) := by
  simp [delta,endpoint]

/-- Every proper two-edge forest solves every rational datum with the SAME
restriction maps, as required by original integrated H5. -/
theorem every_two_edge_forest (c : Edge) :
    (∃ x : Vertex,(delta x).2.1=c.2.1 ∧ (delta x).2.2=c.2.2) ∧
    (∃ x : Vertex,(delta x).1=c.1 ∧ (delta x).2.2=c.2.2) ∧
    (∃ x : Vertex,(delta x).1=c.1 ∧ (delta x).2.1=c.2.1) := by
  refine ⟨⟨(c.2.2,c.2.1,0),?_,?_⟩,⟨(0,c.1,-c.2.2),?_,?_⟩,
    ⟨(0,c.1,c.2.1-c.1),?_,?_⟩⟩ <;> simp [delta]

theorem exact_datum_iff_cycle_zero (c : Edge) : c∈LinearMap.range delta ↔ cycle c=0 := by
  constructor
  · rintro ⟨x,rfl⟩;exact cycle_delta_zero x
  · intro h
    refine ⟨(0,c.1,c.2.1-c.1),?_⟩
    apply Prod.ext
    · simp [delta]
    · apply Prod.ext
      · simp [delta]
      · change 0-(c.2.1-c.1)=c.2.2
        change c.1-c.2.1-c.2.2=0 at h
        linarith

def bit (b : Bool) : ℚ := if b then 1 else 0

theorem bit_anti_sum (a b : Bool) (h : a≠b) : bit a+bit b=1 := by
  cases a <;> cases b <;> norm_num [bit] at *

/-- Construct a solving cochain from an actual positive global outcome.
The constants come from physical support and the declared AR01 event. -/
theorem positive_law_constructs_solver (μ : Bool → Bool → Bool → ℝ)
    (hn : ∀a b r,0≤μ a b r)
    (hAB : ∀a,(∑r,μ a a r)=0) (hBR : ∀b,(∑a,μ a b b)=0)
    (hm : 0<∑b,μ false b true) :
    ∃ x : Vertex,delta x=physicalDatum := by
  obtain ⟨b,hb,hab,hbr⟩ := positive_global_outcome μ hn hAB hBR false true hm
  refine ⟨(bit false,bit b,bit true),?_⟩
  apply Prod.ext
  · exact bit_anti_sum false b hab
  · apply Prod.ext
    · exact bit_anti_sum b true hbr
    · norm_num [delta,physicalDatum,bit]

theorem positive_law_forces_class_zero (μ : Bool → Bool → Bool → ℝ)
    (hn : ∀a b r,0≤μ a b r)
    (hAB : ∀a,(∑r,μ a a r)=0) (hBR : ∀b,(∑a,μ a b b)=0)
    (hm : 0<∑b,μ false b true) : physicalClass=0 := by
  obtain ⟨x,hx⟩ := positive_law_constructs_solver μ hn hAB hBR hm
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.range delta)).mpr ⟨x,hx⟩

theorem actual_quantum_forces_class_zero (ρ : Density ThreeQubits)
    (hAB : takeAB ρ.matrix=(bellDensity Qubit).matrix)
    (hBR : takeBR ρ.matrix=(bellDensity Qubit).matrix)
    (hAR : takeAR ρ.matrix=(maximallyMixed (Qubit × Qubit)).matrix) : physicalClass=0 := by
  apply positive_law_forces_class_zero (globalYMass ρ) (actual_global_Y_nonnegative ρ)
  · intro a;rw [actual_Y_AB_marginal,hAB,actual_bell_Y_mass];simp
  · intro b;rw [actual_Y_BR_marginal,hBR,actual_bell_Y_mass];simp
  · rw [actual_Y_AR_marginal,hAR,actual_independent_Y_mass];norm_num

theorem actual_quantum_no_global (ρ : Density ThreeQubits)
    (hAB : takeAB ρ.matrix=(bellDensity Qubit).matrix)
    (hBR : takeBR ρ.matrix=(bellDensity Qubit).matrix)
    (hAR : takeAR ρ.matrix=(maximallyMixed (Qubit × Qubit)).matrix) : False :=
  physical_class_nonzero (actual_quantum_forces_class_zero ρ hAB hBR hAR)

/-- Change the physical anchor to AR00: the same supports now admit the
actual bit assignment (0,1,0). Zero class still does not imply PSD gluing. -/
theorem equal_anchor_solvable : delta (0,1,0)=(1,1,0) := by norm_num [delta]

end SixBirdsBH.Access.CechComparison
