import SixBirdsBH.Architecture.SelectiveLaw.Law
import SixBirdsBH.Access.OperationalQuotient

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.SelectiveLaw
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Instruments SixBirdsBH.Access SixBirdsBH.Architecture
open SixBirdsBH.Architecture.NativeTomography SixBirdsBH.Architecture.LocalAcquisition
open SixBirdsBH.Architecture.SelectiveTomography
set_option maxHeartbeats 2400000
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Experimental equivalence for the specifically constructed selective native
family. This is an equality of exact laws, not observed samples or finite bins. -/
def SelectiveLawEq (k : ℕ) (ρ σ : Density (Basis W)) : Prop :=
  ∀ A : Finset W,A.card≤k → ∀ s : Selected A → Fin 4,selectedLaw A s ρ=selectedLaw A s σ

/-- Independently established tomography completeness pays the reverse return;
no desired marginal is installed in the actual outcome-law definition. -/
theorem selective_laws_iff_marginals (k : ℕ) (ρ σ : Density (Basis W)) :
    SelectiveLawEq k ρ σ ↔ ∀ A : Finset W,A.card≤k → fewBodyDensity A ρ=fewBodyDensity A σ := by
  constructor
  · intro h A hA
    apply density_eq_of_tomography_probabilities
    intro s b
    have he:=congrArg (fun μ : FiniteLaw (Basis (Selected A)) => μ.mass b) (h A hA s)
    change (selectedLaw A s ρ).mass b=(selectedLaw A s σ).mass b at he
    simpa only [selected_law_mass] using he
  · intro h A hA s
    apply FiniteLaw.ext
    intro b
    rw [selected_law_mass,selected_law_mass,h A hA]

theorem empty_selected_law (s : Selected (∅ : Finset W) → Fin 4) (ρ : Density (Basis W)) :
    selectedLaw ∅ s ρ=FiniteLaw.point (zeroWord (Selected (∅ : Finset W))) := by
  letI : IsEmpty (Selected (∅ : Finset W)) := ⟨fun q => (Finset.notMem_empty q.val) q.property⟩
  apply FiniteLaw.ext
  intro b
  change (selectedLaw ∅ s ρ).mass b=if b=zeroWord _ then 1 else 0
  rw [if_pos (Subsingleton.elim _ _)]
  have hm : (selectedLaw ∅ s ρ).mass (default : Basis (Selected (∅ : Finset W)))=1 := by
    simpa only [Fintype.sum_unique] using (selectedLaw ∅ s ρ).total
  simpa only [show (default : Basis (Selected (∅ : Finset W)))=b from Subsingleton.elim _ _] using hm

theorem zero_k_laws_equal (ρ σ : Density (Basis W)) : SelectiveLawEq 0 ρ σ := by
  intro A hA s
  have ha : A=∅ := Finset.card_eq_zero.mp (by omega)
  subst A
  rw [empty_selected_law,empty_selected_law]

/-- A real native bill for every admitted family member; it is not a claim
about all arbitrary depth-three programs or any setting-coin implementation. -/
theorem family_native_bill (k : ℕ) (A : Finset W) (hA : A.card≤k) (s : Selected A → Fin 4) :
    multiGateDepth (selectiveWord A s)≤2 ∧ multiMeasurementRounds (selectiveWord A s)≤1 ∧
    multiDepth (selectiveWord A s)≤3 ∧ multiGateCount (selectiveWord A s)≤2*k ∧
    multiTCount (selectiveWord A s)=0 := by
  have h:=selective_word_bill A s
  exact ⟨h.1,h.2.1,h.2.2.1,by omega,h.2.2.2.2⟩

variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {order : P ≃ Fin n}

/-- The runtime acts on Radiation only. Original Hole and all inaccessible
Ref/E_F are included as references, never as setting/probe input wires. -/
def originalSelectedLaw (S : LegalSchedule order) (ρ₀ : Density (Basis P × Basis E))
    (t : ℕ) (A : Finset (Radiation order t)) (s : Selected A → Fin 4) :=
  referenceSelectedLaw A s (originalTaggedInput S ρ₀ t)

theorem original_selected_law_mass (S : LegalSchedule order)
    (ρ₀ : Density (Basis P × Basis E)) (t : ℕ)
    (A : Finset (Radiation order t)) (s : Selected A → Fin 4) (b : Basis (Selected A)) :
    (originalSelectedLaw S ρ₀ t A s).mass b=
      outcomeProbability (tomographyPOVM s) b (fewBodyDensity A (S.atCut ρ₀ t).marginalRight) := by
  unfold originalSelectedLaw
  rw [reference_selected_law_mass]
  have he : localMarginal (originalTaggedInput S ρ₀ t)=(S.atCut ρ₀ t).marginalRight := by
    apply density_ext
    rfl
  rw [he]

def OriginalSelectiveLawEq (S : LegalSchedule order) (t k : ℕ)
    (ρ₀ σ₀ : Density (Basis P × Basis E)) : Prop :=
  ∀ A : Finset (Radiation order t),A.card≤k → ∀ s : Selected A → Fin 4,
    originalSelectedLaw S ρ₀ t A s=originalSelectedLaw S σ₀ t A s

/-- Exact original-source applicability, at every Nat cut and for arbitrary
correlated original states. S is the same fixed known host in both inputs. -/
theorem original_laws_iff_radiation_marginals (S : LegalSchedule order) (t k : ℕ)
    (ρ₀ σ₀ : Density (Basis P × Basis E)) :
    OriginalSelectiveLawEq S t k ρ₀ σ₀ ↔ ∀ A : Finset (Radiation order t),A.card≤k →
      fewBodyDensity A (S.atCut ρ₀ t).marginalRight=fewBodyDensity A (S.atCut σ₀ t).marginalRight := by
  constructor
  · intro h A hA
    apply density_eq_of_tomography_probabilities
    intro s b
    have he:=congrArg (fun μ : FiniteLaw (Basis (Selected A)) => μ.mass b) (h A hA s)
    change (originalSelectedLaw S ρ₀ t A s).mass b=(originalSelectedLaw S σ₀ t A s).mass b at he
    simpa only [original_selected_law_mass] using he
  · intro h A hA s
    apply FiniteLaw.ext
    intro b
    rw [original_selected_law_mass,original_selected_law_mass,h A hA]

theorem original_zero_k_laws_equal (S : LegalSchedule order) (t : ℕ)
    (ρ₀ σ₀ : Density (Basis P × Basis E)) : OriginalSelectiveLawEq S t 0 ρ₀ σ₀ := by
  apply (original_laws_iff_radiation_marginals S t 0 ρ₀ σ₀).mpr
  intro A hA
  have ha : A=∅ := Finset.card_eq_zero.mp (by omega)
  subst A
  letI : IsEmpty (Selected (∅ : Finset (Radiation order t))) := ⟨fun q => (Finset.notMem_empty q.val) q.property⟩
  exact empty_wire_density_unique _ _

theorem original_clock_zero_laws_equal (S : LegalSchedule order) (k : ℕ)
    (ρ₀ σ₀ : Density (Basis P × Basis E)) : OriginalSelectiveLawEq S 0 k ρ₀ σ₀ := by
  apply (original_laws_iff_radiation_marginals S 0 k ρ₀ σ₀).mpr
  intro A _
  letI : IsEmpty (Selected A) := ⟨fun q => by have h:=q.val.property;omega⟩
  exact empty_wire_density_unique _ _

#print axioms selective_laws_iff_marginals
#print axioms empty_selected_law
#print axioms zero_k_laws_equal
#print axioms family_native_bill
#print axioms original_selected_law_mass
#print axioms original_laws_iff_radiation_marginals
#print axioms original_zero_k_laws_equal
#print axioms original_clock_zero_laws_equal
end SixBirdsBH.Architecture.SelectiveLaw
