import SixBirdsBH.Recovery.AccessCarrier

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]

abbrev Extra (A B : Finset P) := {p : P // p∈B ∧ p∉A}

def nestedChart {A B : Finset P} (h : A⊆B) :
    Basis (Selected B) ≃ (Basis (Selected A) × Basis (Extra A B)) where
  toFun b := ((fun p => b ⟨p.val,h p.property⟩),(fun p => b ⟨p.val,p.property.1⟩))
  invFun b p := if hp : p.val∈A then b.1 ⟨p.val,hp⟩ else b.2 ⟨p.val,p.property,hp⟩
  left_inv b := by
    funext p
    by_cases hp : p.val∈A <;> simp [hp]
  right_inv b := by
    apply Prod.ext
    · funext p
      simp [p.property]
    · funext p
      simp [p.property.2]

def nestedComplement {A B : Finset P} (h : A⊆B) :
    (Basis (Extra A B) × (Basis (Unselected B) × Basis E)) ≃
      (Basis (Unselected A) × Basis E) where
  toFun b := ((fun p => if hp : p.val∈B then b.1 ⟨p.val,hp,p.property⟩
    else b.2.1 ⟨p.val,hp⟩),b.2.2)
  invFun b := ((fun p => b.1 ⟨p.val,p.property.2⟩),
    ((fun p => b.1 ⟨p.val,fun ha => p.property (h ha)⟩),b.2))
  left_inv b := by
    apply Prod.ext
    · funext p
      simp [p.property.1]
    · apply Prod.ext
      · funext p
        simp [p.property]
      · rfl
  right_inv b := by
    apply Prod.ext
    · funext p
      by_cases hp : p.val∈B <;> simp [hp]
    · rfl

theorem nested_chart_diagram {A B : Finset P} (h : A⊆B) :
    (accessChart (E:=E) B).trans
      ((Equiv.prodCongr (nestedChart h) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))=
      (accessChart (E:=E) A).trans (Equiv.prodCongr (Equiv.refl _) (nestedComplement h).symm) := by
  apply Equiv.ext
  intro p
  rfl

def restrictDensity {A B : Finset P} (h : A⊆B) (ρ : Density (Basis (Selected B))) :
    Density (Basis (Selected A)) := (ρ.reindex (nestedChart h)).marginalRight

theorem density_marginal_assoc {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (ρ : Density ((I × J) × K)) :
    ρ.marginalRight.marginalRight=(ρ.reindex (Equiv.prodAssoc I J K)).marginalRight := by
  apply density_ext
  ext a b
  simp only [Density.marginalRight,Density.reindex,partialTraceRight,
    Matrix.submatrix_apply,Fintype.sum_prod_type]
  rfl

/-- Restriction is the actual reindex-and-partial-trace channel, and returns
the smaller source marginal for arbitrary mixed states and environments. -/
theorem restrict_selected {A B : Finset P} (h : A⊆B) (ρ : Density (Basis P × Basis E)) :
    restrictDensity h (selectedDensity B ρ)=selectedDensity A ρ := by
  classical
  unfold restrictDensity selectedDensity
  rw [← density_marginal_reindex_prod _ (nestedChart h) (Equiv.refl _),
    density_marginal_assoc,density_reindex_trans,density_reindex_trans,
    nested_chart_diagram,← density_reindex_trans,density_marginal_reindex_prod]
  rfl

theorem selected_eq_of_larger_eq {A B : Finset P} (h : A⊆B)
    (ρ σ : Density (Basis P × Basis E)) (he : selectedDensity B ρ=selectedDensity B σ) :
    selectedDensity A ρ=selectedDensity A σ := by
  rw [← restrict_selected h ρ,← restrict_selected h σ,he]

def fullSelectedEquiv : Selected (Finset.univ : Finset P) ≃ P where
  toFun := Subtype.val
  invFun p := ⟨p,Finset.mem_univ p⟩
  left_inv _ := rfl
  right_inv _ := rfl

def fullComplementBasis : (Basis (Unselected (Finset.univ : Finset P)) × Basis E) ≃ Basis E where
  toFun := Prod.snd
  invFun e := (zeroWord _,e)
  left_inv b := by
    apply Prod.ext
    · funext p
      exact False.elim (p.property (Finset.mem_univ p.val))
    · rfl
  right_inv _ := rfl

theorem full_chart_diagram :
    (accessChart (E:=E) (Finset.univ : Finset P)).trans
      (Equiv.prodCongr (wireBasisEquiv fullSelectedEquiv) fullComplementBasis)=
      Equiv.refl (Basis P × Basis E) := by
  apply Equiv.ext
  intro p
  rfl

theorem selected_full_return (ρ : Density (Basis P × Basis E)) :
    (selectedDensity Finset.univ ρ).reindex (wireBasisEquiv fullSelectedEquiv)=ρ.marginalRight := by
  unfold selectedDensity
  rw [← density_marginal_reindex_prod _ _ fullComplementBasis,
    density_reindex_trans,full_chart_diagram]
  rfl

end SixBirdsBH.Recovery
