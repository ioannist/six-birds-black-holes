import SixBirdsBH.Prediction.GridEnsemble

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction

variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]

abbrev Selected (A : Finset P) := {p : P // p∈A}
abbrev Unselected (A : Finset P) := {p : P // p∉A}

/-- All selected physical wires are retained and the whole environment stays
in the complement. The inverse glues the actual physical basis word. -/
def accessChart (A : Finset P) : (Basis P × Basis E) ≃
    (Basis (Selected A) × (Basis (Unselected A) × Basis E)) where
  toFun h := ((fun p => h.1 p.val),((fun p => h.1 p.val),h.2))
  invFun h := ((fun p => if hp : p∈A then h.1 ⟨p,hp⟩ else h.2.1 ⟨p,hp⟩),h.2.2)
  left_inv h := by
    apply Prod.ext
    · funext p
      change (if hp : p∈A then h.1 p else h.1 p)=h.1 p
      split_ifs <;> rfl
    · rfl
  right_inv h := by
    apply Prod.ext
    · funext p
      simp [p.property]
    · apply Prod.ext
      · funext p
        simp [p.property]
      · rfl

def selectedDensity (A : Finset P) (ρ : Density (Basis P × Basis E)) :
    Density (Basis (Selected A)) := (ρ.reindex (accessChart A)).marginalRight

def selectedCut (A : Finset P) : (P ⊕ E) ≃ (Selected A ⊕ (Unselected A ⊕ E)) where
  toFun
    | .inl p => if hp : p∈A then .inl ⟨p,hp⟩ else .inr (.inl ⟨p,hp⟩)
    | .inr e => .inr (.inr e)
  invFun := Sum.elim (fun p => .inl p.val) (Sum.elim (fun p => .inl p.val) Sum.inr)
  left_inv p := by rcases p with p | e; by_cases hp : p∈A <;> simp [hp]; rfl
  right_inv p := by
    rcases p with p | p | e
    · simp [p.property]
    · simp [p.property]
    · rfl

theorem selected_chart_diagram (A : Finset P) :
    (sumBasisEquiv P E).symm.trans (cutBasisEquiv (selectedCut (E:=E) A))=
      (accessChart (E:=E) A).trans
        (Equiv.prodCongr (Equiv.refl _) (sumBasisEquiv (Unselected A) E).symm) := by
  apply Equiv.ext
  intro h
  apply Prod.ext
  · funext p
    rfl
  · funext p
    cases p <;> rfl

theorem selectedDensity_linear {G : Type*} [Fintype G] (A : Finset P)
    (ρ : Density (Basis P × Basis E)) (rows : G → Density (Basis P × Basis E)) (c : ℂ)
    (h : ρ.matrix=c • ∑ g,(rows g).matrix) :
    (selectedDensity A ρ).matrix=c • ∑ g,(selectedDensity A (rows g)).matrix := by
  change partialTraceRight (ρ.matrix.submatrix (accessChart A).symm (accessChart A).symm)= _
  ext a b
  simp only [partialTraceRight,h,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.sum_apply,Finset.mul_sum]
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp only [selectedDensity,Density.marginalRight,Density.reindex,partialTraceRight,
    Matrix.submatrix_apply,Finset.mul_sum]

variable {n : ℕ} {order : P ≃ Fin n}

def radiationSet (c : EvaporationClock n) : Finset P := Finset.univ.filter (fun p => (order p).val<c.val)
def accessSet (c : EvaporationClock n) (I : Finset P) : Finset P := radiationSet (order:=order) c ∪ I
def LegalInterior (c : EvaporationClock n) (I : Finset P) : Prop := ∀ p∈I,c.val≤(order p).val

def scheduleAccessDensity (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (c : EvaporationClock n) (I : Finset P) : Density (Basis (Selected (accessSet (order:=order) c I))) :=
  selectedDensity _ (S.state ρ c.val)

theorem schedule_selected_cut (S : LegalSchedule order) (ρ : Density (Basis P × Basis E))
    (t : ℕ) (A : Finset P) :
    (evolvedAtCut (selectedCut (E:=E) A) (S.extendedWord E t)
      (ρ.reindex (sumBasisEquiv P E).symm)).marginalRight=selectedDensity A (S.state ρ t) := by
  have he : (ρ.reindex (sumBasisEquiv P E).symm).encode
      (cliffordCircuitMatrix (S.extendedWord E t)) (cliffordCircuit_isClifford _).1=
      (S.state ρ t).reindex (sumBasisEquiv P E).symm := by
    unfold LegalSchedule.state
    rw [density_reindex_encode]
    apply density_ext
    change cliffordCircuitMatrix (S.extendedWord E t)*_*(cliffordCircuitMatrix (S.extendedWord E t))ᴴ= _
    rw [S.extendedWord_matrix]
    rfl
  unfold evolvedAtCut
  rw [he,density_reindex_trans,selected_chart_diagram,← density_reindex_trans,
    density_marginal_reindex_prod]
  rfl

theorem radiation_in_access (c : EvaporationClock n) (I : Finset P) :
    radiationSet (order:=order) c ⊆ accessSet (order:=order) c I := Finset.subset_union_left

theorem access_card (c : EvaporationClock n) (I : Finset P) (hI : LegalInterior (order:=order) c I) :
    (accessSet (order:=order) c I).card=c.val+I.card := by
  have hd : Disjoint (radiationSet (order:=order) c) I := by
    apply Finset.disjoint_left.mpr
    intro p hp hi
    have hp' := (Finset.mem_filter.mp hp).2
    have hi' := hI p hi
    omega
  rw [accessSet,Finset.card_union_of_disjoint hd]
  congr 1
  have he : Selected (radiationSet (order:=order) c) ≃ Radiation order c.val :=
    Equiv.subtypeEquivRight (fun p => by simp [radiationSet])
  exact (Fintype.card_coe _).symm.trans
    ((Fintype.card_congr he).trans (radiation_card order c.val (by have := c.isLt; omega)))

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {physicalOrder : ClassicalWires D F Z ≃ Fin n}

def classicalAccessDensity (S : LegalSchedule physicalOrder) (c : EvaporationClock n)
    (I : Finset (ClassicalWires D F Z)) (d : D → Bool) (f : F → Bool) :=
  scheduleAccessDensity S (classicalScheduleInitial d f) c I

def averagedClassicalAccessDensity (S : LegalSchedule physicalOrder) (c : EvaporationClock n)
    (I : Finset (ClassicalWires D F Z)) (d : D → Bool) :=
  scheduleAccessDensity S ((classicalFormationAverage (F:=F) (Z:=Z) d).tensor
    (basisState (zeroWord (Fin 0)))) c I

theorem classical_access_average_matrix (S : LegalSchedule physicalOrder) (c : EvaporationClock n)
    (I : Finset (ClassicalWires D F Z)) (d : D → Bool) :
    (averagedClassicalAccessDensity S c I d).matrix=
      (Fintype.card (F → Bool) : ℂ)⁻¹ • ∑ f,(classicalAccessDensity S c I d f).matrix := by
  let rows := fun f : F → Bool => classicalScheduleInitial (Z:=Z) d f
  let ρ := (classicalFormationAverage (F:=F) (Z:=Z) d).tensor (basisState (zeroWord (Fin 0)))
  have hρ : ρ.matrix=(Fintype.card (F → Bool) : ℂ)⁻¹ • ∑ f,(rows f).matrix := by
    change (classicalFormationAverage (F:=F) (Z:=Z) d).matrix ⊗ₖ (basisState (zeroWord (Fin 0))).matrix= _
    rw [classicalFormationAverage_catalog_matrix]
    ext ⟨a,e⟩ ⟨b,g⟩
    simp only [Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply,
      rows,classicalScheduleInitial,Density.tensor]
    rw [mul_assoc,Finset.sum_mul]
  have hs : (S.state ρ c.val).matrix=(Fintype.card (F → Bool) : ℂ)⁻¹ •
      ∑ f,(S.state (rows f) c.val).matrix := by
    change (S.cumulative c.val ⊗ₖ (1 : CMatrix (Basis (Fin 0)) _))*ρ.matrix*
      (S.cumulative c.val ⊗ₖ (1 : CMatrix (Basis (Fin 0)) _))ᴴ= _
    rw [hρ,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
    rfl
  exact selectedDensity_linear _ (S.state ρ c.val) (fun f => S.state (rows f) c.val) _ hs

end SixBirdsBH.Recovery
