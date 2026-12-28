/- Original A.6 replacement histories. Canonical adoption preserves the reviewed working Source body; Root owns execution and acceptance. -/
import SixBirdsBH.Resolutions.Replacement
import SixBirdsBH.Information.PointMismatch

/-! Source author /root/control_memory_return, 30 October 2026.
Actual finite E-dagger histories. Inputs are only a source density, physical
hole splits and hole-local isometries. Every full state is constructed by the
actual complete replacement channel. No desired marginal/profile is a field.
R contains arbitrary untouched Ref/E_F; unitaries never act on R. -/
noncomputable section
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Kronecker ENNReal
namespace SixBirdsBH.Resolutions.ReplacementHistory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Information
abbrev Rad := SixBirdsBH.Resolutions.Replacement.Radiation

private def emptyChart (R H : Type*) : (R × H) ≃ ((R × Unit) × H) where
  toFun p := ((p.1,()),p.2)
  invFun p := (p.1.1,p.2)
  left_inv _ := rfl
  right_inv p := by rcases p with ⟨⟨r,u⟩,h⟩; cases u; rfl

section OneStep
variable {R H H' : Type*} [Fintype R] [DecidableEq R]
  [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H'] {t : ℕ}

/-- Actual U on the current hole, literal emission split, reset of Q alone,
then regroup new radiation. The remaining hole is retained in the full state. -/
def step (split : H ≃ (H' × Qubit)) (U : CMatrix H H) (hU : IsEncoding U)
    (ρ : Density ((R × Rad t) × H)) : Density ((R × Rad (t+1)) × H') :=
  (((SixBirdsBH.Resolutions.Replacement.fullReset
    ((interiorEvolution ρ U hU).reindex (Equiv.prodCongr (Equiv.refl _) split))).reindex
      ((Equiv.prodAssoc (R × Rad t) H' Qubit).trans
        (emissionRegroup (R × Rad t) H' Qubit))).reindex
          (Equiv.prodCongr (Equiv.prodAssoc R (Rad t) Qubit) (Equiv.refl H')))

theorem step_reference_return (split : H ≃ (H' × Qubit)) (U : CMatrix H H)
    (hU : IsEncoding U) (ρ : Density ((R × Rad t) × H)) :
    (step split U hU ρ).marginalRight =
      (ρ.marginalRight.tensor (maximallyMixed Qubit)).reindex
        (Equiv.prodAssoc R (Rad t) Qubit) := by
  rw [step,density_marginal_reindex_prod]
  change (SixBirdsBH.Resolutions.Replacement.radiationOutput
    ((interiorEvolution ρ U hU).reindex (Equiv.prodCongr (Equiv.refl _) split))).reindex
      (Equiv.prodAssoc R (Rad t) Qubit) = _
  rw [SixBirdsBH.Resolutions.Replacement.radiation_output_return,
    density_marginal_reindex_prod,interiorEvolution_marginal]
  rfl
end OneStep

private theorem tensor_associate {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (ρ : Density A) (σ : Density B) (τ : Density C) :
    ((ρ.tensor σ).tensor τ).reindex (Equiv.prodAssoc A B C)=ρ.tensor (σ.tensor τ) := by
  apply density_ext
  ext ⟨a,⟨b,c⟩⟩ ⟨d,⟨e,f⟩⟩
  change (ρ.matrix a d*σ.matrix b e)*τ.matrix c f=ρ.matrix a d*(σ.matrix b e*τ.matrix c f)
  ring

private theorem tensor_right_port {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (ρ : Density A) (σ : Density B) :
    ((ρ.tensor σ).reindex (Equiv.prodComm A B)).marginalRight=σ := by
  apply density_ext
  ext b c
  change (∑ a,ρ.matrix a a*σ.matrix b c)=σ.matrix b c
  rw [← Finset.sum_mul]
  change Matrix.trace ρ.matrix*σ.matrix b c=σ.matrix b c
  rw [ρ.trace_one,one_mul]

section History
variable {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
  (H : ℕ → Type*) [∀ t,Fintype (H t)] [∀ t,DecidableEq (H t)]
  (split : (i : Fin n) → H i.val ≃ (H (i.val+1) × Qubit))
  (U : (i : Fin n) → CMatrix (H i.val) (H i.val)) (hU : ∀ i,IsEncoding (U i))
  (initial : Density (R × H 0))

/-- Finite physical history, including the complete remaining hole and every
external reference. Its clock0 radiation is genuinely empty. -/
def history : (t : ℕ) → t≤n → Density ((R × Rad t) × H t)
  | 0,_ => initial.reindex (emptyChart R (H 0))
  | t+1,ht => step (split ⟨t,by omega⟩) (U ⟨t,by omega⟩) (hU ⟨t,by omega⟩)
      (history t (by omega))

/-- Uniform in the complete initial source and every legal hole-unitary
sequence. No induction hypothesis about radiation is supplied by the caller. -/
theorem history_reference_return (t : ℕ) : ∀ ht : t≤n,
    (history H split U hU initial t ht).marginalRight =
      initial.marginalRight.tensor (SixBirdsBH.Resolutions.Replacement.radiation t) := by
  induction t with
  | zero =>
    intro ht
    apply density_ext
    ext ⟨r,u⟩ ⟨s,v⟩
    cases u
    cases v
    change (∑ h : H 0,initial.matrix (r,h) (s,h)) =
      initial.marginalRight.matrix r s*(basisState ()).matrix () ()
    simp [Density.marginalRight,partialTraceRight,basisState,Density.pure,Matrix.vecMulVec]
  | succ t ih =>
    intro ht
    change (step _ _ _ (history H split U hU initial t (by omega))).marginalRight = _
    rw [step_reference_return,ih,tensor_associate,
      ← SixBirdsBH.Resolutions.Replacement.radiation_successor]

/-- Actual physical radiation marginal, discarding only the hole and external
R at this observation endpoint; they were retained during the entire history. -/
def radiationPort (t : ℕ) (ht : t≤n) : Density (Rad t) :=
  (((history H split U hU initial t ht).marginalRight).reindex
    (Equiv.prodComm R (Rad t))).marginalRight

theorem history_radiation_return (t : ℕ) (ht : t≤n) :
    radiationPort H split U hU initial t ht =
      SixBirdsBH.Resolutions.Replacement.radiation t := by
  rw [radiationPort,history_reference_return]
  exact tensor_right_port _ _

theorem history_entropy (t : ℕ) (ht : t≤n) :
    renyiTwoBits (radiationPort H split U hU initial t ht)=(t : ℝ) := by
  rw [history_radiation_return]
  exact SixBirdsBH.Resolutions.Replacement.radiation_entropy t

def historyObservation (c : EvaporationClock n) : GridState n :=
  (c,entropyIndex n (renyiTwoBits (radiationPort H split U hU initial c.val
    (Nat.le_of_lt_succ c.isLt))))

theorem history_observation_return (c : EvaporationClock n) :
    historyObservation H split U hU initial c=SixBirdsBH.Resolutions.Replacement.observation c := by
  unfold historyObservation SixBirdsBH.Resolutions.Replacement.observation
  rw [history_radiation_return]
  rfl

theorem history_hawking_point (c : EvaporationClock n) :
    FiniteLaw.point (historyObservation H split U hU initial (nextClock c))=
      hawkingKernel (historyObservation H split U hU initial c) := by
  rw [history_observation_return,history_observation_return]
  exact SixBirdsBH.Resolutions.Replacement.hawking_point_return c

/-- The earned nonunitary source law pays predictive loss0 and both KL terms0.
No unitary classical-grid intrinsic-zero theorem is applied to E-dagger. -/
theorem history_hawking_zero_terms {L : Type*} [Fintype L]
    (μ : FiniteLaw (EvaporationClock n × L)) :
    let q := fun x : EvaporationClock n × L=>historyObservation H split U hU initial x.1
    let P := fun x : EvaporationClock n × L=>
      FiniteLaw.point (historyObservation H split U hU initial (nextClock x.1))
    predictiveLoss μ q P hawkingKernel=0 ∧ intrinsicDeficit μ q P=0 ∧
      misspecification μ q P hawkingKernel=0 := by
  dsimp only
  have hl : predictiveLoss μ
      (fun x : EvaporationClock n × L=>historyObservation H split U hU initial x.1)
      (fun x : EvaporationClock n × L=>
        FiniteLaw.point (historyObservation H split U hU initial (nextClock x.1))) hawkingKernel=0 := by
    apply (weightedKL_eq_zero_iff _ _ _).mpr
    intro x _
    exact history_hawking_point H split U hU initial x.1
  have he := markov_kl_decomposition μ
    (fun x : EvaporationClock n × L=>historyObservation H split U hU initial x.1)
    (fun x : EvaporationClock n × L=>
      FiniteLaw.point (historyObservation H split U hU initial (nextClock x.1))) hawkingKernel
  rw [hl] at he
  exact ⟨hl,(add_eq_zero.mp he.symm).1,(add_eq_zero.mp he.symm).2⟩
end History

section Original
variable {P R : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
  {n : ℕ} {order : P ≃ Fin n}

abbrev OriginalHole (order : P ≃ Fin n) (t : ℕ) := Basis (Hole order t ⊕ Fin 0)

def originalSplit (order : P ≃ Fin n) (i : Fin n) :
    OriginalHole order i.val ≃ (OriginalHole order (i.val+1) × Qubit) :=
  complementSuccessorBasis (E:=Fin 0) order i.val i.isLt

/-- Only the actual S.word at this hole/clock, with an empty extra summand. -/
def originalUnitary (S : LegalSchedule order) (i : Fin n) :
    CMatrix (OriginalHole order i.val) (OriginalHole order i.val) :=
  cliffordCircuitMatrix ((S.word i).map (CliffordGate.map
    (Function.Embedding.inl : Hole order i.val ↪ Hole order i.val ⊕ Fin 0)))

theorem original_unitary_isometry (S : LegalSchedule order) (i : Fin n) :
    IsEncoding (originalUnitary S i) := (cliffordCircuit_isClifford _).1

private def initialHoleWires (order : P ≃ Fin n) : P ≃ (Hole order 0 ⊕ Fin 0) where
  toFun p := .inl ⟨p,Nat.zero_le _⟩
  invFun p := match p with | .inl h => h.val | .inr f => Fin.elim0 f
  left_inv _ := rfl
  right_inv p := by
    rcases p with h | f
    · apply congrArg Sum.inl
      apply Subtype.ext
      rfl
    · exact Fin.elim0 f

/-- The arbitrary original physical/reference source, in the original hole
coordinates at clock0. It may contain the actual correlated Ref/E_F. -/
def originalInitial (σ : Density (Basis P × R)) : Density (R × OriginalHole order 0) :=
  σ.reindex ((Equiv.prodComm _ _).trans
    (Equiv.prodCongr (Equiv.refl R) (wireBasisEquiv (initialHoleWires order))))

def originalHistory (S : LegalSchedule order) (σ : Density (Basis P × R))
    (t : ℕ) (ht : t≤n) : Density ((R × Rad t) × OriginalHole order t) :=
  history (OriginalHole order) (originalSplit order) (originalUnitary S)
    (original_unitary_isometry S) (originalInitial σ) t ht

/-- Same original source and named-hole word sequence, with actual reset
inserted after each emission. Every clock including n has the returned state. -/
theorem original_history_radiation (S : LegalSchedule order) (σ : Density (Basis P × R))
    (t : ℕ) (ht : t≤n) :
    (((originalHistory S σ t ht).marginalRight).reindex
      (Equiv.prodComm R (Rad t))).marginalRight=
        SixBirdsBH.Resolutions.Replacement.radiation t :=
  history_radiation_return (OriginalHole order) (originalSplit order) (originalUnitary S)
    (original_unitary_isometry S) (originalInitial σ) t ht

theorem original_history_entropy (S : LegalSchedule order) (σ : Density (Basis P × R))
    (t : ℕ) (ht : t≤n) :
    renyiTwoBits ((((originalHistory S σ t ht).marginalRight).reindex
      (Equiv.prodComm R (Rad t))).marginalRight)=(t : ℝ) := by
  rw [original_history_radiation]
  exact SixBirdsBH.Resolutions.Replacement.radiation_entropy t

/-- Observation of EACH actual catalog source, under the SAME original
schedule and the actual reset history. The source family is not discarded
in the definition, and no desired entropy/source law is an input field. -/
def originalCatalogObservation {L : Type*} (S : LegalSchedule order)
    (family : L → Density (Basis P × R)) (x : EvaporationClock n × L) : GridState n :=
  (x.1,entropyIndex n (renyiTwoBits
    ((((originalHistory S (family x.2) x.1.val (Nat.le_of_lt_succ x.1.isLt)).marginalRight).reindex
      (Equiv.prodComm R (Rad x.1.val))).marginalRight)))

/-- Catalog independence is earned from the full actual source/history
return, uniformly in all possibly correlated initial Ref/E_F densities. -/
theorem original_catalog_observation_return {L : Type*} (S : LegalSchedule order)
    (family : L → Density (Basis P × R)) (x : EvaporationClock n × L) :
    originalCatalogObservation S family x=SixBirdsBH.Resolutions.Replacement.observation x.1 := by
  unfold originalCatalogObservation SixBirdsBH.Resolutions.Replacement.observation
  rw [original_history_radiation]
  rfl

theorem original_catalog_hawking_point {L : Type*} (S : LegalSchedule order)
    (family : L → Density (Basis P × R)) (x : EvaporationClock n × L) :
    FiniteLaw.point (originalCatalogObservation S family (scheduleMicroNext x))=
      hawkingKernel (originalCatalogObservation S family x) := by
  rw [original_catalog_observation_return,original_catalog_observation_return]
  exact SixBirdsBH.Resolutions.Replacement.hawking_point_return x.1

/-- Original E-dagger A6 family return: all finite catalog/time priors,
including zero masses and the absorbing terminal, have zero loss and BOTH
zero KL terms. The full family law is derived, not a fixed-source dummy label. -/
theorem original_catalog_hawking_zero_terms {L : Type*} [Fintype L]
    (S : LegalSchedule order) (family : L → Density (Basis P × R))
    (μ : FiniteLaw (EvaporationClock n × L)) :
    let q := originalCatalogObservation S family
    let future := fun x : EvaporationClock n × L=>FiniteLaw.point (q (scheduleMicroNext x))
    predictiveLoss μ q future hawkingKernel=0 ∧ intrinsicDeficit μ q future=0 ∧
      misspecification μ q future hawkingKernel=0 := by
  dsimp only
  have hl : predictiveLoss μ (originalCatalogObservation S family)
      (fun x : EvaporationClock n × L=>
        FiniteLaw.point (originalCatalogObservation S family (scheduleMicroNext x))) hawkingKernel=0 := by
    apply (weightedKL_eq_zero_iff _ _ _).mpr
    intro x _
    exact original_catalog_hawking_point S family x
  have he := markov_kl_decomposition μ (originalCatalogObservation S family)
    (fun x : EvaporationClock n × L=>
      FiniteLaw.point (originalCatalogObservation S family (scheduleMicroNext x))) hawkingKernel
  rw [hl] at he
  exact ⟨hl,(add_eq_zero.mp he.symm).1,(add_eq_zero.mp he.symm).2⟩
end Original

end SixBirdsBH.Resolutions.ReplacementHistory
