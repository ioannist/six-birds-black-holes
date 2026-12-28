import SixBirdsBH.AllSixFinite.Schedule
import SixBirdsBH.Limits.NativeBudgetReturn
import SixBirdsBH.Thermodynamics.GibbsFourState
import SixBirdsBH.SoftHair.Protocol

noncomputable section
set_option maxHeartbeats 900000
open scoped BigOperators Matrix Kronecker
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Limits.NativeBudgetReturn (adjoint_isometry density_encode_adjoint_cancel)
open SixBirdsBH.Thermodynamics

namespace SixBirdsBH.AllSixFinite

/-- At clock one, the entire emitted register is C. In this chart B is
traced together with the other three wires and the reference. -/
def clockOneChart {E R T : Type} (e : Basis E ≃ R × T) :
    (Basis (Fin 5) × Basis E) ≃ Qubit × (Qubit × ((PairBasis × T) × (DiaryBasis × R))) :=
  (blockChart e).trans ((Equiv.prodCongr pairQubits (Equiv.refl _)).trans
    (Equiv.prodAssoc _ _ _))

def clockOneRadiation (ρ : Density (Basis (Fin 5) × Basis (Fin 0))) : Density Qubit :=
  (ρ.reindex (clockOneChart classicalEnvironment)).marginalRight

private theorem bell_left_tensor_marginal {I : Type} [Fintype I] (σ : Density I) :
    (((bellCB.tensor σ).reindex (Equiv.prodCongr pairQubits (Equiv.refl I))).reindex
      (Equiv.prodAssoc Qubit Qubit I)).marginalRight = maximallyMixed Qubit := by
  apply density_ext
  ext a b
  change (∑ x : Qubit × I, (bellDensity Qubit).matrix (a,x.1) (b,x.1) *
    σ.matrix x.2 x.2) = _
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  change (∑ c : Qubit, (bellDensity Qubit).matrix (a,c) (b,c) * Matrix.trace σ.matrix) = _
  simp only [σ.trace_one, mul_one]
  exact congrArg (fun τ : Density Qubit => τ.matrix a b) (bellDensity_marginal (I:=Qubit))

theorem t1_clock_one_radiation (d : Bool) (f : FormationFlag) :
    clockOneRadiation (classicalState d f 1) = maximallyMixed Qubit := by
  unfold clockOneRadiation clockOneChart
  simp only [← density_reindex_trans]
  rw [classical_early_factorization]
  exact bell_left_tensor_marginal _

/-- Rechart the actual full radiation cut to the named C readout. -/
private def oneRadiationBit : Basis (Radiation order 1) ≃ Qubit where
  toFun x := x earlyOutgoing
  invFun q := fun _ => q
  left_inv x := by
    funext r
    have hr : r = earlyOutgoing := by
      apply Subtype.ext
      apply Fin.ext
      have hh := r.property
      change r.val.val < 1 at hh
      change r.val.val = 0
      omega
    rw [hr]
  right_inv _ := rfl

private def clockOneHoleWires : Hole order 1 ≃ Fin 4 where
  toFun q := ⟨q.val.val - 1, by have := q.val.isLt; omega⟩
  invFun i := ⟨⟨i.val + 1, by have := i.isLt; omega⟩, by change 1 ≤ i.val+1; omega⟩
  left_inv q := by
    apply Subtype.ext
    apply Fin.ext
    have h := q.property
    change 1 ≤ q.val.val at h
    change q.val.val - 1 + 1 = q.val.val
    omega
  right_inv i := by apply Fin.ext; simp

private def oneRadiationRest :
    (Basis (Hole order 1) × Basis (Fin 0)) ≃
      (Qubit × ((PairBasis × PUnit.{1}) × (DiaryBasis × PUnit.{1}))) where
  toFun x := (x.1 (clockOneHoleWires.symm 2),
    ((fun i => x.1 (clockOneHoleWires.symm (![0,3] i)),PUnit.unit),
      (fun _ => x.1 (clockOneHoleWires.symm 1),PUnit.unit)))
  invFun x := (fun q => (![x.2.1.1 0,x.2.2.1 0,x.1,x.2.1.1 1] : Fin 4 → Qubit)
    (clockOneHoleWires q), Fin.elim0)
  left_inv x := by
    apply Prod.ext
    · funext q
      obtain ⟨i,rfl⟩ := clockOneHoleWires.symm.surjective q
      dsimp only
      rw [Equiv.apply_symm_apply]
      fin_cases i <;> rfl
    · funext i; exact Fin.elim0 i
  right_inv x := by
    rcases x with ⟨b,⟨⟨f,⟨⟩⟩,⟨d,⟨⟩⟩⟩⟩
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> apply Prod.ext
      · funext q; fin_cases q <;> rfl
      · rfl
      · funext q; fin_cases q; rfl
      · rfl

theorem t1_complete_schedule_radiation (d : Bool) (f : FormationFlag) :
    ((allSixSchedule.atCut (classicalInput d f) 1).marginalRight.reindex oneRadiationBit) =
      maximallyMixed Qubit := by
  have hc : (LegalSchedule.chart (E:=Fin 0) order 1).trans
      (Equiv.prodCongr oneRadiationBit oneRadiationRest) = clockOneChart classicalEnvironment := by
    apply Equiv.ext
    intro x
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · apply Prod.ext <;> apply Prod.ext
        · funext i; fin_cases i <;> rfl
        · rfl
        · funext i; fin_cases i; rfl
        · rfl
  unfold LegalSchedule.atCut
  rw [← density_marginal_reindex_prod _ _ oneRadiationRest, density_reindex_trans, hc]
  exact t1_clock_one_radiation d f

abbrev ClassicalCatalog := Bool × FormationFlag

def terminalCatalogWord (x : ClassicalCatalog) : Basis (Fin 5) :=
  registers.symm (flagWord (diaryFlags x.1),
    (formationFlagEquiv x.2, zeroWord (Fin 2)))

private theorem classical_input_physical (x : ClassicalCatalog) :
    (classicalInput x.1 x.2).marginalRight = basisState (terminalCatalogWord x) := by
  have h := classical_input_blocks x.1 x.2
  simp only [blankInput, noReference, diaryInput, formationInput, basisState_reindex,
    basisState_tensor] at h
  have hi := congrArg (fun ρ => ρ.reindex (blockChart classicalEnvironment).symm) h
  dsimp only at hi
  rw [density_reindex_symm, basisState_reindex] at hi
  rw [hi]
  change (basisState (terminalCatalogWord x, (classicalEnvironment : Basis (Fin 0) ≃ PUnit.{1} × PUnit.{1}).symm
    (PUnit.unit, PUnit.unit))).marginalRight = _
  rw [← basisState_tensor, density_tensor_marginal]

def terminalInverse : CMatrix (Basis (Fin 5)) (Basis (Fin 5)) :=
  (allSixSchedule.cumulative 5)ᴴ

theorem terminalInverse_isometry : IsEncoding terminalInverse :=
  adjoint_isometry _ (allSixSchedule.cumulative_isClifford 5).1

theorem t1_terminal_inverse (x : ClassicalCatalog) :
    ((classicalState x.1 x.2 5).marginalRight.encode terminalInverse
      terminalInverse_isometry) = basisState (terminalCatalogWord x) := by
  rw [classicalState, LegalSchedule.state_physical_marginal]
  have hh := density_encode_adjoint_cancel (classicalInput x.1 x.2).marginalRight _
    (allSixSchedule.cumulative_isClifford 5).1
  exact hh.trans (classical_input_physical x)

theorem t1_terminal_born (x : ClassicalCatalog) (z : Basis (Fin 5)) :
    (((classicalState x.1 x.2 5).marginalRight.encode terminalInverse
      terminalInverse_isometry).matrix z z).re = if z = terminalCatalogWord x then 1 else 0 := by
  rw [t1_terminal_inverse]
  by_cases h : z = terminalCatalogWord x <;>
    simp [basisState, Density.pure, Matrix.vecMulVec, h]

theorem t1_terminal_catalog_injective : Function.Injective terminalCatalogWord := by
  rintro ⟨d,f⟩ ⟨d',f'⟩ h
  have hh := registers.symm.injective h
  have hd := congrArg (fun p : DiaryBasis × (PairBasis × PairBasis) => p.1 0) hh
  have hf := formationFlagEquiv.injective (congrArg (fun p => p.2.1) hh)
  have he : d = d' := by
    cases d <;> cases d' <;> first | rfl | exact False.elim (by nomatch hd)
  exact Prod.ext he hf

theorem t1_hidden_fiber_sizes :
    Fintype.card ClassicalCatalog = 2^3 ∧ Fintype.card FormationFlag = 2^2 := by decide

theorem t1_hidden_fiber_bits :
    Real.logb 2 (Fintype.card ClassicalCatalog) = 3 ∧
    Real.logb 2 (Fintype.card FormationFlag) = 2 := by
  obtain ⟨h₁,h₂⟩ := t1_hidden_fiber_sizes
  rw [h₁,h₂]
  push_cast
  rw [show (8:ℝ) = 2^3 by norm_num, show (4:ℝ) = 2^2 by norm_num]
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
  norm_num

/-- Index the four actual L,A computational input labels with 00 first. -/
def formationIndex : FormationFlag ≃ Fin 4 where
  toFun f := if f.1 then (if f.2 then 3 else 2) else (if f.2 then 1 else 0)
  invFun i := (decide (2 ≤ i.val), decide (i.val % 2 = 1))
  left_inv f := by rcases f with ⟨a,b⟩; cases a <;> cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

def formationHamiltonian : CMatrix PairBasis PairBasis :=
  1 - (formationInput (false,false)).matrix

/-- Extend the input cost by identities on the other wires, then transport
the observable with the very same cumulative operator as the state. -/
def physicalFormationHamiltonian : CMatrix (Basis (Fin 5)) (Basis (Fin 5)) :=
  relocate registers.symm (1 ⊗ₖ (formationHamiltonian ⊗ₖ 1))

def scheduledFormationHamiltonian (t : Fin 6) : CMatrix (Basis (Fin 5)) (Basis (Fin 5)) :=
  let U := allSixSchedule.cumulative t.val
  U * physicalFormationHamiltonian * Uᴴ

theorem t2_formation_cost (x : ClassicalCatalog) :
    (physicalFormationHamiltonian (terminalCatalogWord x) (terminalCatalogWord x)).re =
      GibbsFourState.cost (formationIndex x.2) := by
  rcases x with ⟨d,a,b⟩
  unfold physicalFormationHamiltonian terminalCatalogWord
  simp only [relocate, Matrix.submatrix_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  change ((1 : CMatrix DiaryBasis DiaryBasis) _ _ *
    (formationHamiltonian _ _ * (1 : CMatrix PairBasis PairBasis) _ _)).re = _
  rw [Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, one_mul]
  cases a <;> cases b <;> norm_num [formationHamiltonian, formationInput,
    formationFlagEquiv, formationIndex, formationFlags, flagWord, GibbsFourState.cost,
    basisState, Density.pure, Matrix.vecMulVec, Matrix.sub_apply, Matrix.one_apply]
  all_goals
    split
    · rename_i h
      have h0 := congrFun h (0 : Fin 2)
      contradiction
    · norm_num [Fin.ext_iff]

theorem t2_terminal_energy_transport :
    terminalInverse * scheduledFormationHamiltonian 5 * terminalInverseᴴ =
      physicalFormationHamiltonian := by
  dsimp [terminalInverse, scheduledFormationHamiltonian]
  rw [Matrix.conjTranspose_conjTranspose]
  let U := allSixSchedule.cumulative 5
  have h : Uᴴ * U = 1 := (allSixSchedule.cumulative_isClifford 5).1
  calc
    _ = (Uᴴ * U) * physicalFormationHamiltonian * (Uᴴ * U) := by noncomm_ring
    _ = _ := by rw [h, Matrix.one_mul, Matrix.mul_one]

open GibbsCore GibbsPrice GibbsDifferential in
theorem t2_actual_gibbs (b : ℝ) (hb : 0 < b) (ht : b < 3/4) :
    (∀ d f, (physicalFormationHamiltonian (terminalCatalogWord (d,f))
      (terminalCatalogWord (d,f))).re = GibbsFourState.cost (formationIndex f)) ∧
    inverseMean GibbsFourState.cost b = Real.log (3*(1-b)/b) ∧
    (∀ f, (gibbs GibbsFourState.cost (GibbsFourState.activeLambda b)).mass (formationIndex f) =
      if f = (false,false) then 1-b else b/3) ∧
    variance (gibbs GibbsFourState.cost (GibbsFourState.activeLambda b))
      GibbsFourState.cost = b*(1-b) ∧
    HasDerivAt (inverseMean GibbsFourState.cost) (-(b*(1-b))⁻¹) b := by
  refine ⟨fun d f => t2_formation_cost (d,f), GibbsFourState.actual_price_at_budget b hb ht,
    ?_, GibbsFourState.actual_variance_at_budget b hb ht,
    GibbsFourState.actual_inverse_derivative b hb ht⟩
  intro f
  rw [GibbsFourState.actual_mass_at_budget b hb ht]
  rcases f with ⟨a,c⟩
  cases a <;> cases c <;> rfl

open GibbsCore GibbsPrice GibbsDifferential in
theorem t2_gibbs_half :
    (∀ f, (gibbs GibbsFourState.cost (GibbsFourState.activeLambda (1/2))).mass
      (formationIndex f) = if f = (false,false) then 1/2 else 1/6) ∧
    variance (gibbs GibbsFourState.cost (GibbsFourState.activeLambda (1/2)))
      GibbsFourState.cost = 1/4 ∧
    HasDerivAt (inverseMean GibbsFourState.cost) (-4) (1/2) := by
  obtain ⟨_,_,hm,hv,hd⟩ := t2_actual_gibbs (1/2) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · intro f; rw [hm]; split <;> norm_num
  · rw [hv]; norm_num
  · norm_num at hd ⊢
    exact hd

open SixBirdsBH.SoftHair

def hairFlag (p : Bool) (f : FormationFlag) : FormationFlag :=
  formationIndex.symm (Protocol.action p (formationIndex f))

def hairFlagPerm (p : Bool) : FormationFlag ≃ FormationFlag where
  toFun := hairFlag p
  invFun := hairFlag p
  left_inv f := by simp [hairFlag, Protocol.action_involution]
  right_inv f := by simp [hairFlag, Protocol.action_involution]

def hairPairPerm (p : Bool) : PairBasis ≃ PairBasis :=
  (formationFlagEquiv.symm.trans (hairFlagPerm p)).trans formationFlagEquiv

def hairLabelWord (p : Bool) : List (CliffordGate (Fin 2)) :=
  if p then [.cx 0 1 (by decide)] else
    [.cx 0 1 (by decide), .cx 1 0 (by decide), .cx 0 1 (by decide)]

private def hairLabelMatrix (p : Bool) : CMatrix PairBasis PairBasis :=
  cliffordCircuitMatrix (hairLabelWord p)

private theorem hairLabel_entry (p : Bool) (i j : PairBasis) :
    hairLabelMatrix p i j = if i = hairPairPerm p j then 1 else 0 := by
  have he (c t : Fin 2) (h : c ≠ t) (x y : PairBasis) :
      (CliffordGate.cx c t h).matrix x y = cxMatrix (x c,x t) (y c,y t) := by
    rw [cxGate_matrix_apply]
    have hn (z : {q : Fin 2 // q ≠ c ∧ q ≠ t}) : False := by
      have hzc := z.2.1
      have hzt := z.2.2
      rcases z with ⟨z,_⟩
      fin_cases z <;> fin_cases c <;> fin_cases t <;> contradiction
    rw [if_pos (funext fun z => (hn z).elim), mul_one]
  let e := formationFlagEquiv
  have hs (g : PairBasis → ℂ) :
      (∑ x : PairBasis, g x) = g (e (false,false)) + g (e (false,true)) +
        (g (e (true,false)) + g (e (true,true))) := by
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    abel
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := e.surjective j
  have hp (f : FormationFlag) : hairPairPerm p (e f) = e (hairFlag p f) := by
    change e (hairFlag p (e.symm (e f))) = _
    rw [Equiv.symm_apply_apply]
  simp only [hp, e.apply_eq_iff_eq]
  cases p <;> cases a <;> cases b <;> cases c <;> cases d <;>
    simp [hairLabelMatrix, hairLabelWord, cliffordCircuitMatrix, Matrix.mul_apply, hs, he,
      e, formationFlagEquiv, formationFlags, flagWord, cxMatrix, hairFlag,
      formationIndex, Protocol.action, Protocol.A, Protocol.B] <;> first | decide | rfl

private theorem label_basis_action (p : Bool) (f : FormationFlag) :
    ((formationInput f).encode (hairLabelMatrix p)
      (cliffordCircuit_isClifford _).1) = formationInput (hairFlag p f) := by
  apply density_ext
  ext i j
  unfold formationInput
  rw [SixBirdsBH.Examples.basis_encoded_matrix]
  simp only [hairLabel_entry]
  have hp : hairPairPerm p (flagWord (formationFlags f)) = formationFlagEquiv (hairFlag p f) := by
    change formationFlagEquiv (hairFlag p (formationFlagEquiv.symm (formationFlagEquiv f))) = _
    rw [Equiv.symm_apply_apply]
  rw [hp]
  change ((if i = formationFlagEquiv (hairFlag p f) then (1:ℂ) else 0) *
    star (if j = formationFlagEquiv (hairFlag p f) then 1 else 0)) =
    (basisState (formationFlagEquiv (hairFlag p f))).matrix i j
  by_cases hi : i = formationFlagEquiv (hairFlag p f) <;>
    by_cases hj : j = formationFlagEquiv (hairFlag p f) <;>
    simp [basisState, Density.pure, Matrix.vecMulVec, hi, hj]

private theorem encode_tensor {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (ρ : Density I) (σ : Density J) (U : CMatrix I I) (V : CMatrix J J)
    (hU : IsEncoding U) (hV : IsEncoding V) :
    (ρ.tensor σ).encode (U ⊗ₖ V) (local_product_isometry _ _ hU hV) =
      (ρ.encode U hU).tensor (σ.encode V hV) := by
  apply density_ext
  change (U ⊗ₖ V) * (ρ.matrix ⊗ₖ σ.matrix) * (U ⊗ₖ V)ᴴ = _
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rfl

private theorem encode_no_reference (ρ : Density PairBasis) (U : CMatrix PairBasis PairBasis)
    (hU : IsEncoding U) :
    (noReference ρ).encode (U ⊗ₖ (1 : CMatrix PUnit.{1} PUnit.{1}))
      (local_product_isometry _ _ hU (by simp [IsEncoding])) = noReference (ρ.encode U hU) := by
  have h (τ : Density PairBasis) : noReference τ = τ.tensor (basisState PUnit.unit) := by
    apply density_ext
    ext ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
    change τ.matrix i j = τ.matrix i j * (basisState PUnit.unit).matrix PUnit.unit PUnit.unit
    simp [basisState, Density.pure, Matrix.vecMulVec]
  rw [h]
  exact (encode_tensor ρ (basisState PUnit.unit) U (1 : CMatrix PUnit.{1} PUnit.{1})
    hU (by simp [IsEncoding])).trans (by rw [density_encode_identity, ← h])

/-- Bell decode, the native reversible permutation, then Bell re-encode. -/
def hairLocal (p : Bool) : CMatrix (PairBasis × PUnit.{1}) (PairBasis × PUnit.{1}) :=
  (pairOperator ⊗ₖ (1 : CMatrix PUnit.{1} PUnit.{1})) *
    ((hairLabelMatrix p ⊗ₖ (1 : CMatrix PUnit.{1} PUnit.{1})) *
      (pairOperator ⊗ₖ (1 : CMatrix PUnit.{1} PUnit.{1}))ᴴ)

private theorem square_iso_mul {I : Type} [Fintype I] [DecidableEq I]
    (U V : CMatrix I I) (hu : IsEncoding U) (hv : IsEncoding V) : IsEncoding (U*V) := by
  change (U*V)ᴴ*(U*V) = 1
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Vᴴ, hu,
    Matrix.mul_one, hv]

private theorem hairLocal_iso (p : Bool) : IsEncoding (hairLocal p) := by
  have hU := local_product_isometry pairOperator (1 : CMatrix PUnit.{1} PUnit.{1})
    pairOperator_isometry (by simp [IsEncoding])
  have hV := local_product_isometry (hairLabelMatrix p) (1 : CMatrix PUnit.{1} PUnit.{1})
    (cliffordCircuit_isClifford (hairLabelWord p)).1 (by simp [IsEncoding])
  exact square_iso_mul _ _ hU (square_iso_mul _ _ hV (adjoint_isometry _ hU))

private theorem hairLocal_action (p : Bool) (f : FormationFlag) :
    (formationPair (noReference (formationInput f))).encode (hairLocal p)
      (hairLocal_iso p) = formationPair (noReference (formationInput (hairFlag p f))) := by
  let U := pairOperator ⊗ₖ (1 : CMatrix PUnit.{1} PUnit.{1})
  let V := hairLabelMatrix p ⊗ₖ (1 : CMatrix PUnit.{1} PUnit.{1})
  have hU : IsEncoding U := local_product_isometry _ _ pairOperator_isometry (by simp [IsEncoding])
  have hV : IsEncoding V := local_product_isometry _ _
    (cliffordCircuit_isClifford (hairLabelWord p)).1 (by simp [IsEncoding])
  have hUV := square_iso_mul _ _ hV (adjoint_isometry _ hU)
  unfold hairLocal
  rw [← density_encode_comp _ _ _ hUV hU (hairLocal_iso p),
    ← density_encode_comp _ _ _ (adjoint_isometry _ hU) hV hUV]
  unfold formationPair
  rw [density_encode_adjoint_cancel]
  have hp := encode_no_reference (formationInput f) (hairLabelMatrix p)
    (cliffordCircuit_isClifford (hairLabelWord p)).1
  rw [hp, label_basis_action]

private def hairBlock (p : Bool) :
    CMatrix (PairBasis × ((PairBasis × PUnit.{1}) × (DiaryBasis × PUnit.{1})))
            (PairBasis × ((PairBasis × PUnit.{1}) × (DiaryBasis × PUnit.{1}))) :=
  1 ⊗ₖ (hairLocal p ⊗ₖ 1)

private theorem hairBlock_iso (p : Bool) : IsEncoding (hairBlock p) :=
  local_product_isometry _ _ (by simp [IsEncoding])
    (local_product_isometry _ _ (hairLocal_iso p) (by simp [IsEncoding]))

/-- The gate acts inside on L,A with C,B,D and the environment held fixed. -/
def hairIntervene (p : Bool) (ρ : Density (Basis (Fin 5) × Basis (Fin 0))) :
    Density (Basis (Fin 5) × Basis (Fin 0)) :=
  ((ρ.reindex (blockChart classicalEnvironment)).encode (hairBlock p)
    (hairBlock_iso p)).reindex (blockChart classicalEnvironment).symm

theorem t3_intervention_label (p d : Bool) (f : FormationFlag) :
    hairIntervene p (classicalState d f 1) = classicalState d (hairFlag p f) 1 := by
  apply density_reindex_injective (blockChart classicalEnvironment)
  unfold hairIntervene
  have hr := density_reindex_symm
    (((classicalState d f 1).reindex (blockChart classicalEnvironment)).encode (hairBlock p)
      (hairBlock_iso p)) (blockChart classicalEnvironment).symm
  simp only [Equiv.symm_symm] at hr
  rw [hr, classical_early_factorization, classical_early_factorization]
  let I₁ : CMatrix PairBasis PairBasis := 1
  let I₂ : CMatrix (DiaryBasis × PUnit.{1}) (DiaryBasis × PUnit.{1}) := 1
  have h₁ : IsEncoding I₁ := by simp [I₁, IsEncoding]
  have h₂ : IsEncoding I₂ := by simp [I₂, IsEncoding]
  have hU := local_product_isometry (hairLocal p) I₂ (hairLocal_iso p) h₂
  change ((bellCB.tensor _).encode (I₁ ⊗ₖ (hairLocal p ⊗ₖ I₂))
    (local_product_isometry _ _ h₁ hU)) = _
  rw [encode_tensor _ _ I₁ _ h₁ hU, encode_tensor _ _ _ I₂ (hairLocal_iso p) h₂]
  dsimp only [I₁,I₂]
  rw [density_encode_identity, density_encode_identity, hairLocal_action]

theorem t3_intervention_radiation (p : Bool)
    (ρ : Density (Basis (Fin 5) × Basis (Fin 0))) :
    clockOneRadiation (hairIntervene p ρ) = clockOneRadiation ρ := by
  let e := (Equiv.prodCongr pairQubits
    (Equiv.refl ((PairBasis × PUnit.{1}) × (DiaryBasis × PUnit.{1})))).trans
      (Equiv.prodAssoc Qubit Qubit _)
  have he : relocate e (hairBlock p) =
      (1 : CMatrix Qubit Qubit) ⊗ₖ ((1 : CMatrix Qubit Qubit) ⊗ₖ
        (hairLocal p ⊗ₖ (1 : CMatrix (DiaryBasis × PUnit.{1}) _))) := by
    ext ⟨c,b,x⟩ ⟨c',b',x'⟩
    change (1 : CMatrix PairBasis PairBasis) (pairQubits.symm (c,b))
      (pairQubits.symm (c',b')) * (hairLocal p x.1 x'.1 *
        (1 : CMatrix (DiaryBasis × PUnit.{1}) _) x.2 x'.2) = _
    simp [Matrix.one_apply, Prod.mk.injEq, ite_mul]
    by_cases hc : c = c' <;> by_cases hb : b = b' <;> simp [hc,hb]
  have hc : (blockChart classicalEnvironment).symm.trans (clockOneChart classicalEnvironment) = e := by
    ext1 x
    change e ((blockChart classicalEnvironment) ((blockChart classicalEnvironment).symm x)) = e x
    rw [Equiv.apply_symm_apply]
  unfold clockOneRadiation hairIntervene
  rw [density_reindex_trans, hc, density_reindex_encode]
  apply density_ext
  change partialTraceRight (relocate e _ * _ * (relocate e _)ᴴ) = _
  rw [he, partialTraceRight_local_isometry _ _
    (local_product_isometry _ _ (by simp [IsEncoding])
      (local_product_isometry _ _ (hairLocal_iso p) (by simp [IsEncoding]))),
    Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  rfl

def hairTerminalSuffix : CMatrix (Basis (Fin 5) × Basis (Fin 0))
    (Basis (Fin 5) × Basis (Fin 0)) :=
  (allSixSchedule.cumulative 5 ⊗ₖ (1 : CMatrix (Basis (Fin 0)) (Basis (Fin 0)))) *
    (allSixSchedule.cumulative 1 ⊗ₖ (1 : CMatrix (Basis (Fin 0)) (Basis (Fin 0))))ᴴ

private theorem scheduledJoint_iso (t : ℕ) :
    IsEncoding (allSixSchedule.cumulative t ⊗ₖ (1 : CMatrix (Basis (Fin 0)) (Basis (Fin 0)))) :=
  local_product_isometry _ _ (allSixSchedule.cumulative_isClifford t).1 (by simp [IsEncoding])

theorem hairTerminalSuffix_isometry : IsEncoding hairTerminalSuffix :=
  square_iso_mul _ _ (scheduledJoint_iso 5) (adjoint_isometry _ (scheduledJoint_iso 1))

theorem t3_suffix_label_return (p d : Bool) (f : FormationFlag) :
    (hairIntervene p (classicalState d f 1)).encode hairTerminalSuffix
      hairTerminalSuffix_isometry = classicalState d (hairFlag p f) 5 := by
  rw [t3_intervention_label]
  unfold hairTerminalSuffix
  rw [← density_encode_comp _ _ _ (adjoint_isometry _ (scheduledJoint_iso 1))
    (scheduledJoint_iso 5) hairTerminalSuffix_isometry]
  unfold classicalState LegalSchedule.state
  exact congrArg (fun ρ => ρ.encode _ (scheduledJoint_iso 5))
    (density_encode_adjoint_cancel _ _ (scheduledJoint_iso 1))

theorem t3_orders (d : Bool) :
    hairIntervene true (hairIntervene false (classicalState d (false,true) 1)) =
      classicalState d (true,true) 1 ∧
    hairIntervene false (hairIntervene true (classicalState d (false,true) 1)) =
      classicalState d (true,false) 1 := by
  simp only [t3_intervention_label]
  exact ⟨rfl,rfl⟩

theorem t3_actual_scan :
    (∀ p f, formationIndex (hairFlag p f) = Protocol.action p (formationIndex f)) ∧
    Protocol.scanKernel = Protocol.chain ∧
    (∀ z, Protocol.μ z = (1/8:ℝ)) ∧ Protocol.P3 = 1 ∧
    SixBirds.extendedEPR Protocol.μ Protocol.chain = 0 := by
  refine ⟨fun p f => formationIndex.apply_symm_apply _, Protocol.scan_mechanism_return,
    Protocol.stationary_mass, ?_, Protocol.autonomous_EPR_zero⟩
  rw [Protocol.P3, Protocol.noncommuting_entry, abs_one]

theorem t3_terminal_separates_orders (d : Bool) :
    let a := (hairIntervene true (hairIntervene false (classicalState d (false,true) 1))).encode
      hairTerminalSuffix hairTerminalSuffix_isometry
    let b := (hairIntervene false (hairIntervene true (classicalState d (false,true) 1))).encode
      hairTerminalSuffix hairTerminalSuffix_isometry
    (a.marginalRight.encode terminalInverse terminalInverse_isometry) =
      basisState (terminalCatalogWord (d,(true,true))) ∧
    (b.marginalRight.encode terminalInverse terminalInverse_isometry) =
      basisState (terminalCatalogWord (d,(true,false))) ∧
    terminalCatalogWord (d,(true,true)) ≠ terminalCatalogWord (d,(true,false)) := by
  dsimp only
  have ha := t3_suffix_label_return true d (hairFlag false (false,true))
  have hb := t3_suffix_label_return false d (hairFlag true (false,true))
  rw [← t3_intervention_label false d (false,true)] at ha
  rw [← t3_intervention_label true d (false,true)] at hb
  rw [ha,hb]
  change ((classicalState d (true,true) 5).marginalRight.encode terminalInverse
    terminalInverse_isometry = _) ∧ ((classicalState d (true,false) 5).marginalRight.encode
    terminalInverse terminalInverse_isometry = _) ∧ _
  refine ⟨t1_terminal_inverse (d,(true,true)),t1_terminal_inverse (d,(true,false)),?_⟩
  intro h
  have he := t1_terminal_catalog_injective h
  have hb := congrArg (fun x : ClassicalCatalog => x.2.2) he
  cases hb

theorem t3_active_LA :
    ∃ (l a : Hole order 1), l.val = wL ∧ a.val = wA ∧ l ≠ a :=
  ⟨⟨wL,by decide⟩,⟨wA,by decide⟩,rfl,rfl,by decide⟩

theorem t3_stationary_scan :
    SixBirds.stationary Protocol.μ Protocol.scanKernel ∧
    (∀ z, Protocol.μ z = (1/8:ℝ)) ∧ Fintype.card Protocol.Z = 8 := by
  rw [Protocol.scan_mechanism_return]
  exact ⟨Protocol.autonomous_reversible_stationary.2.2.1, Protocol.stationary_mass,
    Protocol.eight_states⟩

end SixBirdsBH.AllSixFinite
