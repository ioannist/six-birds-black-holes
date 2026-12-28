import SixBirdsBH.Evaporation.OriginalCircuitReturn.Entropy
import SixBirdsBH.Closure.Translation.Smoothness
import SixBirdsBH.Prediction.ScheduleSaturation
import SixBirdsBH.Limits.NativeCliffordFixed
import SixBirdsBH.Recovery.CoherentSource

/-!
The shared five-wire schedule, its four sources and their exact readouts.

The closure path and the local pair tests both use the same physical
`LegalSchedule`. Its placed preparation words supply the existing tableau
entropy theorem. The full density return uses the C,B / L,A / D chart with
separate reference slots. An integer matrix identity on the Bell-supported
subspace supplies the virtual C,L word before tracing any register.
-/

noncomputable section

open scoped BigOperators Matrix Kronecker
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Evaporation.CanonicalPreparation
open SixBirdsBH.Evaporation.OriginalCircuitReturn (productSource schedule_entropy_packed)
open SixBirdsBH.Prediction

namespace SixBirdsBH.AllSixFinite

def wC : Fin 5 := 0
def wL : Fin 5 := 1
def wD : Fin 5 := 2
def wB : Fin 5 := 3
def wA : Fin 5 := 4

def D : Finset (Fin 5) := {wD}
def F : Finset (Fin 5) := {wL, wA}
def Z : Finset (Fin 5) := {wC, wB}

def order : Fin 5 ≃ Fin 5 := Equiv.refl _

def initialWord : List (CliffordGate (Fin 5)) :=
  [.single .h wC, .cx wC wB (by decide), .single .h wL, .cx wL wA (by decide), .single .h wD]

def secondWord : List (CliffordGate (Fin 5)) :=
  [.cx wB wL (by decide), .single .h wB]

def lateWord : List (CliffordGate (Fin 5)) :=
  [.single .h wA, .single .s wA]

def chronologicalWord (t : Fin 5) : List (CliffordGate (Fin 5)) :=
  ![initialWord, secondWord, [], lateWord, []] t

/-- Each constructor addresses the live hole of its own step. -/
def allSixSchedule : LegalSchedule order where
  word t :=
    let c : Hole order 0 := ⟨wC, by decide⟩
    let l : Hole order 0 := ⟨wL, by decide⟩
    let d : Hole order 0 := ⟨wD, by decide⟩
    let b : Hole order 0 := ⟨wB, by decide⟩
    let a : Hole order 0 := ⟨wA, by decide⟩
    let b' : Hole order 1 := ⟨wB, by decide⟩
    let l' : Hole order 1 := ⟨wL, by decide⟩
    let a' : Hole order 3 := ⟨wA, by decide⟩
    Fin.cases [.single .h c, .cx c b (by decide), .single .h l,
      .cx l a (by decide), .single .h d]
      (Fin.cases [.cx b' l' (by decide), .single .h b']
        (Fin.cases [] (Fin.cases [.single .h a', .single .s a'] (fun _ => [])))) t

theorem compiledStep_eq (t : Fin 5) :
    allSixSchedule.compiledStep t = chronologicalWord t := by
  fin_cases t <;> rfl

theorem chronologicalWord_legal (t : Fin 5) (g : CliffordGate (Fin 5))
    (hg : g ∈ chronologicalWord t) (q : Fin 5) (hq : q ∈ g.support) :
    t.val ≤ q.val :=
  allSixSchedule.compiledStep_legal t g (compiledStep_eq t ▸ hg) q hq

theorem compiled_eq (t : Fin 6) :
    allSixSchedule.compiled t.val =
      ![[], initialWord, initialWord ++ secondWord, initialWord ++ secondWord,
         initialWord ++ secondWord ++ lateWord, initialWord ++ secondWord ++ lateWord] t := by
  fin_cases t <;> rfl

abbrev FormationFlag := Bool × Bool

def diaryFlags (d : Bool) : Fin 1 → Bool := fun _ => d
def formationFlags (f : FormationFlag) : Fin 2 → Bool := ![f.1, f.2]

abbrev Physical := ClassicalWires (Fin 1) (Fin 2) (Fin 2)

/-- The original canonical D,F,Z convention is moved to C,L,D,B,A. -/
def placement : Fin 5 ≃ Fin 5 where
  toFun := ![wD, wL, wA, wC, wB]
  invFun := ![3, 1, 0, 4, 2]
  left_inv q := by fin_cases q <;> rfl
  right_inv q := by fin_cases q <;> rfl

def sourceOrder : Physical ≃ Fin 5 := (physicalChart 5 1 2 (by decide)).trans placement

theorem sourceOrder_wires :
    sourceOrder (.inl 0) = wD ∧
    sourceOrder (.inr (.inl 0)) = wL ∧ sourceOrder (.inr (.inl 1)) = wA ∧
    sourceOrder (.inr (.inr 0)) = wC ∧ sourceOrder (.inr (.inr 1)) = wB := by decide

private def placementWith (e : ℕ) : Fin (5+e) ≃ Fin (5+e) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr placement (Equiv.refl (Fin e))).trans finSumFinEquiv)

private def placeWord (e : ℕ) (prep : List (CliffordGate (Fin (5+e)))) :=
  prep.map (CliffordGate.map (placementWith e).toEmbedding)

private def classicalPrep (d : Bool) (f : FormationFlag) :=
  placeWord 0 (numericClassical 5 1 2 (by decide) (diaryFlags d) (formationFlags f))

private def quantumPrep (f : FormationFlag) :=
  placeWord 1 (numericQuantum 5 1 2 (by decide) (formationFlags f))

private def classicalPurifiedPrep (d : Bool) :=
  placeWord 2 (numericClassicalPurified 5 1 2 (by decide) (diaryFlags d))

private def quantumPurifiedPrep :=
  placeWord 3 (numericQuantumPurified 5 1 2 (by decide))

def classicalInput (d : Bool) (f : FormationFlag) : Density (Basis (Fin 5) × Basis (Fin 0)) :=
  productSource (e:=0) rfl (circuitZeroDensity (classicalPrep d f))

def quantumInput (f : FormationFlag) : Density (Basis (Fin 5) × Basis (Fin 1)) :=
  productSource (e:=1) rfl (circuitZeroDensity (quantumPrep f))

def classicalPurifiedInput (d : Bool) : Density (Basis (Fin 5) × Basis (Fin 2)) :=
  productSource (e:=2) rfl (circuitZeroDensity (classicalPurifiedPrep d))

/-- The environment is ordered Ref, then the two formation purifier wires. -/
def quantumPurifiedInput : Density (Basis (Fin 5) × Basis (Fin 3)) :=
  productSource (e:=3) rfl (circuitZeroDensity quantumPurifiedPrep)

def classicalState (d : Bool) (f : FormationFlag) (t : Fin 6) :
    Density (Basis (Fin 5) × Basis (Fin 0)) :=
  allSixSchedule.state (classicalInput d f) t.val

def quantumState (f : FormationFlag) (t : Fin 6) :
    Density (Basis (Fin 5) × Basis (Fin 1)) :=
  allSixSchedule.state (quantumInput f) t.val

def classicalPurifiedState (d : Bool) (t : Fin 6) :
    Density (Basis (Fin 5) × Basis (Fin 2)) :=
  allSixSchedule.state (classicalPurifiedInput d) t.val

def quantumPurifiedState (t : Fin 6) : Density (Basis (Fin 5) × Basis (Fin 3)) :=
  allSixSchedule.state quantumPurifiedInput t.val

set_option maxRecDepth 8192 in
theorem classical_entropy (d : Bool) (f : FormationFlag) (t : Fin 6) :
    allSixSchedule.entropy (classicalInput d f) t.val = (![0,1,2,2,1,0] t : ℕ) := by
  rw [classicalInput, schedule_entropy_packed]
  norm_cast
  rcases f with ⟨u,v⟩
  cases d <;> cases u <;> cases v <;> fin_cases t <;> decide

set_option maxRecDepth 8192 in
theorem quantum_entropy (f : FormationFlag) (t : Fin 6) :
    allSixSchedule.entropy (quantumInput f) t.val = (![0,1,2,3,2,1] t : ℕ) := by
  rw [quantumInput, schedule_entropy_packed]
  norm_cast
  rcases f with ⟨u,v⟩
  cases u <;> cases v <;> fin_cases t <;> decide

set_option maxRecDepth 8192 in
theorem classical_purified_entropy (d : Bool) (t : Fin 6) :
    allSixSchedule.entropy (classicalPurifiedInput d) t.val = (![0,1,2,2,1,2] t : ℕ) := by
  rw [classicalPurifiedInput, schedule_entropy_packed]
  norm_cast
  cases d <;> fin_cases t <;> decide

set_option maxRecDepth 8192 in
theorem quantum_purified_entropy (t : Fin 6) :
    allSixSchedule.entropy quantumPurifiedInput t.val = (![0,1,2,3,2,3] t : ℕ) := by
  rw [quantumPurifiedInput, schedule_entropy_packed]
  norm_cast
  fin_cases t <;> decide

theorem classical_tropical (d : Bool) (f : FormationFlag) (t : Fin 6) :
    allSixSchedule.entropy (classicalInput d f) t.val = (min t.val (5-t.val) : ℕ) := by
  rw [classical_entropy]
  fin_cases t <;> norm_num

theorem quantum_tropical (f : FormationFlag) (t : Fin 6) :
    allSixSchedule.entropy (quantumInput f) t.val = (min t.val (5-t.val+1) : ℕ) := by
  rw [quantum_entropy]
  fin_cases t <;> norm_num

/-- The basis of the environment stays fixed under physical placement. -/
def placedBasis (E : Type) :
    (Basis Physical × Basis E) ≃ (Basis (Fin 5) × Basis E) :=
  Equiv.prodCongr (wireBasisEquiv sourceOrder) (Equiv.refl _)

private theorem placed_prep (e : ℕ) (prep : List (CliffordGate (Fin (5+e)))) :
    productSource (e:=e) rfl (circuitZeroDensity (placeWord e prep)) =
      (productSource (e:=e) rfl (circuitZeroDensity prep)).reindex
        (Equiv.prodCongr (wireBasisEquiv placement) (Equiv.refl _)) := by
  rw [placeWord, circuitZeroDensity_map]
  unfold productSource
  simp only [density_reindex_trans]
  congr 1
  apply Equiv.ext
  intro x
  apply Prod.ext <;> funext q
  · fin_cases q <;> rfl
  · change x (finSumFinEquiv ((Equiv.sumCongr placement (Equiv.refl (Fin e))).symm
      (finSumFinEquiv.symm (finSumFinEquiv (.inr q))))) = x (finSumFinEquiv (.inr q))
    simp

theorem classical_input_placement (d : Bool) (f : FormationFlag) :
    classicalInput d f =
      (classicalScheduleInitial (Z:=Fin 2) (diaryFlags d) (formationFlags f)).reindex
        (placedBasis (Fin 0)) := by
  rw [classicalInput, classicalPrep, placed_prep, numericClassical_density]
  rw [classicalScheduleInitial, classicalConditioned, basisState_tensor]
  -- Use the original computational basis before regrouping with the empty reference.
  simp only [productSource, basisState_reindex]
  congr 1
  apply Prod.ext
  · funext q
    fin_cases q <;> rfl
  · funext q
    exact Fin.elim0 q

theorem quantum_input_placement (f : FormationFlag) :
    quantumInput f =
      (quantumScheduleInitial (D:=Fin 1) (Z:=Fin 2) (formationFlags f)).reindex
        (placedBasis (Fin 1)) := by
  rw [quantumInput, quantumPrep, placed_prep, numericQuantum_density]
  simp only [productSource, quantumScheduleInitial, density_reindex_trans]
  congr 1
  apply Equiv.ext
  intro x
  apply Prod.ext <;> funext q <;> fin_cases q <;> rfl

theorem classical_purified_input_placement (d : Bool) :
    classicalPurifiedInput d =
      (classicalFormationPurified (F:=Fin 2) (Z:=Fin 2) (diaryFlags d)).reindex
        (placedBasis (Fin 2)) := by
  rw [classicalPurifiedInput, classicalPurifiedPrep, placed_prep, numericClassicalPurified_density]
  simp only [productSource, density_reindex_trans]
  congr 1
  apply Equiv.ext
  intro x
  apply Prod.ext <;> funext q <;> fin_cases q <;> rfl

/-- Environment regrouping keeps the diary reference on the first wire. -/
def refFormation : Basis (Fin 3) ≃ (Basis (Fin 1) × Basis (Fin 2)) :=
  (wireBasisEquiv (finSumFinEquiv : (Fin 1 ⊕ Fin 2) ≃ Fin 3)).symm.trans (sumBasisEquiv _ _)

/-- Return to the original quantum wire chart with its separate formation purifier. -/
def quantumPurifiedPlacement :
    (Basis (QuantumWires (Fin 1) (Fin 2) (Fin 2)) × Basis (Fin 2)) ≃
      (Basis (Fin 5) × Basis (Fin 3)) :=
  ((Equiv.prodCongr quantumPhysicalReferenceEquiv (Equiv.refl _)).trans
    ((Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans
      (Equiv.prodAssoc _ _ _))).trans
    (Equiv.prodCongr (wireBasisEquiv sourceOrder) refFormation.symm)

theorem quantum_purified_input_placement :
    quantumPurifiedInput =
      (quantumFormationPurified (D:=Fin 1) (F:=Fin 2) (Z:=Fin 2)).reindex quantumPurifiedPlacement := by
  rw [quantumPurifiedInput, quantumPurifiedPrep, placed_prep, numericQuantumPurified_density]
  simp only [productSource, density_reindex_trans]
  congr 1
  apply Equiv.ext
  intro x
  apply Prod.ext <;> funext q <;> fin_cases q <;> rfl

/-- Original D,F,Z registers read from the actual physical basis. -/
def registers : Basis (Fin 5) ≃ (Basis (Fin 1) × (Basis (Fin 2) × Basis (Fin 2))) :=
  (wireBasisEquiv sourceOrder).symm.trans physicalSeedEquiv

abbrev PairBasis := Basis (Fin 2)
abbrev DiaryBasis := Basis (Fin 1)

/-- The physical coordinates of this chart are CB, LA, D. Environment slots are supplied
separately so the same chart also represents arbitrary diary operators. -/
def blockChart {E R T : Type} (e : Basis E ≃ R × T) :
    (Basis (Fin 5) × Basis E) ≃ (PairBasis × ((PairBasis × T) × (DiaryBasis × R))) where
  toFun p := ((registers p.1).2.2, (((registers p.1).2.1, (e p.2).2),
    ((registers p.1).1, (e p.2).1)))
  invFun p := (registers.symm (p.2.2.1, (p.2.1.1, p.1)), e.symm (p.2.2.2, p.2.1.2))
  left_inv p := by simp
  right_inv p := by simp

def classicalEnvironment : Basis (Fin 0) ≃ PUnit × PUnit where
  toFun _ := (PUnit.unit, PUnit.unit)
  invFun _ := Fin.elim0
  left_inv x := by funext q; exact Fin.elim0 q
  right_inv x := by rcases x with ⟨⟨⟩,⟨⟩⟩; rfl
def quantumEnvironment : Basis (Fin 1) ≃ DiaryBasis × PUnit := (Equiv.prodPUnit _).symm
def classicalPurifiedEnvironment : Basis (Fin 2) ≃ PUnit × PairBasis := (Equiv.punitProd _).symm

def noReference {I : Type} [Fintype I] (ρ : Density I) : Density (I × PUnit) :=
  ρ.reindex (Equiv.prodPUnit _).symm

def diaryInput (d : Bool) : Density DiaryBasis := basisState (flagWord (diaryFlags d))
def formationInput (f : FormationFlag) : Density PairBasis := basisState (flagWord (formationFlags f))

def blankInput : Density PairBasis := basisState (zeroWord (Fin 2))

private theorem placed_block_inverse {E R T : Type} (e : Basis E ≃ R × T)
    (x : PairBasis × ((PairBasis × T) × (DiaryBasis × R))) :
    (placedBasis E).symm ((blockChart e).symm x) =
      (physicalSeedEquiv.symm (x.2.2.1, (x.2.1.1,x.1)), e.symm (x.2.2.2,x.2.1.2)) := by
  change ((wireBasisEquiv sourceOrder).symm
    ((wireBasisEquiv sourceOrder) (physicalSeedEquiv.symm _)), _) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem classical_input_blocks (d : Bool) (f : FormationFlag) :
    (classicalInput d f).reindex (blockChart classicalEnvironment) =
      blankInput.tensor ((noReference (formationInput f)).tensor (noReference (diaryInput d))) := by
  rw [classical_input_placement, classicalScheduleInitial, classicalConditioned,
    basisState_tensor, density_reindex_trans, basisState_reindex]
  simp only [noReference, formationInput, diaryInput, blankInput, basisState_reindex, basisState_tensor]
  congr 1
  apply ((placedBasis (Fin 0)).trans (blockChart classicalEnvironment)).symm.injective
  rw [Equiv.symm_apply_apply]
  rw [show ((placedBasis (Fin 0)).trans (blockChart classicalEnvironment)).symm =
      (blockChart classicalEnvironment).symm.trans (placedBasis (Fin 0)).symm from rfl]
  rw [Equiv.trans_apply, placed_block_inverse]
  apply Prod.ext
  · funext q; rcases q with q | (q | q) <;> rfl
  · funext q; exact Fin.elim0 q

theorem quantum_input_blocks (f : FormationFlag) :
    (quantumInput f).reindex (blockChart quantumEnvironment) =
      blankInput.tensor ((noReference (formationInput f)).tensor (bellDensity DiaryBasis)) := by
  rw [quantum_input_placement, quantumScheduleInitial, ← quantumConditioned_formation_basis]
  apply density_ext
  ext x y
  simp only [Density.reindex, Matrix.submatrix_apply, placed_block_inverse]
  change ((bellDensity DiaryBasis).matrix x.2.2 y.2.2 * blankInput.matrix x.1 y.1) *
        (formationInput f).matrix x.2.1.1 y.2.1.1 =
      blankInput.matrix x.1 y.1 * ((formationInput f).matrix x.2.1.1 y.2.1.1 *
        (bellDensity DiaryBasis).matrix x.2.2 y.2.2)
  ring

theorem classical_purified_input_blocks (d : Bool) :
    (classicalPurifiedInput d).reindex (blockChart classicalPurifiedEnvironment) =
      blankInput.tensor ((bellDensity PairBasis).tensor (noReference (diaryInput d))) := by
  rw [classical_purified_input_placement]
  apply density_ext
  ext x y
  simp only [Density.reindex, Matrix.submatrix_apply, placed_block_inverse,
    classicalFormationPurified, formationPurified, ← basisState_tensor]
  change ((diaryInput d).matrix x.2.2.1 y.2.2.1 * blankInput.matrix x.1 y.1) *
        (bellDensity PairBasis).matrix x.2.1 y.2.1 =
      blankInput.matrix x.1 y.1 * ((bellDensity PairBasis).matrix x.2.1 y.2.1 *
        (diaryInput d).matrix x.2.2.1 y.2.2.1)
  ring

theorem quantum_purified_input_blocks :
    quantumPurifiedInput.reindex (blockChart refFormation) =
      blankInput.tensor ((bellDensity PairBasis).tensor (bellDensity DiaryBasis)) := by
  rw [quantum_purified_input_placement]
  apply density_ext
  ext x y
  let eq := quantumPhysicalReferenceEquiv (D:=Fin 1) (F:=Fin 2) (Z:=Fin 2)
  have hc (z : PairBasis × ((PairBasis × PairBasis) × (DiaryBasis × DiaryBasis))) :
      quantumPurifiedPlacement.symm ((blockChart refFormation).symm z) =
        (eq.symm (z.2.2.2, physicalSeedEquiv.symm (z.2.2.1,(z.2.1.1,z.1))), z.2.1.2) := by
    change (eq.symm ((refFormation (refFormation.symm (z.2.2.2,z.2.1.2))).1,
      (wireBasisEquiv sourceOrder).symm
        ((wireBasisEquiv sourceOrder) (physicalSeedEquiv.symm _))),
      (refFormation (refFormation.symm (z.2.2.2,z.2.1.2))).2) = _
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  simp only [Density.reindex, Matrix.submatrix_apply, hc]
  change ((bellDensity DiaryBasis).matrix x.2.2 y.2.2 * blankInput.matrix x.1 y.1) *
        (bellDensity PairBasis).matrix x.2.1 y.2.1 =
      blankInput.matrix x.1 y.1 * ((bellDensity PairBasis).matrix x.2.1 y.2.1 *
        (bellDensity DiaryBasis).matrix x.2.2 y.2.2)
  ring

private def sourceHole (t : ℕ) : Hole order t ≃ Hole sourceOrder t where
  toFun p := ⟨sourceOrder.symm p.val, by simpa [order] using p.property⟩
  invFun p := ⟨sourceOrder p.val, p.property⟩
  left_inv p := by simp
  right_inv p := by simp

/-- The same circuit on the input-kernel's native D/F/Z wire type. -/
def sourceSchedule : LegalSchedule sourceOrder where
  word t := (allSixSchedule.word t).map (CliffordGate.map (sourceHole t.val).toEmbedding)

theorem source_compiled (t : ℕ) :
    sourceSchedule.compiled t =
      (allSixSchedule.compiled t).map (CliffordGate.map sourceOrder.symm.toEmbedding) := by
  have hstep (i : Fin 5) : sourceSchedule.compiledStep i =
      (allSixSchedule.compiledStep i).map (CliffordGate.map sourceOrder.symm.toEmbedding) := by
    simp only [LegalSchedule.compiledStep, sourceSchedule, List.map_map]
    congr 1
    funext g
    cases g <;> rfl
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [LegalSchedule.compiled]
    split <;> simp only [ih, hstep, List.map_append]

theorem source_state_transport {E : Type} [Fintype E] [DecidableEq E]
    (ρ : Density (Basis Physical × Basis E)) (t : ℕ) :
    (sourceSchedule.state ρ t).reindex (placedBasis E) =
      allSixSchedule.state (ρ.reindex (placedBasis E)) t := by
  rw [LegalSchedule.state, density_reindex_encode, LegalSchedule.state]
  apply density_ext
  have hU : relocate (wireBasisEquiv sourceOrder) (sourceSchedule.cumulative t) =
      allSixSchedule.cumulative t := by
    rw [← LegalSchedule.compiled_matrix, source_compiled, cliffordWord_map_equiv]
    rw [show wireBasisEquiv sourceOrder.symm = (wireBasisEquiv sourceOrder).symm from rfl,
      relocate_inverse, LegalSchedule.compiled_matrix]
  have h' : relocate (placedBasis E) (sourceSchedule.cumulative t ⊗ₖ (1 : CMatrix (Basis E) _)) =
      relocate (wireBasisEquiv sourceOrder) (sourceSchedule.cumulative t) ⊗ₖ
        (1 : CMatrix (Basis E) _) := rfl
  change relocate (placedBasis E) _ * _ * (relocate (placedBasis E) _)ᴴ = _
  rw [h',hU]
  rfl

private def sourceRadiation (t : ℕ) : Radiation sourceOrder t ≃ Radiation order t where
  toFun p := ⟨sourceOrder p.val, p.property⟩
  invFun p := ⟨sourceOrder.symm p.val, by simpa [order] using p.property⟩
  left_inv p := by simp
  right_inv p := by simp

theorem source_entropy_transport {E : Type} [Fintype E] [DecidableEq E]
    (ρ : Density (Basis Physical × Basis E)) (t : ℕ) :
    sourceSchedule.entropy ρ t = allSixSchedule.entropy (ρ.reindex (placedBasis E)) t := by
  let c := min t 5
  let e := Equiv.prodCongr (wireBasisEquiv (sourceRadiation c))
    (Equiv.prodCongr (wireBasisEquiv (sourceHole c).symm) (Equiv.refl (Basis E)))
  have hchart : (LegalSchedule.chart (E:=E) sourceOrder c).trans e =
      (placedBasis E).trans (LegalSchedule.chart order c) := by
    apply Equiv.ext
    intro x
    rfl
  have hcut : (sourceSchedule.atCut ρ c).reindex e =
      allSixSchedule.atCut (ρ.reindex (placedBasis E)) c := by
    unfold LegalSchedule.atCut
    rw [density_reindex_trans, hchart, ← density_reindex_trans, source_state_transport]
  change renyiTwoBits (sourceSchedule.atCut ρ c).marginalRight =
    renyiTwoBits (allSixSchedule.atCut (ρ.reindex (placedBasis E)) c).marginalRight
  dsimp only [e] at hcut
  rw [← hcut, density_marginal_reindex_prod, renyiTwoBits_reindex]

def classicalSource (x : Bool × FormationFlag) :
    Density (Basis Physical × Basis (Fin 0)) :=
  classicalScheduleInitial (diaryFlags x.1) (formationFlags x.2)

def quantumSource (f : FormationFlag) : Density (Basis Physical × Basis (Fin 1)) :=
  quantumScheduleInitial (formationFlags f)

theorem classical_source_tropical (x : Bool × FormationFlag) (t : Fin 6) :
    sourceSchedule.entropy (classicalSource x) t.val = (min t.val (5-t.val+0) : ℕ) := by
  rw [source_entropy_transport]
  rw [classicalSource, ← classical_input_placement, classical_tropical, Nat.add_zero]

theorem quantum_source_tropical (f : FormationFlag) (t : Fin 6) :
    sourceSchedule.entropy (quantumSource f) t.val = (min t.val (5-t.val+1) : ℕ) := by
  rw [source_entropy_transport, quantumSource, ← quantum_input_placement, quantum_tropical]

/-- Spectator wires are C,L,B,A, followed by the separate diary register. -/
def wireBlocks : (Fin 4 ⊕ Fin 1) ≃ Fin 5 where
  toFun := Sum.elim ![wC,wL,wB,wA] (fun _ => wD)
  invFun := ![.inl 0,.inl 1,.inr 0,.inl 2,.inl 3]
  left_inv x := by rcases x with x | x <;> fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

def spectatorInitial : List (CliffordGate (Fin 4)) :=
  [.single .h 0, .cx 0 2 (by decide), .single .h 1, .cx 1 3 (by decide)]

def spectatorSecond : List (CliffordGate (Fin 4)) :=
  [.cx 2 1 (by decide), .single .h 2]

def spectatorLate : List (CliffordGate (Fin 4)) :=
  [.single .h 3, .single .s 3]

/-- The transpose trick acts on C and L in the already emitted radiation. -/
def virtualWord : List (CliffordGate (Fin 4)) :=
  [.single .h 0, .cx 0 1 (by decide)]

def spectatorPrefix (t : Fin 6) : List (CliffordGate (Fin 4)) :=
  ![[], spectatorInitial, spectatorInitial ++ spectatorSecond,
     spectatorInitial ++ spectatorSecond, spectatorInitial ++ spectatorSecond ++ spectatorLate,
     spectatorInitial ++ spectatorSecond ++ spectatorLate] t

def diaryOperator (t : Fin 6) : CMatrix DiaryBasis DiaryBasis :=
  cliffordCircuitMatrix (if t.val = 0 then [] else [.single .h (0 : Fin 1)])

theorem diaryOperator_isometry (t : Fin 6) : IsEncoding (diaryOperator t) :=
  (cliffordCircuit_isClifford _).1

private def specLift (w : List (CliffordGate (Fin 4))) : List (CliffordGate (Fin 4 ⊕ Fin 1)) :=
  w.map (CliffordGate.map Function.Embedding.inl)

private def diaryLift : List (CliffordGate (Fin 4 ⊕ Fin 1)) :=
  ([.single .h (0 : Fin 1)] : List (CliffordGate (Fin 1))).map
    (CliffordGate.map Function.Embedding.inr)

private def stepBlocks (t : Fin 5) : List (CliffordGate (Fin 4 ⊕ Fin 1)) :=
  ![specLift spectatorInitial ++ diaryLift, specLift spectatorSecond, [],
    specLift spectatorLate, []] t

private theorem stepBlocks_eq (t : Fin 5) :
    allSixSchedule.compiledStep t = (stepBlocks t).map (CliffordGate.map wireBlocks.toEmbedding) := by
  fin_cases t <;> rfl

private theorem stepBlocks_matrix (t : Fin 5) :
    relocate (wireBasisEquiv wireBlocks).symm (allSixSchedule.stepPhysical t) =
      cliffordCircuitMatrix (stepBlocks t) := by
  rw [← LegalSchedule.compiledStep_matrix, stepBlocks_eq, cliffordWord_map_equiv, relocate_symm]

set_option maxHeartbeats 1500000 in
theorem cumulative_blocks (t : Fin 6) :
    relocate (wireBasisEquiv wireBlocks).symm (allSixSchedule.cumulative t.val) =
      tensorOnSum (cliffordCircuitMatrix (spectatorPrefix t)) (diaryOperator t) := by
  have spec (w : List (CliffordGate (Fin 4))) :
      cliffordCircuitMatrix (specLift w) = tensorOnSum (cliffordCircuitMatrix w)
        (1 : CMatrix DiaryBasis DiaryBasis) := cliffordWord_map_inl _
  have diary : cliffordCircuitMatrix diaryLift =
      tensorOnSum (1 : CMatrix (Basis (Fin 4)) _) (diaryOperator 1) := cliffordWord_map_inr _
  have h0 : relocate (wireBasisEquiv wireBlocks).symm (allSixSchedule.stepPhysical ⟨0, by decide⟩) =
      tensorOnSum (cliffordCircuitMatrix spectatorInitial) (diaryOperator 1) := by
    rw [stepBlocks_matrix]
    change cliffordCircuitMatrix (specLift spectatorInitial ++ diaryLift) = _
    rw [cliffordCircuit_append, spec, diary, ← tensorOnSum_mul, Matrix.mul_one, Matrix.one_mul]
  have h1 : relocate (wireBasisEquiv wireBlocks).symm (allSixSchedule.stepPhysical ⟨1, by decide⟩) =
      tensorOnSum (cliffordCircuitMatrix spectatorSecond) (1 : CMatrix DiaryBasis DiaryBasis) :=
    (stepBlocks_matrix 1).trans (spec spectatorSecond)
  have h2 : relocate (wireBasisEquiv wireBlocks).symm (allSixSchedule.stepPhysical ⟨2, by decide⟩) = 1 :=
    stepBlocks_matrix 2
  have h3 : relocate (wireBasisEquiv wireBlocks).symm (allSixSchedule.stepPhysical ⟨3, by decide⟩) =
      tensorOnSum (cliffordCircuitMatrix spectatorLate) (1 : CMatrix DiaryBasis DiaryBasis) :=
    (stepBlocks_matrix 3).trans (spec spectatorLate)
  have h4 : relocate (wireBasisEquiv wireBlocks).symm (allSixSchedule.stepPhysical ⟨4, by decide⟩) = 1 :=
    stepBlocks_matrix 4
  fin_cases t
  · change relocate (wireBasisEquiv wireBlocks).symm 1 =
      tensorOnSum (1 : CMatrix (Basis (Fin 4)) _) (1 : CMatrix DiaryBasis DiaryBasis)
    simp [tensorOnSum, relocate_one]
  all_goals
    simp only [LegalSchedule.cumulative, relocate_mul,
      show 0 < 5 by decide, show 1 < 5 by decide, show 2 < 5 by decide,
      show 3 < 5 by decide, show 4 < 5 by decide, dif_pos,
      h0,h1,h2,h3,h4, Matrix.mul_one, Matrix.one_mul, ← tensorOnSum_mul]
  all_goals
    try simp only [← cliffordCircuit_append]
    rfl

/-- The first coordinate order of the four-wire spectator is CB, then LA. -/
def spectatorPairs : Basis (Fin 4) ≃ (PairBasis × PairBasis) where
  toFun x := (fun q => x (![0,2] q), fun q => x (![1,3] q))
  invFun x := ![x.1 0,x.2 0,x.1 1,x.2 1]
  left_inv x := by funext q; fin_cases q <;> rfl
  right_inv x := by apply Prod.ext <;> funext q <;> fin_cases q <;> rfl

def spectatorOperator (t : Fin 6) : CMatrix (PairBasis × PairBasis) (PairBasis × PairBasis) :=
  relocate spectatorPairs (cliffordCircuitMatrix (spectatorPrefix t))

def spectatorChart {E R T : Type} (e : Basis E ≃ R × T) :
    (Basis (Fin 5) × Basis E) ≃ (((PairBasis × PairBasis) × T) × (DiaryBasis × R)) :=
  (blockChart e).trans
    { toFun := fun p => (((p.1,p.2.1.1),p.2.1.2),p.2.2)
      invFun := fun p => (p.1.1.1,((p.1.1.2,p.1.2),p.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem spectator_matrix {E R T : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] (e : Basis E ≃ R × T) (t : Fin 6) :
    relocate (spectatorChart e) (allSixSchedule.cumulative t.val ⊗ₖ (1 : CMatrix (Basis E) _)) =
      (spectatorOperator t ⊗ₖ (1 : CMatrix T T)) ⊗ₖ (diaryOperator t ⊗ₖ (1 : CMatrix R R)) := by
  ext ⟨⟨⟨a,b⟩,s⟩,⟨d,r⟩⟩ ⟨⟨⟨a',b'⟩,s'⟩,⟨d',r'⟩⟩
  have h := congrArg (fun M => M ((sumBasisEquiv (Fin 4) (Fin 1)).symm
    (spectatorPairs.symm (a,b),d)) ((sumBasisEquiv (Fin 4) (Fin 1)).symm
    (spectatorPairs.symm (a',b'),d'))) (cumulative_blocks t)
  have hc (x y : PairBasis) (z : DiaryBasis) :
      wireBasisEquiv wireBlocks ((sumBasisEquiv (Fin 4) (Fin 1)).symm
        (spectatorPairs.symm (x,y),z)) = registers.symm (z,(y,x)) := by
    funext q
    fin_cases q <;> rfl
  simp only [relocate, Matrix.submatrix_apply, Equiv.symm_symm, tensorOnSum, hc] at h
  change allSixSchedule.cumulative t.val (registers.symm (d,(b,a)))
    (registers.symm (d',(b',a'))) * (1 : CMatrix (Basis E) _) (e.symm (r,s)) (e.symm (r',s')) =
      (spectatorOperator t (a,b) (a',b') * (1 : CMatrix T T) s s') *
        (diaryOperator t d d' * (1 : CMatrix R R) r r')
  rw [h]
  simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hr : r = r' <;> by_cases hs : s = s' <;> simp [hr, hs, spectatorOperator, relocate]

abbrev SpectatorBasis := PairBasis × PairBasis

private def regroupBlocks (R T : Type) :
    (PairBasis × ((PairBasis × T) × (DiaryBasis × R))) ≃
      ((SpectatorBasis × T) × (DiaryBasis × R)) where
  toFun p := (((p.1,p.2.1.1),p.2.1.2),p.2.2)
  invFun p := (p.1.1.1,((p.1.1.2,p.1.2),p.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem spectatorChart_eq {E R T : Type} (e : Basis E ≃ R × T) :
    spectatorChart e = (blockChart e).trans (regroupBlocks R T) := rfl

private def spectatorSeed {T : Type} [Fintype T] (ρ : Density (PairBasis × T)) :
    Density (SpectatorBasis × T) :=
  (blankInput.tensor ρ).reindex (Equiv.prodAssoc PairBasis PairBasis T).symm

def spectatorEvolution {T : Type} [Fintype T] [DecidableEq T]
    (ρ : Density (PairBasis × T)) (t : Fin 6) : Density (SpectatorBasis × T) :=
  (spectatorSeed ρ).encode (spectatorOperator t ⊗ₖ (1 : CMatrix T T))
    (local_product_isometry _ _
      (relocate_isometry _ _ (cliffordCircuit_isClifford (spectatorPrefix t)).1) (by simp [IsEncoding]))

def diaryEvolution {R : Type} [Fintype R] [DecidableEq R]
    (ρ : Density (DiaryBasis × R)) (t : Fin 6) : Density (DiaryBasis × R) :=
  ρ.encode (diaryOperator t ⊗ₖ (1 : CMatrix R R))
    (local_product_isometry _ _ (diaryOperator_isometry t) (by simp [IsEncoding]))

private theorem tensor_state {E R T : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
    (e : Basis E ≃ R × T) (ρ : Density (Basis (Fin 5) × Basis E))
    (F₀ : Density (PairBasis × T)) (D₀ : Density (DiaryBasis × R))
    (h : ρ.reindex (blockChart e) = blankInput.tensor (F₀.tensor D₀)) (t : Fin 6) :
    (allSixSchedule.state ρ t.val).reindex (spectatorChart e) =
      (spectatorEvolution F₀ t).tensor (diaryEvolution D₀ t) := by
  have hseed : ρ.reindex (spectatorChart e) = (spectatorSeed F₀).tensor D₀ := by
    rw [spectatorChart_eq, ← density_reindex_trans, h]
    apply density_ext
    ext x y
    change blankInput.matrix x.1.1.1 y.1.1.1 * (F₀.matrix (x.1.1.2,x.1.2) (y.1.1.2,y.1.2) *
      D₀.matrix x.2 y.2) = (blankInput.matrix x.1.1.1 y.1.1.1 *
      F₀.matrix (x.1.1.2,x.1.2) (y.1.1.2,y.1.2)) * D₀.matrix x.2 y.2
    exact (mul_assoc _ _ _).symm
  rw [LegalSchedule.state, density_reindex_encode]
  apply density_ext
  change relocate (spectatorChart e) _ * _ * (relocate (spectatorChart e) _)ᴴ = _
  rw [spectator_matrix, hseed, Matrix.conjTranspose_kronecker]
  change _ * ((spectatorSeed F₀).matrix ⊗ₖ D₀.matrix) * _ = _
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rfl

theorem classical_state_blocks (d : Bool) (f : FormationFlag) (t : Fin 6) :
    (classicalState d f t).reindex (spectatorChart classicalEnvironment) =
      (spectatorEvolution (noReference (formationInput f)) t).tensor
        (diaryEvolution (noReference (diaryInput d)) t) :=
  tensor_state _ _ _ _ (classical_input_blocks d f) t

theorem quantum_state_blocks (f : FormationFlag) (t : Fin 6) :
    (quantumState f t).reindex (spectatorChart quantumEnvironment) =
      (spectatorEvolution (noReference (formationInput f)) t).tensor
        (diaryEvolution (bellDensity DiaryBasis) t) :=
  tensor_state _ _ _ _ (quantum_input_blocks f) t

theorem classical_purified_state_blocks (d : Bool) (t : Fin 6) :
    (classicalPurifiedState d t).reindex (spectatorChart classicalPurifiedEnvironment) =
      (spectatorEvolution (bellDensity PairBasis) t).tensor
        (diaryEvolution (noReference (diaryInput d)) t) :=
  tensor_state _ _ _ _ (classical_purified_input_blocks d) t

theorem quantum_purified_state_blocks (t : Fin 6) :
    (quantumPurifiedState t).reindex (spectatorChart refFormation) =
      (spectatorEvolution (bellDensity PairBasis) t).tensor
        (diaryEvolution (bellDensity DiaryBasis) t) :=
  tensor_state _ _ _ _ quantum_purified_input_blocks t

def formationFlagEquiv : FormationFlag ≃ PairBasis where
  toFun f := flagWord (formationFlags f)
  invFun x := (decide (x 0 = 1), decide (x 1 = 1))
  left_inv f := by rcases f with ⟨a,b⟩; cases a <;> cases b <;> rfl
  right_inv x := by
    funext q
    have bit (b : Qubit) : (if decide (b = 1) then 1 else 0) = b := by
      fin_cases b <;> rfl
    fin_cases q
    · change (if decide (x 0 = 1) then 1 else 0) = x 0
      exact bit _
    · change (if decide (x 1 = 1) then 1 else 0) = x 1
      exact bit _

private theorem card_pairBasis : Fintype.card PairBasis = 4 := by decide

private theorem spectatorSeed_trace {T : Type} [Fintype T] [DecidableEq T]
    (F₀ : Density (PairBasis × T)) :
    (spectatorSeed F₀).marginalRight = blankInput.tensor F₀.marginalRight := by
  apply density_ext
  ext x y
  change (∑ e : T, blankInput.matrix x.1 y.1 * F₀.matrix (x.2,e) (y.2,e)) = _
  rw [← Finset.mul_sum]
  rfl

private theorem spectator_trace {T : Type} [Fintype T] [DecidableEq T]
    (F₀ : Density (PairBasis × T)) (t : Fin 6) :
    (spectatorEvolution F₀ t).marginalRight.matrix =
      spectatorOperator t * (blankInput.tensor F₀.marginalRight).matrix *
        (spectatorOperator t)ᴴ := by
  change partialTraceRight ((spectatorOperator t ⊗ₖ (1 : CMatrix T T)) *
    (spectatorSeed F₀).matrix * (spectatorOperator t ⊗ₖ (1 : CMatrix T T))ᴴ) = _
  rw [partialTraceRight_local_isometry _ _ (by simp [IsEncoding])]
  change spectatorOperator t * (spectatorSeed F₀).marginalRight.matrix * _ = _
  rw [spectatorSeed_trace]

private theorem noReference_trace {I : Type} [Fintype I] [DecidableEq I] (ρ : Density I) :
    (noReference ρ).marginalRight = ρ := by
  apply density_ext
  ext i j
  change (∑ _ : PUnit, ρ.matrix i j) = ρ.matrix i j
  simp

/-- Tracing the formation purifier gives the uniform mixture of the four physical
formation preparations, at every clock. -/
theorem spectator_formation_average (t : Fin 6) :
    (spectatorEvolution (bellDensity PairBasis) t).marginalRight.matrix =
      (1/4 : ℂ) • ∑ f : FormationFlag,
        (spectatorEvolution (noReference (formationInput f)) t).marginalRight.matrix := by
  rw [spectator_trace, bellDensity_marginal, ← formationAverage_matrix_for_blank]
where
  formationAverage_matrix_for_blank :
      (1/4 : ℂ) • (∑ f : FormationFlag,
        (spectatorEvolution (noReference (formationInput f)) t).marginalRight.matrix) =
      spectatorOperator t * (blankInput.tensor (maximallyMixed PairBasis)).matrix *
        (spectatorOperator t)ᴴ := by
    have hc : (Fintype.card PairBasis : ℂ)⁻¹ = (1/4 : ℂ) := by
      rw [card_pairBasis]
      norm_num
    have h := formationAverage_matrix (F:=PairBasis) blankInput
    rw [← Equiv.sum_comp formationFlagEquiv (fun f => (blankInput.tensor (basisState f)).matrix),
      hc] at h
    simp_rw [spectator_trace, noReference_trace]
    change _ = spectatorOperator t * (formationAverage blankInput (F:=PairBasis)).matrix * _
    rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    rfl

/-- The linear diary channel in the original one-wire basis, including all matrix units. -/
def diaryChannel {R : Type} [Fintype R] [DecidableEq R]
    (X : CMatrix (DiaryBasis × R) (DiaryBasis × R)) (t : Fin 6) :
    CMatrix (DiaryBasis × R) (DiaryBasis × R) :=
  (diaryOperator t ⊗ₖ (1 : CMatrix R R)) * X * (diaryOperator t ⊗ₖ (1 : CMatrix R R))ᴴ

/-- Entry of the evolved, formation-traced source in the spectator/diary chart.
This is the linear extension of the block factorization to arbitrary diary matrices. -/
def formationTraceOperator {R T : Type} [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
    (F₀ : Density (PairBasis × T))
    (X : CMatrix (DiaryBasis × R) (DiaryBasis × R)) (t : Fin 6) :
    CMatrix (SpectatorBasis × (DiaryBasis × R)) (SpectatorBasis × (DiaryBasis × R)) :=
  (spectatorEvolution F₀ t).marginalRight.matrix ⊗ₖ diaryChannel X t

theorem formation_trace_operator_average {R : Type} [Fintype R] [DecidableEq R]
    (X : CMatrix (DiaryBasis × R) (DiaryBasis × R)) (t : Fin 6) :
    formationTraceOperator (bellDensity PairBasis) X t =
      (1/4 : ℂ) • ∑ f : FormationFlag,
        formationTraceOperator (noReference (formationInput f)) X t := by
  unfold formationTraceOperator
  rw [spectator_formation_average]
  ext ⟨x,d⟩ ⟨y,e⟩
  change ((1/4 : ℂ) * (∑ f : FormationFlag,
    (spectatorEvolution (noReference (formationInput f)) t).marginalRight.matrix x y)) *
      diaryChannel X t d e = _
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.kronecker_apply,
    mul_assoc, Finset.sum_mul]

/-- The off-diagonal matrix units use this same average with no positivity assumption. -/
theorem formation_trace_diary_matrix_unit (i j : DiaryBasis) (t : Fin 6) :
    let X : CMatrix (DiaryBasis × PUnit) (DiaryBasis × PUnit) :=
      fun x y => if x.1 = i ∧ y.1 = j then 1 else 0
    formationTraceOperator (bellDensity PairBasis) X t =
      (1/4 : ℂ) • ∑ f : FormationFlag,
        formationTraceOperator (noReference (formationInput f)) X t :=
  formation_trace_operator_average _ t

def traceFormationChart {E R T : Type} (e : Basis E ≃ R × T) :
    (Basis (Fin 5) × Basis E) ≃ ((SpectatorBasis × (DiaryBasis × R)) × T) :=
  (spectatorChart e).trans
    { toFun := fun p => ((p.1.1,p.2),p.1.2)
      invFun := fun p => ((p.1.1,p.2),p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem actual_formation_trace {E R T : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
    (e : Basis E ≃ R × T) (ρ : Density (Basis (Fin 5) × Basis E))
    (F₀ : Density (PairBasis × T)) (D₀ : Density (DiaryBasis × R)) (t : Fin 6)
    (h : ρ.reindex (spectatorChart e) =
      (spectatorEvolution F₀ t).tensor (diaryEvolution D₀ t)) :
    (ρ.reindex (traceFormationChart e)).marginalRight.matrix =
      formationTraceOperator F₀ D₀.matrix t := by
  unfold traceFormationChart
  rw [← density_reindex_trans, h]
  ext x y
  change (∑ e : T, (spectatorEvolution F₀ t).matrix (x.1,e) (y.1,e) *
      (diaryEvolution D₀ t).matrix x.2 y.2) = _
  rw [← Finset.sum_mul]
  rfl

theorem classical_formation_trace (d : Bool) (t : Fin 6) :
    ((classicalPurifiedState d t).reindex (traceFormationChart classicalPurifiedEnvironment)
      ).marginalRight.matrix =
      (1/4 : ℂ) • ∑ f : FormationFlag,
        ((classicalState d f t).reindex (traceFormationChart classicalEnvironment)
          ).marginalRight.matrix := by
  rw [actual_formation_trace _ _ _ _ _ (classical_purified_state_blocks d t)]
  simp_rw [fun f => actual_formation_trace _ _ _ _ _ (classical_state_blocks d f t)]
  exact formation_trace_operator_average _ t

theorem quantum_formation_trace (t : Fin 6) :
    ((quantumPurifiedState t).reindex (traceFormationChart refFormation)).marginalRight.matrix =
      (1/4 : ℂ) • ∑ f : FormationFlag,
        ((quantumState f t).reindex (traceFormationChart quantumEnvironment)
          ).marginalRight.matrix := by
  rw [actual_formation_trace _ _ _ _ _ (quantum_purified_state_blocks t)]
  simp_rw [fun f => actual_formation_trace _ _ _ _ _ (quantum_state_blocks f t)]
  exact formation_trace_operator_average _ t

private def pairWires : (Fin 2 ⊕ Fin 2) ≃ Fin 4 where
  toFun := Sum.elim ![0,2] ![1,3]
  invFun := ![.inl 0,.inr 0,.inl 1,.inr 1]
  left_inv x := by rcases x with x | x <;> fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

def pairWord : List (CliffordGate (Fin 2)) := [.single .h 0, .cx 0 1 (by decide)]

def pairOperator : CMatrix PairBasis PairBasis := cliffordCircuitMatrix pairWord

theorem pairOperator_isometry : IsEncoding pairOperator := (cliffordCircuit_isClifford _).1

private def boolPairWires : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun q := decide (q = 1)
  left_inv b := by cases b <;> rfl
  right_inv q := by fin_cases q <;> rfl

/-- Converts the pair basis in any of the charts to its two individual qubits. -/
def pairQubits : PairBasis ≃ Qubit × Qubit :=
  (wireBasisEquiv boolPairWires.symm).trans twoBasisEquiv

def bellCB : Density PairBasis := (bellDensity Qubit).reindex pairQubits.symm

private theorem pair_prepare_bell : blankInput.encode pairOperator pairOperator_isometry = bellCB := by
  apply density_reindex_injective pairQubits
  unfold bellCB
  have hbell := density_reindex_symm (bellDensity Qubit) pairQubits.symm
  simp only [Equiv.symm_symm] at hbell
  rw [hbell]
  change (circuitZeroDensity pairWord).reindex pairQubits = _
  rw [show pairWord = bellWord.map (CliffordGate.map boolPairWires.toEmbedding) from rfl,
    circuitZeroDensity_map, density_reindex_trans]
  have h : (wireBasisEquiv boolPairWires).trans pairQubits = twoBasisEquiv := by
    apply Equiv.ext
    intro x
    change twoBasisEquiv ((wireBasisEquiv boolPairWires).symm ((wireBasisEquiv boolPairWires) x)) = _
    rw [Equiv.symm_apply_apply]
  rw [h, SixBirdsBH.Access.bell_pair_circuit_return]

private theorem spectator_initial_matrix :
    relocate spectatorPairs (cliffordCircuitMatrix spectatorInitial) = pairOperator ⊗ₖ pairOperator := by
  let left : List (CliffordGate (Fin 2 ⊕ Fin 2)) :=
    pairWord.map (CliffordGate.map Function.Embedding.inl)
  let right : List (CliffordGate (Fin 2 ⊕ Fin 2)) :=
    pairWord.map (CliffordGate.map Function.Embedding.inr)
  have hw : spectatorInitial = (left ++ right).map (CliffordGate.map pairWires.toEmbedding) := rfl
  have he : (wireBasisEquiv pairWires).trans spectatorPairs = sumBasisEquiv (Fin 2) (Fin 2) := by
    apply Equiv.ext
    intro x
    apply Prod.ext <;> funext q <;> fin_cases q <;> rfl
  rw [hw, cliffordWord_map_equiv, relocate_trans, he, cliffordCircuit_append]
  dsimp only [left,right]
  rw [cliffordWord_map_inl, cliffordWord_map_inr, ← tensorOnSum_mul, Matrix.mul_one, Matrix.one_mul]
  exact relocate_inverse _ _

/-- The conditioned Bell-basis encoding of the two formation labels, with
any supplied formation purifier held fixed. -/
def formationPair {T : Type} [Fintype T] [DecidableEq T] (ρ : Density (PairBasis × T)) :
    Density (PairBasis × T) :=
  ρ.encode (pairOperator ⊗ₖ (1 : CMatrix T T))
    (local_product_isometry _ _ pairOperator_isometry (by simp [IsEncoding]))

def earlySpectator {T : Type} [Fintype T] [DecidableEq T] (ρ : Density (PairBasis × T)) :
    Density (SpectatorBasis × T) :=
  (bellCB.tensor (formationPair ρ)).reindex (Equiv.prodAssoc PairBasis PairBasis T).symm

theorem spectator_early_factorization {T : Type} [Fintype T] [DecidableEq T]
    (ρ : Density (PairBasis × T)) :
    spectatorEvolution ρ 1 = earlySpectator ρ := by
  apply density_reindex_injective (Equiv.prodAssoc PairBasis PairBasis T)
  unfold spectatorEvolution earlySpectator
  have hc (σ : Density (PairBasis × (PairBasis × T))) :=
    density_reindex_symm σ (Equiv.prodAssoc PairBasis PairBasis T).symm
  simp only [Equiv.symm_symm] at hc
  rw [density_reindex_encode, hc, spectatorSeed, hc]
  apply density_ext
  have h : relocate (Equiv.prodAssoc PairBasis PairBasis T)
      (spectatorOperator 1 ⊗ₖ (1 : CMatrix T T)) =
      pairOperator ⊗ₖ (pairOperator ⊗ₖ (1 : CMatrix T T)) := by
    change relocate (Equiv.prodAssoc PairBasis PairBasis T)
      (relocate spectatorPairs (cliffordCircuitMatrix spectatorInitial) ⊗ₖ (1 : CMatrix T T)) = _
    rw [spectator_initial_matrix]
    ext x y
    change (pairOperator x.1 y.1 * pairOperator x.2.1 y.2.1) *
        (1 : CMatrix T T) x.2.2 y.2.2 =
      pairOperator x.1 y.1 * (pairOperator x.2.1 y.2.1 * (1 : CMatrix T T) x.2.2 y.2.2)
    exact mul_assoc _ _ _
  change relocate _ _ * _ * (relocate _ _)ᴴ = _
  rw [h, Matrix.conjTranspose_kronecker]
  change _ * (blankInput.matrix ⊗ₖ ρ.matrix) * _ = _
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← pair_prepare_bell]
  rfl

/-- A Hadamard matrix with the common real Hadamard coefficient removed. -/
private def hadamardSigns (q : Fin 4) : Matrix SpectatorBasis SpectatorBasis ℤ :=
  fun i j =>
    let a := spectatorPairs.symm i
    let b := spectatorPairs.symm j
    if (fun w : {w : Fin 4 // w ≠ q} => a w.val) =
        (fun w : {w : Fin 4 // w ≠ q} => b w.val) then
      if a q = 1 ∧ b q = 1 then -1 else 1
    else 0

private def flipIf (c b : Qubit) : Qubit :=
  if c = 0 then b else if b = 0 then 1 else 0

private def controlledBits (c q : Fin 4) (_hcq : c ≠ q) :
    Matrix SpectatorBasis SpectatorBasis ℤ :=
  fun i j =>
    let a := spectatorPairs.symm i
    let b := spectatorPairs.symm j
    if (a c = b c ∧ a q = flipIf (b c) (b q)) ∧
        (fun w : {w : Fin 4 // w ≠ c ∧ w ≠ q} => a w.val) =
          (fun w : {w : Fin 4 // w ≠ c ∧ w ≠ q} => b w.val) then 1 else 0

/-- Inject the formation register into the subspace with equal C and B bits.
The Bell density contributes the normalization 1/2 separately. -/
private def diagonalCB : Matrix SpectatorBasis PairBasis ℤ :=
  fun i f => if i.1 0 = i.1 1 ∧ i.2 = f then 1 else 0

private theorem hadamardSigns_return (q : Fin 4) :
    relocate spectatorPairs (CliffordGate.single .h q).matrix =
      hadamardCoefficient • (hadamardSigns q).map (Int.castRingHom ℂ) := by
  ext i j
  simp only [relocate, Matrix.submatrix_apply, singleGate_matrix_apply, hadamardSigns,
    Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  have hm (a b : Qubit) :
      SingleClifford.h.matrix hadamardCoefficient a b =
        hadamardCoefficient * (if a = 1 ∧ b = 1 then -1 else 1 : ℂ) := by
    fin_cases a <;> fin_cases b <;> norm_num [SingleClifford.matrix]
  rw [hm]
  split_ifs <;> simp_all

private theorem controlledBits_return (c q : Fin 4) (hcq : c ≠ q) :
    relocate spectatorPairs (CliffordGate.cx c q hcq).matrix =
      (controlledBits c q hcq).map (Int.castRingHom ℂ) := by
  ext i j
  simp only [relocate, Matrix.submatrix_apply, cxGate_matrix_apply, cxMatrix, controlledBits,
    flipIf, Matrix.map_apply]
  split_ifs <;> simp_all

def virtualOperator : CMatrix SpectatorBasis SpectatorBasis :=
  relocate spectatorPairs (cliffordCircuitMatrix virtualWord)

private def secondOperator : CMatrix SpectatorBasis SpectatorBasis :=
  relocate spectatorPairs (cliffordCircuitMatrix spectatorSecond)

def lateOperator : CMatrix SpectatorBasis SpectatorBasis :=
  relocate spectatorPairs (cliffordCircuitMatrix spectatorLate)

private def bellInsert : CMatrix SpectatorBasis PairBasis := diagonalCB.map (Int.castRingHom ℂ)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem remote_integer :
    hadamardSigns 2 * controlledBits 2 1 (by decide) * diagonalCB =
      controlledBits 0 1 (by decide) * hadamardSigns 0 * diagonalCB := by
  ext i j
  revert i j
  decide

private theorem remote_on_bell :
    secondOperator * bellInsert = virtualOperator * bellInsert := by
  unfold secondOperator virtualOperator bellInsert
  simp only [spectatorSecond, virtualWord, cliffordCircuitMatrix, Matrix.one_mul,
    relocate_mul, hadamardSigns_return, controlledBits_return, Matrix.smul_mul, Matrix.mul_smul]
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, remote_integer]

private theorem bellCB_entry (a b : PairBasis) :
    bellCB.matrix a b = if a 0 = a 1 ∧ b 0 = b 1 then (1/2 : ℂ) else 0 := by
  change (bellDensity Qubit).matrix (a 0,a 1) (b 0,b 1) = _
  rw [bellDensity_matrix]
  norm_num [Qubit]

private theorem bellInsert_entry (a : SpectatorBasis) (f : PairBasis) :
    bellInsert a f = if a.1 0 = a.1 1 ∧ a.2 = f then 1 else 0 := by
  unfold bellInsert diagonalCB
  rw [Matrix.map_apply]
  split <;> simp_all

private theorem early_insert {T : Type} [Fintype T] [DecidableEq T]
    (ρ : Density (PairBasis × T)) :
    (earlySpectator ρ).matrix = (1/2 : ℂ) •
      ((bellInsert ⊗ₖ (1 : CMatrix T T)) * (formationPair ρ).matrix *
        (bellInsert ⊗ₖ (1 : CMatrix T T))ᴴ) := by
  let J := bellInsert ⊗ₖ (1 : CMatrix T T)
  have he (a : SpectatorBasis) (s : T) (b : PairBasis) (r : T) :
      J (a,s) (b,r) = if a.1 0 = a.1 1 ∧ (a.2,s) = (b,r) then 1 else 0 := by
    change bellInsert a b * (1 : CMatrix T T) s r = _
    rw [bellInsert_entry, Matrix.one_apply]
    by_cases h : a.1 0 = a.1 1 <;> by_cases hf : a.2 = b <;> by_cases hr : s = r <;>
      simp [h,hf,hr,Prod.mk.injEq]
  have hl (a : SpectatorBasis) (s : T) (x : PairBasis × T) :
      (J * (formationPair ρ).matrix) (a,s) x =
        if a.1 0 = a.1 1 then (formationPair ρ).matrix (a.2,s) x else 0 := by
    rw [Matrix.mul_apply]
    simp_rw [show ∀ x : PairBasis × T,
      J (a,s) x = (if a.1 0 = a.1 1 ∧ (a.2,s) = x then 1 else 0) by rintro ⟨b,r⟩; exact he a s b r]
    by_cases h : a.1 0 = a.1 1 <;> simp [h, ite_mul]
  ext ⟨a,s⟩ ⟨b,r⟩
  change bellCB.matrix a.1 b.1 * (formationPair ρ).matrix (a.2,s) (b.2,r) =
    (1/2 : ℂ) * (J * (formationPair ρ).matrix * Jᴴ) (a,s) (b,r)
  rw [bellCB_entry, Matrix.mul_apply]
  simp_rw [hl, Matrix.conjTranspose_apply,
    show ∀ x : PairBasis × T,
      J (b,r) x = (if b.1 0 = b.1 1 ∧ (b.2,r) = x then 1 else 0) by
        rintro ⟨c,t⟩; exact he b r c t]
  by_cases ha : a.1 0 = a.1 1 <;> by_cases hb : b.1 0 = b.1 1 <;>
    simp [ha,hb,apply_ite star, mul_ite]

private theorem remote_density {T : Type} [Fintype T] [DecidableEq T]
    (ρ : Density (PairBasis × T)) :
    (secondOperator ⊗ₖ (1 : CMatrix T T)) * (earlySpectator ρ).matrix *
        (secondOperator ⊗ₖ (1 : CMatrix T T))ᴴ =
      (virtualOperator ⊗ₖ (1 : CMatrix T T)) * (earlySpectator ρ).matrix *
        (virtualOperator ⊗ₖ (1 : CMatrix T T))ᴴ := by
  have h : (secondOperator ⊗ₖ (1 : CMatrix T T)) * (bellInsert ⊗ₖ (1 : CMatrix T T)) =
      (virtualOperator ⊗ₖ (1 : CMatrix T T)) * (bellInsert ⊗ₖ (1 : CMatrix T T)) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, remote_on_bell]
  let J := bellInsert ⊗ₖ (1 : CMatrix T T)
  let M := (formationPair ρ).matrix
  have move (U : CMatrix (SpectatorBasis × T) (SpectatorBasis × T)) :
      U * ((1/2 : ℂ) • (J * M * Jᴴ)) * Uᴴ =
        (1/2 : ℂ) • ((U * J) * M * (U * J)ᴴ) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [early_insert]
  change _ * ((1/2 : ℂ) • (J * M * Jᴴ)) * _ =
    _ * ((1/2 : ℂ) • (J * M * Jᴴ)) * _
  rw [move, move, h]

/-- At or after clock four, the extra factor is the chronological H,S word on A. -/
def virtualPost (t : Fin 6) : CMatrix SpectatorBasis SpectatorBasis :=
  relocate spectatorPairs
    (cliffordCircuitMatrix (virtualWord ++ if 4 ≤ t.val then spectatorLate else []))

theorem virtualPost_isometry (t : Fin 6) : IsEncoding (virtualPost t) :=
  relocate_isometry _ _ (cliffordCircuit_isClifford _).1

def virtualSpectator {T : Type} [Fintype T] [DecidableEq T]
    (ρ : Density (PairBasis × T)) (t : Fin 6) : Density (SpectatorBasis × T) :=
  (earlySpectator ρ).encode (virtualPost t ⊗ₖ (1 : CMatrix T T))
    (local_product_isometry _ _ (virtualPost_isometry t) (by simp [IsEncoding]))

private def lateFactor (t : Fin 6) : CMatrix SpectatorBasis SpectatorBasis :=
  if 4 ≤ t.val then lateOperator else 1

private theorem post_factors (t : Fin 6) (ht : 2 ≤ t.val) :
    spectatorOperator t = lateFactor t * secondOperator * spectatorOperator 1 ∧
      virtualPost t = lateFactor t * virtualOperator := by
  constructor
  · have hs : spectatorPrefix t =
        spectatorInitial ++ spectatorSecond ++ (if 4 ≤ t.val then spectatorLate else []) := by
      fin_cases t
      · change 2 ≤ 0 at ht; omega
      · change 2 ≤ 1 at ht; omega
      all_goals rfl
    unfold spectatorOperator
    rw [hs, cliffordCircuit_append, cliffordCircuit_append, relocate_mul, relocate_mul,
      Matrix.mul_assoc]
    have hl : relocate spectatorPairs (cliffordCircuitMatrix
        (if 4 ≤ t.val then spectatorLate else [])) = lateFactor t := by
      unfold lateFactor
      split <;> simp [*, lateOperator, cliffordCircuitMatrix, relocate_one]
    rw [hl]
    rfl
  · unfold virtualPost
    rw [cliffordCircuit_append, relocate_mul]
    unfold lateFactor
    split <;> simp [*, lateOperator, virtualOperator, cliffordCircuitMatrix, relocate_one]

/-- Expands the actual chronological evolution into a virtual gate on C,L and
the late one-wire rotation on A. The equality retains all formation coherences. -/
theorem spectator_virtual_factorization {T : Type} [Fintype T] [DecidableEq T]
    (ρ : Density (PairBasis × T)) (t : Fin 6) (ht : 2 ≤ t.val) :
    spectatorEvolution ρ t = virtualSpectator ρ t := by
  obtain ⟨ha,hv⟩ := post_factors t ht
  have h₁ := congrArg Density.matrix (spectator_early_factorization ρ)
  change (spectatorOperator 1 ⊗ₖ (1 : CMatrix T T)) * (spectatorSeed ρ).matrix *
      (spectatorOperator 1 ⊗ₖ (1 : CMatrix T T))ᴴ = _ at h₁
  apply density_ext
  change (spectatorOperator t ⊗ₖ (1 : CMatrix T T)) * (spectatorSeed ρ).matrix *
      (spectatorOperator t ⊗ₖ (1 : CMatrix T T))ᴴ =
    (virtualPost t ⊗ₖ (1 : CMatrix T T)) * (earlySpectator ρ).matrix *
      (virtualPost t ⊗ₖ (1 : CMatrix T T))ᴴ
  rw [ha,hv]
  simp only [show ∀ (A B : CMatrix SpectatorBasis SpectatorBasis),
    (A*B) ⊗ₖ (1 : CMatrix T T) = (A ⊗ₖ (1 : CMatrix T T)) * (B ⊗ₖ (1 : CMatrix T T)) by
      intro A B; rw [← Matrix.mul_kronecker_mul, Matrix.mul_one], Matrix.conjTranspose_mul]
  calc
    _ = (lateFactor t ⊗ₖ (1 : CMatrix T T)) *
        ((secondOperator ⊗ₖ (1 : CMatrix T T)) * (earlySpectator ρ).matrix *
          (secondOperator ⊗ₖ (1 : CMatrix T T))ᴴ) * (lateFactor t ⊗ₖ (1 : CMatrix T T))ᴴ := by
      rw [← h₁]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [remote_density]; simp only [Matrix.mul_assoc]

open SixBirdsBH.Closure.Translation.Smoothness
open SixBirdsBH.Access (bellOverlap)
open SixBirdsBH.Recovery (Unselected)

def earlyClock : Fin 6 := 1
def earlyOutgoing : Radiation order earlyClock.val := ⟨wC, by decide⟩
def earlyInterior : Hole order earlyClock.val := ⟨wB, by decide⟩

private abbrev EarlyRest := Unselected (pairSet earlyClock earlyOutgoing earlyInterior)

private def earlyRestWires : EarlyRest ≃ (Fin 2 ⊕ Fin 1) where
  toFun q := if q.val = wL then .inl 0 else if q.val = wA then .inl 1 else .inr 0
  invFun
    | .inl q => ⟨![wL,wA] q, by fin_cases q <;> decide⟩
    | .inr _ => ⟨wD, by decide⟩
  left_inv q := by
    rcases q with ⟨q,h⟩
    fin_cases q <;> first | rfl | exact (h (by decide)).elim
  right_inv q := by rcases q with q | q <;> fin_cases q <;> rfl

private def earlyRestBasis : Basis EarlyRest ≃ (PairBasis × DiaryBasis) :=
  (wireBasisEquiv earlyRestWires).trans (sumBasisEquiv _ _)

private def earlyRestChart {E R T : Type} (e : Basis E ≃ R × T) :
    (Basis EarlyRest × Basis E) ≃ ((PairBasis × T) × (DiaryBasis × R)) :=
  ((earlyRestBasis).prodCongr e).trans
    { toFun := fun p => ((p.1.1,p.2.2),(p.1.2,p.2.1))
      invFun := fun p => ((p.1.1,p.2.1),(p.2.2,p.1.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem early_chart_entry {E R T : Type} (e : Basis E ≃ R × T)
    (a : Qubit × Qubit) (z : Basis EarlyRest) (s : Basis E) :
    blockChart e ((pairChart earlyClock earlyOutgoing earlyInterior).symm (a,z),s) =
      (pairQubits.symm a,earlyRestChart e (z,s)) := by
  rcases a with ⟨a,b⟩
  apply Prod.ext
  · funext q; fin_cases q <;> rfl
  · apply Prod.ext
    all_goals apply Prod.ext
    · funext q; fin_cases q <;> rfl
    · rfl
    · funext q; fin_cases q; rfl
    · rfl

private theorem early_original_blocks {E R T : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
    (e : Basis E ≃ R × T) (ρ : Density (Basis (Fin 5) × Basis E))
    (F₀ : Density (PairBasis × T)) (D₀ : Density (DiaryBasis × R))
    (h : ρ.reindex (blockChart e) = blankInput.tensor (F₀.tensor D₀)) :
    (allSixSchedule.state ρ 1).reindex (blockChart e) =
      bellCB.tensor ((formationPair F₀).tensor (diaryEvolution D₀ 1)) := by
  have hh := tensor_state e ρ F₀ D₀ h 1
  rw [spectator_early_factorization, spectatorChart_eq, ← density_reindex_trans] at hh
  apply density_reindex_injective (regroupBlocks R T)
  change ((allSixSchedule.state ρ (1 : Fin 6).val).reindex (blockChart e)).reindex
    (regroupBlocks R T) = _
  rw [hh]
  apply density_ext
  ext x y
  change _ = (bellCB.matrix x.1.1.1 y.1.1.1 *
      ((formationPair F₀).matrix (x.1.1.2,x.1.2) (y.1.1.2,y.1.2) *
        (diaryEvolution D₀ 1).matrix x.2 y.2))
  exact mul_assoc _ _ _

theorem classical_early_factorization (d : Bool) (f : FormationFlag) :
    (classicalState d f 1).reindex (blockChart classicalEnvironment) =
      bellCB.tensor ((formationPair (noReference (formationInput f))).tensor
        (diaryEvolution (noReference (diaryInput d)) 1)) :=
  early_original_blocks _ _ _ _ (classical_input_blocks d f)

theorem quantum_early_factorization (f : FormationFlag) :
    (quantumState f 1).reindex (blockChart quantumEnvironment) =
      bellCB.tensor ((formationPair (noReference (formationInput f))).tensor
        (diaryEvolution (bellDensity DiaryBasis) 1)) :=
  early_original_blocks _ _ _ _ (quantum_input_blocks f)

private theorem pair_from_blocks {E R T : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
    (e : Basis E ≃ R × T) (ρ : Density (Basis (Fin 5) × Basis E))
    (rest : Density ((PairBasis × T) × (DiaryBasis × R)))
    (h : (allSixSchedule.state ρ 1).reindex (blockChart e) = bellCB.tensor rest) :
    pairState allSixSchedule ρ earlyClock earlyOutgoing earlyInterior = bellDensity Qubit := by
  apply density_ext
  ext a b
  change (∑ z : Basis EarlyRest, ∑ s : Basis E,
    (allSixSchedule.state ρ 1).matrix
      ((pairChart earlyClock earlyOutgoing earlyInterior).symm (a,z),s)
      ((pairChart earlyClock earlyOutgoing earlyInterior).symm (b,z),s)) = _
  have hx (a b : Qubit × Qubit) (z : Basis EarlyRest) (s : Basis E) :
      (allSixSchedule.state ρ 1).matrix
        ((pairChart earlyClock earlyOutgoing earlyInterior).symm (a,z),s)
        ((pairChart earlyClock earlyOutgoing earlyInterior).symm (b,z),s) =
        (bellDensity Qubit).matrix a b * rest.matrix (earlyRestChart e (z,s)) (earlyRestChart e (z,s)) := by
    have hh := congrArg (fun τ : Density _ => τ.matrix
      (blockChart e ((pairChart earlyClock earlyOutgoing earlyInterior).symm (a,z),s))
      (blockChart e ((pairChart earlyClock earlyOutgoing earlyInterior).symm (b,z),s))) h
    simp only [Density.reindex, Matrix.submatrix_apply, Equiv.symm_apply_apply] at hh
    rw [early_chart_entry, early_chart_entry] at hh
    change _ = (bellCB.matrix (pairQubits.symm a) (pairQubits.symm b)) * _ at hh
    simpa [bellCB, Density.reindex] using hh
  simp_rw [hx, ← Finset.mul_sum]
  rw [← Fintype.sum_prod_type
    (fun p : Basis EarlyRest × Basis E => rest.matrix (earlyRestChart e p) (earlyRestChart e p)),
    Equiv.sum_comp (earlyRestChart e) (fun p => rest.matrix p p)]
  change (bellDensity Qubit).matrix a b * Matrix.trace rest.matrix = _
  rw [rest.trace_one, mul_one]

private theorem bell_self_overlap : bellOverlap (bellDensity Qubit) = 1 := by
  have hp : HasPureKet (bellDensity Qubit) := ⟨_,rfl⟩
  rw [bellOverlap,hp.idempotent,(bellDensity Qubit).trace_one,Complex.one_re]

/-- The actual smoothness fidelity at the named physical pair, for the four sources. -/
theorem early_bell_overlap_eq_one :
    (∀ d f, fidelity allSixSchedule (classicalInput d f) earlyClock earlyOutgoing earlyInterior = 1) ∧
    (∀ f, fidelity allSixSchedule (quantumInput f) earlyClock earlyOutgoing earlyInterior = 1) ∧
    (∀ d, fidelity allSixSchedule (classicalPurifiedInput d) earlyClock earlyOutgoing earlyInterior = 1) ∧
    fidelity allSixSchedule quantumPurifiedInput earlyClock earlyOutgoing earlyInterior = 1 := by
  refine ⟨fun d f => ?_, fun f => ?_, fun d => ?_, ?_⟩
  · rw [fidelity, pair_from_blocks _ _ _ (classical_early_factorization d f), bell_self_overlap]
  · rw [fidelity, pair_from_blocks _ _ _ (quantum_early_factorization f), bell_self_overlap]
  · rw [fidelity, pair_from_blocks _ _ _
      (early_original_blocks _ _ _ _ (classical_purified_input_blocks d)), bell_self_overlap]
  · rw [fidelity, pair_from_blocks _ _ _
      (early_original_blocks _ _ _ _ quantum_purified_input_blocks), bell_self_overlap]

/-- The placed input operator for an arbitrary diary matrix, with Ref in R
and the formation purifier in T. -/
def placedDiaryOperator {E R T : Type} [Fintype R] [Fintype T]
    (e : Basis E ≃ R × T) (F₀ : Density (PairBasis × T))
    (X : CMatrix (DiaryBasis × R) (DiaryBasis × R)) :
    CMatrix (Basis (Fin 5) × Basis E) (Basis (Fin 5) × Basis E) :=
  relocate (spectatorChart e).symm ((spectatorSeed F₀).matrix ⊗ₖ X)

/-- Exact return to the physical scheduled conjugation, also for off-diagonal
operators. Tracing T in this chart leaves the physical wires and Ref. -/
theorem formation_trace_from_placed_operator {E R T : Type} [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]
    (e : Basis E ≃ R × T) (F₀ : Density (PairBasis × T))
    (X : CMatrix (DiaryBasis × R) (DiaryBasis × R)) (t : Fin 6) :
    let U := allSixSchedule.cumulative t.val ⊗ₖ (1 : CMatrix (Basis E) (Basis E))
    partialTraceRight (relocate (traceFormationChart e)
      (U * placedDiaryOperator e F₀ X * Uᴴ)) = formationTraceOperator F₀ X t := by
  dsimp only
  let U := allSixSchedule.cumulative t.val ⊗ₖ (1 : CMatrix (Basis E) (Basis E))
  have he : relocate (spectatorChart e)
      (U * placedDiaryOperator e F₀ X * Uᴴ) =
      (spectatorEvolution F₀ t).matrix ⊗ₖ diaryChannel X t := by
    unfold placedDiaryOperator
    simp only [relocate_mul, relocate_adjoint]
    dsimp only [U]
    rw [spectator_matrix, relocate_inverse, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rfl
  unfold traceFormationChart
  rw [← relocate_trans]
  change partialTraceRight (relocate _ (relocate (spectatorChart e)
    (U * placedDiaryOperator e F₀ X * Uᴴ))) = _
  rw [he]
  ext ⟨a,d⟩ ⟨b,r⟩
  change (∑ z : T, (spectatorEvolution F₀ t).matrix (a,z) (b,z) * diaryChannel X t d r) = _
  rw [← Finset.sum_mul]
  rfl

theorem classical_virtual_factorization (d : Bool) (f : FormationFlag)
    (t : Fin 6) (ht : 2 ≤ t.val) :
    (classicalState d f t).reindex (spectatorChart classicalEnvironment) =
      (virtualSpectator (noReference (formationInput f)) t).tensor
        (diaryEvolution (noReference (diaryInput d)) t) := by
  rw [classical_state_blocks, spectator_virtual_factorization _ _ ht]

theorem quantum_virtual_factorization (f : FormationFlag) (t : Fin 6) (ht : 2 ≤ t.val) :
    (quantumState f t).reindex (spectatorChart quantumEnvironment) =
      (virtualSpectator (noReference (formationInput f)) t).tensor
        (diaryEvolution (bellDensity DiaryBasis) t) := by
  rw [quantum_state_blocks, spectator_virtual_factorization _ _ ht]

theorem classical_purified_virtual_factorization (d : Bool) (t : Fin 6) (ht : 2 ≤ t.val) :
    (classicalPurifiedState d t).reindex (spectatorChart classicalPurifiedEnvironment) =
      (virtualSpectator (bellDensity PairBasis) t).tensor
        (diaryEvolution (noReference (diaryInput d)) t) := by
  rw [classical_purified_state_blocks, spectator_virtual_factorization _ _ ht]

theorem quantum_purified_virtual_factorization (t : Fin 6) (ht : 2 ≤ t.val) :
    (quantumPurifiedState t).reindex (spectatorChart refFormation) =
      (virtualSpectator (bellDensity PairBasis) t).tensor
        (diaryEvolution (bellDensity DiaryBasis) t) := by
  rw [quantum_purified_state_blocks, spectator_virtual_factorization _ _ ht]

def sourceEarlyOutgoing : Radiation sourceOrder earlyClock.val :=
  ⟨sourceOrder.symm wC, by decide⟩

def sourceEarlyInterior : Hole sourceOrder earlyClock.val :=
  ⟨sourceOrder.symm wB, by decide⟩

private def sourceEarlyRest :
    Unselected (pairSet earlyClock sourceEarlyOutgoing sourceEarlyInterior) ≃ EarlyRest where
  toFun q := ⟨sourceOrder q.val, by
    have h := q.property
    simpa [pairSet, earlyOutgoing, earlyInterior, sourceEarlyOutgoing, sourceEarlyInterior,
      ← Equiv.apply_eq_iff_eq sourceOrder] using h⟩
  invFun q := ⟨sourceOrder.symm q.val, by
    have h := q.property
    simpa [pairSet, earlyOutgoing, earlyInterior, sourceEarlyOutgoing, sourceEarlyInterior,
      ← Equiv.apply_eq_iff_eq sourceOrder] using h⟩
  left_inv q := by simp
  right_inv q := by simp

theorem source_early_pair_transport {E : Type} [Fintype E] [DecidableEq E]
    (ρ : Density (Basis Physical × Basis E)) :
    pairState sourceSchedule ρ earlyClock sourceEarlyOutgoing sourceEarlyInterior =
    pairState allSixSchedule (ρ.reindex (placedBasis E)) earlyClock earlyOutgoing earlyInterior := by
  have hc : (wireBasisEquiv sourceOrder).trans (pairChart earlyClock earlyOutgoing earlyInterior) =
      (pairChart earlyClock sourceEarlyOutgoing sourceEarlyInterior).trans
        (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv sourceEarlyRest)) := by
    apply Equiv.ext
    intro x
    apply Prod.ext
    · rfl
    · funext q
      rfl
  have hs := source_state_transport ρ earlyClock.val
  have hm := congrArg Density.marginalRight hs
  rw [placedBasis,density_marginal_reindex_prod] at hm
  change (sourceSchedule.state ρ earlyClock.val).marginalRight.reindex
    (wireBasisEquiv sourceOrder) =
      (allSixSchedule.state (ρ.reindex (placedBasis E)) earlyClock.val).marginalRight at hm
  unfold pairState
  rw [← hm, density_reindex_trans, hc, ← density_reindex_trans, density_marginal_reindex_prod]
  apply density_ext
  rfl

theorem source_early_bell_overlap_eq_one :
    (∀ x, fidelity sourceSchedule (classicalSource x) earlyClock sourceEarlyOutgoing sourceEarlyInterior = 1) ∧
    (∀ f, fidelity sourceSchedule (quantumSource f) earlyClock sourceEarlyOutgoing sourceEarlyInterior = 1) := by
  constructor
  · intro x
    rw [fidelity, source_early_pair_transport, classicalSource, ← classical_input_placement]
    exact early_bell_overlap_eq_one.1 _ _
  · intro f
    rw [fidelity, source_early_pair_transport, quantumSource, ← quantum_input_placement]
    exact early_bell_overlap_eq_one.2.1 _

theorem classical_source_saturated (x : Bool × FormationFlag) (t : Fin 6) :
    Saturated 5 0 (sourceSchedule.entropy (classicalSource x)) t.val ↔ 2 ≤ t.val := by
  unfold Saturated
  rw [classical_source_tropical]
  fin_cases t <;> norm_num

theorem quantum_source_saturated (f : FormationFlag) (t : Fin 6) :
    Saturated 5 1 (sourceSchedule.entropy (quantumSource f)) t.val ↔ 3 ≤ t.val := by
  unfold Saturated
  rw [quantum_source_tropical]
  fin_cases t <;> norm_num

theorem diaryOperator_zero : diaryOperator 0 = 1 := rfl

theorem diaryOperator_positive (t : Fin 6) (ht : 0 < t.val) :
    diaryOperator t = (CliffordGate.single .h (0 : Fin 1)).matrix := by
  simp [diaryOperator, Nat.ne_of_gt ht, cliffordCircuitMatrix]

theorem virtualPost_before_four (t : Fin 6) (ht : t.val < 4) :
    virtualPost t = virtualOperator := by
  simp [virtualPost, virtualOperator, Nat.not_le_of_lt ht]

theorem virtualPost_from_four (t : Fin 6) (ht : 4 ≤ t.val) :
    virtualPost t = lateOperator * virtualOperator := by
  simp [virtualPost, lateOperator, virtualOperator, ht, cliffordCircuit_append, relocate_mul]

theorem classical_purified_early_factorization (d : Bool) :
    (classicalPurifiedState d 1).reindex (blockChart classicalPurifiedEnvironment) =
      bellCB.tensor ((formationPair (bellDensity PairBasis)).tensor
        (diaryEvolution (noReference (diaryInput d)) 1)) :=
  early_original_blocks _ _ _ _ (classical_purified_input_blocks d)

theorem quantum_purified_early_factorization :
    (quantumPurifiedState 1).reindex (blockChart refFormation) =
      bellCB.tensor ((formationPair (bellDensity PairBasis)).tensor
        (diaryEvolution (bellDensity DiaryBasis) 1)) :=
  early_original_blocks _ _ _ _ quantum_purified_input_blocks

/-- Amplitude of `φ_{LA}(f)` in the declared L,A order. The CNOT fixes its
support and the Hadamard gives the sign on the L bit. -/
def formationBellAmplitude (f : FormationFlag) (x : PairBasis) : ℂ :=
  let v := flagWord (formationFlags f)
  if x 1 = flipIf (x 0) (v 1) then
    SingleClifford.h.matrix hadamardCoefficient (x 0) (v 0)
  else 0

private theorem pairOperator_on_bits :
    relocate pairQubits pairOperator = cxMatrix *
      (SingleClifford.h.matrix hadamardCoefficient ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
  change relocate pairQubits (cliffordCircuitMatrix pairWord) = _
  rw [show pairWord = bellWord.map (CliffordGate.map boolPairWires.toEmbedding) from rfl,
    cliffordWord_map_equiv, relocate_trans]
  have h : (wireBasisEquiv boolPairWires).trans pairQubits = twoBasisEquiv := by
    apply Equiv.ext
    intro x
    change twoBasisEquiv ((wireBasisEquiv boolPairWires).symm ((wireBasisEquiv boolPairWires) x)) = _
    rw [Equiv.symm_apply_apply]
  rw [h, bellWord_matrix]

private theorem pairOperator_column (x y : PairBasis) :
    pairOperator x y = if x 1 = flipIf (x 0) (y 1) then
      SingleClifford.h.matrix hadamardCoefficient (x 0) (y 0) else 0 := by
  have hh := congrArg (fun M => M (pairQubits x) (pairQubits y)) pairOperator_on_bits
  simp only [relocate, Matrix.submatrix_apply, Equiv.symm_apply_apply] at hh
  rw [hh]
  change (cxMatrix * (SingleClifford.h.matrix hadamardCoefficient ⊗ₖ
    (1 : CMatrix Qubit Qubit))) (x 0,x 1) (y 0,y 1) = _
  generalize x 0 = c
  generalize x 1 = a
  generalize y 1 = b
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, cxMatrix,
      Matrix.one_apply, flipIf]

theorem formation_pair_conditioned_entry (f : FormationFlag) (a b : PairBasis) :
    (formationPair (noReference (formationInput f))).matrix (a,PUnit.unit) (b,PUnit.unit) =
      formationBellAmplitude f a * star (formationBellAmplitude f b) := by
  unfold formationPair noReference formationInput
  rw [basisState_reindex, SixBirdsBH.Examples.basis_encoded_matrix]
  change (pairOperator a (flagWord (formationFlags f)) * (1 : CMatrix PUnit PUnit) PUnit.unit PUnit.unit) *
    star (pairOperator b (flagWord (formationFlags f)) *
      (1 : CMatrix PUnit PUnit) PUnit.unit PUnit.unit) = _
  rw [Matrix.one_apply_eq, mul_one, mul_one, pairOperator_column, pairOperator_column]
  rfl

open SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Limits.NativeCliffordFixed (nativeCliffordWord native_clifford_word_matrix)

private def scheduleNative {P : Type} [Fintype P] [DecidableEq P]
    {o : P ≃ Fin 5} (S : LegalSchedule o) : NativeSchedule o where
  initial := nativeCliffordWord (S.compiledStep 0)
  suffix c := nativeCliffordWord (S.word ⟨c.val+1, by omega⟩)

/-- The literal native H,S,CX schedule on the same numeric wires. -/
def allSixNative : NativeSchedule order := scheduleNative allSixSchedule

/-- The same native prefix on the original D/F/Z wire type. -/
def sourceNative : NativeSchedule sourceOrder := scheduleNative sourceSchedule

theorem allSix_native_prefix (t : Fin 6) :
    allSixNative.prefixWord t.val = nativeCliffordWord (allSixSchedule.compiled t.val) := by
  fin_cases t <;> rfl

theorem source_native_prefix (t : Fin 6) :
    sourceNative.prefixWord t.val = nativeCliffordWord (sourceSchedule.compiled t.val) := by
  fin_cases t <;> rfl

theorem allSix_native_matrix (t : Fin 6) :
    allSixNative.prefixMatrix t.val = allSixSchedule.cumulative t.val := by
  rw [NativeSchedule.prefixMatrix, allSix_native_prefix, native_clifford_word_matrix,
    LegalSchedule.compiled_matrix]

theorem source_native_matrix (t : Fin 6) :
    sourceNative.prefixMatrix t.val = sourceSchedule.cumulative t.val := by
  rw [NativeSchedule.prefixMatrix, source_native_prefix, native_clifford_word_matrix,
    LegalSchedule.compiled_matrix]

/-- Physical recovery uses a sum-tagged environment. This chart preserves both tags. -/
def coherentPlacement :
    (Basis Physical × Basis (Fin 1 ⊕ Fin 2)) ≃ (Basis (Fin 5) × Basis (Fin 3)) :=
  Equiv.prodCongr (wireBasisEquiv sourceOrder) (wireBasisEquiv finSumFinEquiv)

theorem coherent_input_placement :
    (SixBirdsBH.Recovery.coherentInitial (D:=Fin 1) (F:=Fin 2) (Z:=Fin 2)).reindex
      coherentPlacement = quantumPurifiedInput := by
  rw [quantum_purified_input_placement, SixBirdsBH.Recovery.coherentInitial]
  simp only [density_reindex_trans]
  congr 1
  apply Equiv.ext
  intro x
  apply Prod.ext <;> funext q <;> fin_cases q <;> rfl

theorem coherent_state_placement (t : Fin 6) :
    (sourceSchedule.state (SixBirdsBH.Recovery.coherentInitial (D:=Fin 1) (F:=Fin 2) (Z:=Fin 2)) t.val
      ).reindex coherentPlacement = quantumPurifiedState t := by
  let e := Equiv.prodCongr (Equiv.refl (Basis (Fin 5)))
    (wireBasisEquiv (finSumFinEquiv : (Fin 1 ⊕ Fin 2) ≃ Fin 3))
  have h : (placedBasis (Fin 1 ⊕ Fin 2)).trans e = coherentPlacement := rfl
  rw [← h, ← density_reindex_trans, source_state_transport]
  unfold quantumPurifiedState
  rw [← coherent_input_placement, ← h, ← density_reindex_trans]
  simp only [LegalSchedule.state, density_reindex_encode]
  apply density_ext
  have he : relocate e (allSixSchedule.cumulative t.val ⊗ₖ
      (1 : CMatrix (Basis (Fin 1 ⊕ Fin 2)) _)) =
      allSixSchedule.cumulative t.val ⊗ₖ (1 : CMatrix (Basis (Fin 3)) _) := by
    change allSixSchedule.cumulative t.val ⊗ₖ
      relocate (wireBasisEquiv (finSumFinEquiv : (Fin 1 ⊕ Fin 2) ≃ Fin 3))
        (1 : CMatrix (Basis (Fin 1 ⊕ Fin 2)) _) = _
    rw [relocate_one]
  change relocate e _ * _ * (relocate e _)ᴴ = _
  rw [he]
  rfl

end SixBirdsBH.AllSixFinite
