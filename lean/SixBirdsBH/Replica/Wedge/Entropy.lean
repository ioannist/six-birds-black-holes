import SixBirdsBH.Replica.Wedge.Preparation
import SixBirdsBH.Examples.CliffordRecognition

/-! Actual gate-column, density and partial-trace calculations precede every
readout table. The eight zero-flag cut cases are specializations of the literal
reduced matrix below. Accepted Clifford catalog entropy/characteristic-polynomial
invariance then carries every original diary and formation flag. No target path,
supplied entropy, changed initial source, or floor quantizer is an input.
Source only: root owns the separate compiler pass and routine repairs.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace SixBirdsBH.Replica.Wedge
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsBH.Prediction.EntropyAmbiguity.Source
open SixBirdsBH.Limits.NativeSaturationTime SixBirdsBH.Limits.NativeSaturationReturn
open SixBirdsBH.Limits.NativeNearestGrid
open SixBirdsBH.Limits.Hiddenness

def zeroFlags : NativeRows.ClassicalCatalog D F := (fun _ => false, fun _ => false)

/-- Nonzero cat branch obtained from each literal preparation; v=0 is treated
separately as a basis state, so its harmless default branch is never used. -/
def branchPoint : Fin 4 → Basis W
  | 2 => pairFlag aWire bWire
  | 3 => pairFlag bWire hWire
  | _ => fun _ => 1

theorem branchPoint_ne_zero (v : Fin 4) : zeroWord W ≠ branchPoint v := by
  intro he
  have hb := congrFun he bWire
  fin_cases v <;> norm_num [branchPoint, pairFlag, zeroWord, hWire, aWire, bWire] at hb

private theorem basis_eq_iff (x y : Basis W) :
    x = y ↔ x hWire = y hWire ∧ x aWire = y aWire ∧ x bWire = y bWire := by
  constructor
  · intro h; subst y; exact ⟨rfl,rfl,rfl⟩
  · intro h
    funext w
    rcases wire_cases w with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2

private theorem outside_hb_eq (x y : Basis W) :
    (fun q : {w : W // w ≠ hWire ∧ w ≠ bWire} => x q.val) =
      (fun q => y q.val) ↔ x aWire = y aWire := by
  constructor
  · intro h
    exact congrFun h ⟨aWire,by decide⟩
  · intro h
    funext q
    rcases wire_cases q.val with hh | ha | hb
    · exact (q.property.1 hh).elim
    · simpa only [ha] using h
    · exact (q.property.2 hb).elim

private theorem cx_hb_zero_column (x : Basis W) :
    (CliffordGate.cx hWire bWire (by decide)).matrix x (zeroWord W) =
      if x = zeroWord W then 1 else 0 := by
  rw [cxGate_matrix_apply]
  simp only [outside_hb_eq, basis_eq_iff]
  generalize eh : x hWire = h
  generalize ea : x aWire = a
  generalize eb : x bWire = b
  fin_cases h <;> fin_cases a <;> fin_cases b <;>
    norm_num [cxMatrix, zeroWord, hWire, aWire, bWire]

private theorem cx_hb_pair_column (x : Basis W) :
    (CliffordGate.cx hWire bWire (by decide)).matrix x (pairFlag hWire aWire) =
      if x = branchPoint 1 then 1 else 0 := by
  rw [cxGate_matrix_apply]
  simp only [outside_hb_eq, basis_eq_iff]
  generalize eh : x hWire = h
  generalize ea : x aWire = a
  generalize eb : x bWire = b
  fin_cases h <;> fin_cases a <;> fin_cases b <;>
    norm_num [cxMatrix, pairFlag, branchPoint, hWire, aWire, bWire] <;> decide

/-- Full zero-input columns of the three nontrivial actual Clifford matrices.
Bell columns reuse the accepted two-gate calculation; GHZ applies its literal
third CX and sums the two already-derived sparse Bell amplitudes. -/
theorem core_column (v : Fin 4) (hv : v ≠ 0) (x : Basis W) :
    coreMatrix v x (zeroWord W) = catKet (zeroWord W) (branchPoint v) x := by
  unfold coreMatrix
  fin_cases v
  · exact (hv rfl).elim
  · change cliffordCircuitMatrix
      (pairWord hWire aWire (by decide) bellWord ++
        [.cx hWire bWire (by decide)]) x (zeroWord W) = _
    have hs : cliffordCircuitMatrix [CliffordGate.cx hWire bWire (by decide)] =
        (CliffordGate.cx hWire bWire (by decide)).matrix := by
      simp [cliffordCircuitMatrix]
    rw [cliffordCircuit_append, hs, Matrix.mul_apply]
    simp_rw [pair_bell_column]
    simp only [catKet, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [cx_hb_zero_column, cx_hb_pair_column]
    simp [catKet, ite_mul, mul_ite]
  · change cliffordCircuitMatrix (pairWord aWire bWire (by decide) bellWord)
      x (zeroWord W) = catKet (zeroWord W) (pairFlag aWire bWire) x
    exact pair_bell_column _ _ _ x
  · change cliffordCircuitMatrix (pairWord bWire hWire (by decide) bellWord)
      x (zeroWord W) = catKet (zeroWord W) (pairFlag bWire hWire) x
    exact pair_bell_column _ _ _ x

theorem core_density_cat (v : Fin 4) (hv : v ≠ 0) :
    circuitZeroDensity (coreWord v) =
      catDensity (zeroWord W) (branchPoint v) (branchPoint_ne_zero v) := by
  apply density_ext
  ext x y
  change ((basisState (zeroWord W)).encode (coreMatrix v) _).matrix x y = _
  rw [SixBirdsBH.Examples.basis_encoded_matrix, core_column v hv x, core_column v hv y]
  rfl

theorem native_zero_state (v : Fin 4) (t : ℕ) (ht : t ≠ 0) :
    nativeState v zeroFlags t = circuitZeroDensity (coreWord v) := by
  rw [nativeState_return v zeroFlags t ht]
  have hz : flagWord (classicalFlags zeroFlags.1 zeroFlags.2) = zeroWord W := by
    funext w
    rcases wire_cases w with rfl | rfl | rfl <;> rfl
  change (basisState (flagWord (classicalFlags zeroFlags.1 zeroFlags.2))).encode
    (coreMatrix v) _ = _
  rw [hz]
  rfl

def radiationDensity (v : Fin 4) (flags : NativeRows.ClassicalCatalog D F) (t : ℕ) :
    Density (Basis (Radiation order t)) :=
  ((nativeState v flags t).reindex (cutBasisEquiv (physicalCut order t))).marginalRight

def radPoint (v : Fin 4) (t : ℕ) : Basis (Radiation order t) :=
  fun r => branchPoint v r.val

def holePoint (v : Fin 4) (t : ℕ) : Basis (Hole order t) :=
  fun h => branchPoint v h.val

private theorem cut_zero (t : ℕ) :
    cutBasisEquiv (physicalCut order t) (zeroWord W) =
      (zeroWord (Radiation order t), zeroWord (Hole order t)) := rfl

private theorem cut_branch (v : Fin 4) (t : ℕ) :
    cutBasisEquiv (physicalCut order t) (branchPoint v) =
      (radPoint v t, holePoint v t) := rfl

/-- Literal actual reduced matrix, including the off-diagonal cat terms exactly
when the two hole branches coincide. Its t=1,2 specializations earn all eight
matrix cases before any entropy or grid table is asserted. -/
theorem zero_radiation_matrix (v : Fin 4) (t : ℕ) (ht : t ≠ 0) :
    (radiationDensity v zeroFlags t).matrix =
      if v = 0 then cross (zeroWord (Radiation order t)) (zeroWord (Radiation order t))
      else (1/2 : ℂ) •
        (cross (zeroWord (Radiation order t)) (zeroWord (Radiation order t)) +
        (if zeroWord (Hole order t) = holePoint v t then
          cross (zeroWord (Radiation order t)) (radPoint v t) else 0) +
        (if holePoint v t = zeroWord (Hole order t) then
          cross (radPoint v t) (zeroWord (Radiation order t)) else 0) +
        cross (radPoint v t) (radPoint v t)) := by
  by_cases hv : v = 0
  · subst v
    rw [if_pos rfl]
    unfold radiationDensity
    rw [native_zero_state 0 t ht]
    change (((basisState (zeroWord W)).encode 1 _).reindex
      (cutBasisEquiv (physicalCut order t))).marginalRight.matrix = _
    rw [density_encode_identity, basisState_reindex, cut_zero,
      ← basisState_tensor, density_tensor_marginal]
    ext i j
    by_cases hi : i = zeroWord (Radiation order t) <;>
      by_cases hj : j = zeroWord (Radiation order t) <;>
        simp [basisState, Density.pure, Matrix.vecMulVec, cross, hi, hj]
  · rw [if_neg hv]
    unfold radiationDensity
    rw [native_zero_state v t ht, core_density_cat v hv, cat_reindex,
      cat_marginal_matrix]
    simp only [cut_zero, cut_branch]

private theorem radiation_one_wire (r : Radiation order 1) : r.val = aWire := by
  rcases wire_cases r.val with hh | ha | hb
  · have hp := r.property
    rw [hh, order_hWire] at hp
    norm_num at hp
  · exact ha
  · have hp := r.property
    rw [hb, order_bWire] at hp
    norm_num at hp

private theorem hole_two_wire (h : Hole order 2) : h.val = hWire := by
  rcases wire_cases h.val with hh | ha | hb
  · exact hh
  · have hp := h.property
    rw [ha, order_aWire] at hp
    norm_num at hp
  · have hp := h.property
    rw [hb, order_bWire] at hp
    norm_num at hp

private theorem rad_one_eq (v : Fin 4) :
    zeroWord (Radiation order 1) = radPoint v 1 ↔ v = 3 := by
  constructor
  · intro he
    have ha := congrFun he ⟨aWire,by decide⟩
    fin_cases v <;>
      norm_num [radPoint, branchPoint, pairFlag, zeroWord, hWire, aWire, bWire,
        Fin.ext_iff] at ha
    all_goals decide
  · intro hv
    subst v
    funext r
    simp [radPoint, branchPoint, pairFlag, radiation_one_wire r, zeroWord,
      hWire, aWire, bWire]

private theorem hole_one_ne (v : Fin 4) :
    zeroWord (Hole order 1) ≠ holePoint v 1 := by
  intro he
  have hb := congrFun he ⟨bWire,by decide⟩
  fin_cases v <;>
    norm_num [holePoint, branchPoint, pairFlag, zeroWord, hWire, aWire, bWire] at hb

private theorem rad_two_ne (v : Fin 4) :
    zeroWord (Radiation order 2) ≠ radPoint v 2 := by
  intro he
  have hb := congrFun he ⟨bWire,by decide⟩
  fin_cases v <;>
    norm_num [radPoint, branchPoint, pairFlag, zeroWord, hWire, aWire, bWire] at hb

private theorem hole_two_eq (v : Fin 4) :
    zeroWord (Hole order 2) = holePoint v 2 ↔ v = 2 := by
  constructor
  · intro he
    have hh := congrFun he ⟨hWire,by decide⟩
    fin_cases v <;>
      norm_num [holePoint, branchPoint, pairFlag, zeroWord, hWire, aWire, bWire,
        Fin.ext_iff] at hh
    all_goals decide
  · intro hv
    subst v
    funext h
    simp [holePoint, branchPoint, pairFlag, hole_two_wire h, zeroWord,
      hWire, aWire, bWire]

theorem radiation_matrix_one (v : Fin 4) :
    (radiationDensity v zeroFlags 1).matrix =
      if v = 0 then cross (zeroWord (Radiation order 1)) (zeroWord (Radiation order 1))
      else (1/2 : ℂ) •
        (cross (zeroWord (Radiation order 1)) (zeroWord (Radiation order 1)) +
          cross (radPoint v 1) (radPoint v 1)) := by
  rw [zero_radiation_matrix v 1 (by decide)]
  simp only [hole_one_ne v, Ne.symm (hole_one_ne v), if_false, add_zero]

theorem radiation_matrix_two (v : Fin 4) :
    (radiationDensity v zeroFlags 2).matrix =
      if v = 0 then cross (zeroWord (Radiation order 2)) (zeroWord (Radiation order 2))
      else (1/2 : ℂ) •
        (cross (zeroWord (Radiation order 2)) (zeroWord (Radiation order 2)) +
        (if v = 2 then cross (zeroWord (Radiation order 2)) (radPoint v 2) else 0) +
        (if v = 2 then cross (radPoint v 2) (zeroWord (Radiation order 2)) else 0) +
        cross (radPoint v 2) (radPoint v 2)) := by
  rw [zero_radiation_matrix v 2 (by decide)]
  have he : holePoint v 2 = zeroWord (Hole order 2) ↔ v = 2 := by
    rw [eq_comm, hole_two_eq]
  simp only [hole_two_eq, he]

private theorem zero_radiation_purity (v : Fin 4) (t : ℕ) (ht : t ≠ 0) :
    purity (radiationDensity v zeroFlags t) =
      if v = 0 then 1 else
        if zeroWord (Radiation order t) = radPoint v t ∨
          zeroWord (Hole order t) = holePoint v t then 1 else 1/2 := by
  by_cases hv : v = 0
  · subst v
    unfold purity
    rw [zero_radiation_matrix 0 t ht]
    simp [cross_mul, trace_cross]
  · rw [if_neg hv]
    unfold radiationDensity
    rw [native_zero_state v t ht, core_density_cat v hv, cat_cut_purity]
    simp only [cut_zero, cut_branch]

theorem radiation_purity_one (v : Fin 4) :
    purity (radiationDensity v zeroFlags 1) =
      if v = 1 ∨ v = 2 then 1/2 else 1 := by
  rw [zero_radiation_purity v 1 (by decide)]
  simp only [rad_one_eq, hole_one_ne, or_false]
  fin_cases v <;> norm_num [Fin.ext_iff]

theorem radiation_purity_two (v : Fin 4) :
    purity (radiationDensity v zeroFlags 2) =
      if v = 1 ∨ v = 3 then 1/2 else 1 := by
  rw [zero_radiation_purity v 2 (by decide)]
  simp only [rad_two_ne, hole_two_eq, false_or]
  fin_cases v <;> norm_num [Fin.ext_iff]

private theorem entropy_of_binary_purity {I : Type*} [Fintype I] [DecidableEq I]
    (rho : Density I) (b : Prop) [Decidable b]
    (hp : purity rho = if b then 1/2 else 1) :
    renyiTwoBits rho = if b then 1 else 0 := by
  rw [renyiTwoBits_eq_purity]
  change -Real.log (purity rho) / Real.log 2 = _
  rw [hp]
  split_ifs
  · rw [show (1/2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
  · simp

theorem zero_entropy_one (v : Fin 4) :
    renyiTwoBits (radiationDensity v zeroFlags 1) =
      if v = 1 ∨ v = 2 then 1 else 0 :=
  entropy_of_binary_purity _ _ (radiation_purity_one v)

theorem zero_entropy_two (v : Fin 4) :
    renyiTwoBits (radiationDensity v zeroFlags 2) =
      if v = 1 ∨ v = 3 then 1 else 0 :=
  entropy_of_binary_purity _ _ (radiation_purity_two v)

/-- Accepted actual Clifford catalog invariance retains ALL four DF flags. -/
theorem radiation_entropy_catalog (v : Fin 4)
    (flags : NativeRows.ClassicalCatalog D F) (t : ℕ) (ht : t ≠ 0) :
    renyiTwoBits (radiationDensity v flags t) =
      renyiTwoBits (radiationDensity v zeroFlags t) := by
  unfold radiationDensity
  rw [native_cut_return v flags t ht, native_cut_return v zeroFlags t ht]
  exact (classical_catalog_entropy flags.1 flags.2 (physicalCut order t) (coreWord v)).trans
    (classical_catalog_entropy zeroFlags.1 zeroFlags.2 (physicalCut order t) (coreWord v)).symm

/-- The retained catalog return is spectral, not merely agreement of one scalar. -/
theorem radiation_charpoly_catalog (v : Fin 4)
    (flags : NativeRows.ClassicalCatalog D F) (t : ℕ) (ht : t ≠ 0) :
    (radiationDensity v flags t).matrix.charpoly =
      (radiationDensity v zeroFlags t).matrix.charpoly := by
  unfold radiationDensity
  rw [native_cut_return v flags t ht, native_cut_return v zeroFlags t ht]
  exact (classical_catalog_charpoly flags.1 flags.2 (physicalCut order t) (coreWord v)).trans
    (classical_catalog_charpoly zeroFlags.1 zeroFlags.2 (physicalCut order t) (coreWord v)).symm

theorem entropy_one (v : Fin 4) (flags : NativeRows.ClassicalCatalog D F) :
    renyiTwoBits (radiationDensity v flags 1) = if v = 1 ∨ v = 2 then 1 else 0 := by
  rw [radiation_entropy_catalog v flags 1 (by decide), zero_entropy_one]

theorem entropy_two (v : Fin 4) (flags : NativeRows.ClassicalCatalog D F) :
    renyiTwoBits (radiationDensity v flags 2) = if v = 1 ∨ v = 3 then 1 else 0 := by
  rw [radiation_entropy_catalog v flags 2 (by decide), zero_entropy_two]

/-- The actual nearest-up j=1 lens, after the earned density/purity/entropy chain. -/
theorem readout_one (v : Fin 4) (flags : NativeRows.ClassicalCatalog D F) :
    readout v (1 : EvaporationClock 3) flags = if v = 1 ∨ v = 2 then 1 else 0 := by
  apply Fin.ext
  change nearestGridIndex 1 (renyiTwoBits (radiationDensity v flags 1)) =
    (if v = 1 ∨ v = 2 then (1 : Fin 4) else 0).val
  rw [entropy_one]
  split_ifs <;> norm_num [nearestGridIndex]

theorem readout_two (v : Fin 4) (flags : NativeRows.ClassicalCatalog D F) :
    readout v (2 : EvaporationClock 3) flags = if v = 1 ∨ v = 3 then 1 else 0 := by
  apply Fin.ext
  change nearestGridIndex 1 (renyiTwoBits (radiationDensity v flags 2)) =
    (if v = 1 ∨ v = 3 then (1 : Fin 4) else 0).val
  rw [entropy_two]
  split_ifs <;> norm_num [nearestGridIndex]

#print axioms zeroFlags
#print axioms branchPoint
#print axioms branchPoint_ne_zero
#print axioms core_column
#print axioms core_density_cat
#print axioms native_zero_state
#print axioms radiationDensity
#print axioms radPoint
#print axioms holePoint
#print axioms zero_radiation_matrix
#print axioms radiation_matrix_one
#print axioms radiation_matrix_two
#print axioms radiation_purity_one
#print axioms radiation_purity_two
#print axioms zero_entropy_one
#print axioms zero_entropy_two
#print axioms radiation_entropy_catalog
#print axioms radiation_charpoly_catalog
#print axioms entropy_one
#print axioms entropy_two
#print axioms readout_one
#print axioms readout_two

end SixBirdsBH.Replica.Wedge
