import SixBirdsBH.Replica.Gravitational.BohrNativeCouplingMoment
import SixBirdsBH.Replica.Gravitational.BohrStreamingDecoder
import SixBirdsBH.Replica.Gravitational.BohrStreamingGateError
import SixBirdsBH.Replica.Gravitational.BohrStreamingWorkspace

/-! Composed end-to-end streaming packet-plus-polar strict `{H, S, T, CX}` decoder on the
selected soft Bohr source. On the single charged layout
`total = n * bohrPacketWires E + 3 * d + (max (2 * d + bohrPacketWires E) (3 * d) - 2)`
wires (charging every encoded radiation packet, fresh zero, memory/environment and clean
work wire, with NO resetting of approximate work wires between steps), one concatenated
strict `{H, S, T, CX}` word achieves arbitrary-reference trace-norm recovery error at most
`ε_tol * traceNorm X` at a deterministic draw-independent clock `N` with probability at
least `1 - 2 / D - (D - 1) / D^2` (`D = 2 ^ d`), together with explicit gate-count,
T-count, depth, and wire bills. -/
noncomputable section
open Filter Matrix Finset MeasureTheory Metric Set SixBirdsQGGR SixBirdsBH.Decoding
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Replica.Scrambling
open scoped BigOperators ENNReal NNReal Matrix Kronecker MatrixOrder ComplexOrder Topology
open scoped Matrix.Norms.L2Operator ComplexInnerProductSpace

namespace SixBirdsBH.Replica.Gravitational

/-! ### 1. Wire-embedding lift of strict `{H, S, T, CX}` words -/

/-- Lift a single strict `{H, S, T, CX}` letter along a wire injection. -/
def liftNativeLetter {W₁ W₂ : Type*} (e : W₁ ↪ W₂) : NativeLetter W₁ → NativeLetter W₂
  | .single g w => .single g (e w)
  | .cx p => .cx ⟨(e p.val.1, e p.val.2), fun h => p.property (e.injective h)⟩

/-- Lift a strict `{H, S, T, CX}` word along a wire injection. -/
def liftNativeWord {W₁ W₂ : Type*} (e : W₁ ↪ W₂) (w : List (NativeLetter W₁)) :
    List (NativeLetter W₂) :=
  w.map (liftNativeLetter e)

theorem liftNativeWord_length {W₁ W₂ : Type*} (e : W₁ ↪ W₂) (w : List (NativeLetter W₁)) :
    (liftNativeWord e w).length = w.length :=
  List.length_map _

theorem liftNativeWord_tcount {W₁ W₂ : Type} (e : W₁ ↪ W₂) (w : List (NativeLetter W₁)) :
    bohrNativeTCount (liftNativeWord e w) = bohrNativeTCount w := by
  unfold bohrNativeTCount liftNativeWord
  rw [List.countP_map]
  congr 1
  funext g
  cases g with
  | single sg _ => cases sg <;> rfl
  | cx _ => rfl

private theorem lift_singleLift_apply {W : Type*} [Fintype W] [DecidableEq W]
    (q : W) (U : CMatrix Qubit Qubit) (f g : Basis W) :
    singleLift q U f g = if ∀ w, w ≠ q → f w = g w then U (f q) (g q) else 0 := by
  change relocate (wireBasisEquiv (singleSplit q))
    (tensorOnSum (relocate unitBasisEquiv.symm U) 1) f g = _
  unfold tensorOnSum
  simp only [relocate, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply,
    wireBasisEquiv, sumBasisEquiv, unitBasisEquiv, singleSplit,
    Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    Equiv.symm_symm]
  have hEq :
      ((fun w : {w : W // w ≠ q} => f w.val) = (fun w : {w : W // w ≠ q} => g w.val)) ↔
        (∀ w, w ≠ q → f w = g w) :=
    ⟨fun h w hw => congrFun h ⟨w, hw⟩, fun h => funext fun w => h w.val w.property⟩
  by_cases h : ∀ w, w ≠ q → f w = g w
  · rw [if_pos h, if_pos (hEq.mpr h), mul_one]
  · rw [if_neg h, if_neg (fun he => h (hEq.mp he)), mul_zero]

private def liftCxMap {W : Type*} [DecidableEq W] (c t : W) (g : Basis W) : Basis W :=
  Function.update g t (g t + g c)

private theorem lift_cx_apply {W : Type*} [Fintype W] [DecidableEq W]
    (c t : W) (hct : c ≠ t) (f g : Basis W) :
    (PlacedGate.cx ⟨(c, t), hct⟩).matrix f g =
      if f = liftCxMap c t g then 1 else 0 := by
  change (CliffordGate.cx c t hct).matrix f g = _
  unfold CliffordGate.matrix tensorOnSum cxWireMatrix cxMatrix
  simp only [relocate, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply,
    wireBasisEquiv, sumBasisEquiv, twoBasisEquiv, pairSplit,
    Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    Bool.false_eq_true, ↓reduceIte, Equiv.symm_symm]
  have hbit (a b : Qubit) : (if a = 0 then b else if b = 0 then (1 : Qubit) else 0) = b + a := by
    fin_cases a <;> fin_cases b <;> rfl
  rw [hbit (g c) (g t)]
  have hiff :
      ((f c = g c ∧ f t = g t + g c) ∧
        (fun w : {w : W // w ≠ c ∧ w ≠ t} => f w.val) =
          (fun w : {w : W // w ≠ c ∧ w ≠ t} => g w.val)) ↔
        f = liftCxMap c t g := by
    constructor
    · rintro ⟨⟨hc, ht⟩, hrest⟩
      funext w
      by_cases hwt : w = t
      · subst hwt; simpa [liftCxMap] using ht
      · by_cases hwc : w = c
        · subst hwc; simpa [liftCxMap, hct] using hc
        · have := congrFun hrest ⟨w, hwc, hwt⟩
          simpa [liftCxMap, hwt] using this
    · intro h
      subst h
      refine ⟨⟨by simp [liftCxMap, hct], by simp [liftCxMap]⟩, ?_⟩
      funext w
      simp [liftCxMap, w.property.2]
  by_cases h : f = liftCxMap c t g
  · obtain ⟨h1, h2⟩ := hiff.mpr h
    rw [if_pos h, if_pos h2, if_pos h1, mul_one]
  · have hnot : ¬((f c = g c ∧ f t = g t + g c) ∧
      (fun w : {w : W // w ≠ c ∧ w ≠ t} => f w.val) =
        (fun w : {w : W // w ≠ c ∧ w ≠ t} => g w.val)) := fun h' => h (hiff.mp h')
    rw [if_neg h]
    by_cases h2 : (fun w : {w : W // w ≠ c ∧ w ≠ t} => f w.val) =
        (fun w : {w : W // w ≠ c ∧ w ≠ t} => g w.val)
    · have h1 : ¬(f c = g c ∧ f t = g t + g c) := fun h1 => hnot ⟨h1, h2⟩
      rw [if_pos h2, if_neg h1, mul_one]
    · rw [if_neg h2, mul_zero]

/-- Basis decomposition induced by a wire split `φ : W₂ ≃ W₁ ⊕ W_rest`. -/
def wireSplitBasisEquiv {W₁ W₂ W_rest : Type*} (φ : W₂ ≃ W₁ ⊕ W_rest) :
    Basis W₂ ≃ Basis W₁ × Basis W_rest :=
  (Equiv.arrowCongr φ (Equiv.refl Qubit)).trans (Equiv.sumArrowEquivProdArrow W₁ W_rest Qubit)

private theorem wireSplitBasisEquiv_symm_apply {W₁ W₂ W_rest : Type*} (φ : W₂ ≃ W₁ ⊕ W_rest)
    (x : Basis W₁) (r : Basis W_rest) (w : W₂) :
    (wireSplitBasisEquiv φ).symm (x, r) w = Sum.elim x r (φ w) := rfl

private theorem nativeLetter_lift_equiv {W₁ W₂ W_rest : Type*}
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    [Fintype W_rest] [DecidableEq W_rest]
    (φ : W₂ ≃ W₁ ⊕ W_rest) (g : NativeLetter W₁) :
    let e : W₁ ↪ W₂ := Function.Embedding.inl.trans φ.symm.toEmbedding
    let Φ := wireSplitBasisEquiv φ
    (liftNativeLetter e g).matrix.submatrix Φ.symm Φ.symm =
      g.matrix ⊗ₖ (1 : CMatrix (Basis W_rest) (Basis W_rest)) := by
  dsimp only
  set e : W₁ ↪ W₂ := Function.Embedding.inl.trans φ.symm.toEmbedding
  set Φ := wireSplitBasisEquiv φ
  ext ⟨x, r⟩ ⟨x', r'⟩
  rw [Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply]
  cases g with
  | single sg i =>
    change (singleLift (e i) sg.toOne.matrix) (Φ.symm (x, r)) (Φ.symm (x', r')) =
      (singleLift i sg.toOne.matrix) x x' * (if r = r' then 1 else 0)
    rw [lift_singleLift_apply, lift_singleLift_apply]
    have hxi : Φ.symm (x, r) (e i) = x i := by
      simp [Φ, e, wireSplitBasisEquiv_symm_apply]
    have hxi' : Φ.symm (x', r') (e i) = x' i := by
      simp [Φ, e, wireSplitBasisEquiv_symm_apply]
    have hiff : (∀ w : W₂, w ≠ e i → Φ.symm (x, r) w = Φ.symm (x', r') w) ↔
        ((∀ j : W₁, j ≠ i → x j = x' j) ∧ r = r') := by
      constructor
      · intro h
        refine ⟨fun j hj => ?_, funext fun k => ?_⟩
        · have := h (e j) (fun heq => hj (e.injective heq))
          simpa [Φ, e, wireSplitBasisEquiv_symm_apply] using this
        · have hne : φ.symm (Sum.inr k) ≠ e i := by
            intro heq
            have h1 := congrArg φ heq
            simp [e] at h1
          have := h (φ.symm (Sum.inr k)) hne
          simpa [Φ, wireSplitBasisEquiv_symm_apply] using this
      · rintro ⟨hx, rfl⟩ w hw
        simp only [Φ, wireSplitBasisEquiv_symm_apply]
        cases hφ : φ w with
        | inl j =>
          have hji : j ≠ i := fun heq => hw (by
            apply φ.injective; simp [e, hφ, heq])
          exact hx j hji
        | inr k => rfl
    rw [hxi, hxi']
    by_cases hrr : r = r'
    · subst hrr
      by_cases hx : ∀ j, j ≠ i → x j = x' j
      · rw [if_pos (hiff.mpr ⟨hx, rfl⟩), if_pos hx, if_pos rfl, mul_one]
      · rw [if_neg (fun h => hx (hiff.mp h).1), if_neg hx, if_pos rfl, mul_one]
    · rw [if_neg (fun h => hrr (hiff.mp h).2), if_neg hrr, mul_zero]
  | cx p =>
    rcases p with ⟨⟨c, t⟩, hct⟩
    change (PlacedGate.cx ⟨(e c, e t), _⟩).matrix (Φ.symm (x, r)) (Φ.symm (x', r')) =
      (PlacedGate.cx ⟨(c, t), hct⟩).matrix x x' * (if r = r' then 1 else 0)
    rw [lift_cx_apply, lift_cx_apply]
    have hiff : Φ.symm (x, r) = liftCxMap (e c) (e t) (Φ.symm (x', r')) ↔
        (x = liftCxMap c t x' ∧ r = r') := by
      constructor
      · intro h
        refine ⟨funext fun j => ?_, funext fun k => ?_⟩
        · have hj := congrFun h (e j)
          by_cases hjt : j = t
          · subst hjt
            simpa [Φ, e, liftCxMap, wireSplitBasisEquiv_symm_apply] using hj
          · have hne : e j ≠ e t := fun heq => hjt (e.injective heq)
            simpa [Φ, e, liftCxMap, hjt, hne, wireSplitBasisEquiv_symm_apply] using hj
        · have hk := congrFun h (φ.symm (Sum.inr k))
          have hne : φ.symm (Sum.inr k) ≠ e t := by
            intro heq; have h1 := congrArg φ heq; simp [e] at h1
          simpa [Φ, liftCxMap, hne, wireSplitBasisEquiv_symm_apply] using hk
      · rintro ⟨hx, rfl⟩
        funext w
        simp only [Φ, liftCxMap, wireSplitBasisEquiv_symm_apply]
        cases hφ : φ w with
        | inl j =>
          by_cases hjt : j = t
          · have hwt : w = e t := φ.injective (by simp [e, hφ, hjt])
            rw [hwt]
            have hxj := congrFun hx t
            simpa [Φ, e, liftCxMap, wireSplitBasisEquiv_symm_apply, hjt] using hxj
          · have hne : w ≠ e t := fun heq => hjt (by
              have h1 := congrArg φ heq; simp [e, hφ] at h1; exact h1)
            have hxj := congrFun hx j
            simp only [liftCxMap, Function.update, hjt, ↓reduceDIte] at hxj
            simp only [Function.update, hne, ↓reduceDIte, wireSplitBasisEquiv_symm_apply, hφ,
              Sum.elim_inl]
            exact hxj
        | inr k =>
          have hne : w ≠ e t := fun heq => by
            have h1 := congrArg φ heq; simp [e, hφ] at h1
          simp only [Function.update, hne, ↓reduceDIte, wireSplitBasisEquiv_symm_apply, hφ,
            Sum.elim_inr]
    by_cases h : x = liftCxMap c t x' ∧ r = r'
    · rw [if_pos (hiff.mpr h), if_pos h.1, if_pos h.2, mul_one]
    · rw [if_neg (fun h' => h (hiff.mp h'))]
      by_cases hx : x = liftCxMap c t x'
      · have hr : r ≠ r' := fun hr => h ⟨hx, hr⟩
        rw [if_pos hx, if_neg hr, mul_zero]
      · rw [if_neg hx, zero_mul]

/-- Lifting any strict `{H, S, T, CX}` word along a wire split factors its unitary matrix
as the tensor product `nativeListMatrix w ⊗ₖ 1` on the untouched wires. -/
theorem nativeListMatrix_lift_equiv {W₁ W₂ W_rest : Type*}
    [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    [Fintype W_rest] [DecidableEq W_rest]
    (φ : W₂ ≃ W₁ ⊕ W_rest) (w : List (NativeLetter W₁)) :
    let e : W₁ ↪ W₂ := Function.Embedding.inl.trans φ.symm.toEmbedding
    let Φ := wireSplitBasisEquiv φ
    (nativeListMatrix (liftNativeWord e w)).submatrix Φ.symm Φ.symm =
      nativeListMatrix w ⊗ₖ (1 : CMatrix (Basis W_rest) (Basis W_rest)) := by
  dsimp only
  set e : W₁ ↪ W₂ := Function.Embedding.inl.trans φ.symm.toEmbedding
  set Φ := wireSplitBasisEquiv φ
  induction w with
  | nil =>
    simp only [liftNativeWord, List.map_nil, nativeListMatrix, placedWordMatrix,
      Matrix.submatrix_one_equiv, Matrix.one_kronecker_one]
  | cons g gs ih =>
    have hL : nativeListMatrix (liftNativeWord e (g :: gs)) =
        nativeListMatrix (liftNativeWord e gs) * (liftNativeLetter e g).matrix := rfl
    have hR : nativeListMatrix (g :: gs) = nativeListMatrix gs * g.matrix := rfl
    rw [hL, hR, ← Matrix.submatrix_mul_equiv _ _ _ Φ.symm, ih,
      nativeLetter_lift_equiv φ g, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-! ### 2. Non-resetting clean-workspace telescoping on a shared whole layout -/

private theorem traceNorm_isometry_conj_le {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : CMatrix α β) (hP : Pᴴ * P = 1) (X : CMatrix β β) :
    traceNorm (P * X * Pᴴ) ≤ traceNorm X := by
  have hG : ∑ _ : Unit, Pᴴ * P ≤ (1 : ℝ) • (1 : CMatrix β β) := by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hP, one_smul]
    exact le_rfl
  have h := bohr_rectangular_kraus_trace_norm_bound (fun _ : Unit => P) zero_le_one hG X
  simpa [krausMap] using h

private theorem traceNorm_submatrix_equiv {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (M : CMatrix β β) :
    traceNorm (M.submatrix e e) = traceNorm M := by
  let P : CMatrix α β := fun a b => if b = e a then 1 else 0
  have hP_unitary : Pᴴ * P = 1 ∧ P * Pᴴ = 1 := by
    constructor
    · ext b₁ b₂
      rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm b₂)]
      · by_cases h : b₁ = b₂
        · subst h; simp [P, Matrix.conjTranspose_apply]
        · simp [P, Matrix.conjTranspose_apply, h]
      · intro a _ ha
        have hne : b₂ ≠ e a := fun heq => ha (by rw [heq, Equiv.symm_apply_apply])
        simp [P, hne]
      · simp
    · ext a₁ a₂
      rw [Matrix.mul_apply, Finset.sum_eq_single (e a₂)]
      · by_cases h : a₁ = a₂
        · subst h; simp [P, Matrix.conjTranspose_apply]
        · have hne : e a₂ ≠ e a₁ := fun heq => h (e.injective heq).symm
          simp [P, Matrix.conjTranspose_apply, h, hne]
      · intro b _ hb
        simp [P, Matrix.conjTranspose_apply, hb]
      · simp
  have hsub : M.submatrix e e = P * M * Pᴴ := by
    ext a₁ a₂
    rw [Matrix.submatrix_apply, Matrix.mul_apply, Finset.sum_eq_single (e a₂)]
    · rw [Matrix.mul_apply, Finset.sum_eq_single (e a₁)]
      · simp [P, Matrix.conjTranspose_apply]
      · intro b _ hb; simp [P, hb]
      · simp
    · intro b _ hb; simp [P, Matrix.conjTranspose_apply, hb]
    · simp
  have hM : M = Pᴴ * (M.submatrix e e) * P := by
    rw [hsub, Matrix.mul_assoc, Matrix.mul_assoc, hP_unitary.1, Matrix.mul_one,
      ← Matrix.mul_assoc, hP_unitary.1, Matrix.one_mul]
  apply le_antisymm
  · rw [hsub]
    exact traceNorm_isometry_conj_le P hP_unitary.1 M
  · conv_lhs => rw [hM]
    have hPh : (Pᴴ)ᴴ * Pᴴ = 1 := by simpa using hP_unitary.2
    simpa using traceNorm_isometry_conj_le Pᴴ hPh (M.submatrix e e)

private theorem traceNorm_unitary_conj_le {α : Type*} [Fintype α] [DecidableEq α]
    (U : CMatrix α α) (hU : Uᴴ * U = 1) (M : CMatrix α α) :
    traceNorm (U * M * Uᴴ) ≤ traceNorm M :=
  traceNorm_isometry_conj_le U hU M

/-- Lifting a unitary `A` on `Basis (Fin q)` to act as `A` on `Fin q` and `1` on
`Fin (q - 2)` and `W_rest` across a wire split `φ : W_tot ≃ BohrWorkSpace q ⊕ W_rest`. -/
def embedIdealBlock {W_tot W_rest : Type*} {q : ℕ}
    [Fintype W_tot] [DecidableEq W_tot] [Fintype W_rest] [DecidableEq W_rest]
    (φ : W_tot ≃ BohrWorkSpace q ⊕ W_rest)
    (A : CMatrix (Basis (Fin q)) (Basis (Fin q))) : CMatrix (Basis W_tot) (Basis W_tot) :=
  let Φ₁ := wireSplitBasisEquiv φ
  let Φ₂ : Basis (BohrWorkSpace q) ≃ Basis (Fin q) × Basis (Fin (q - 2)) :=
    Equiv.sumArrowEquivProdArrow (Fin q) (Fin (q - 2)) Qubit
  let Φ : Basis W_tot ≃ (Basis (Fin q) × Basis (Fin (q - 2))) × Basis W_rest :=
    Φ₁.trans (Φ₂.prodCongr (Equiv.refl _))
  ((A ⊗ₖ (1 : CMatrix (Basis (Fin (q - 2))) (Basis (Fin (q - 2))))) ⊗ₖ
    (1 : CMatrix (Basis W_rest) (Basis W_rest))).submatrix Φ Φ

private theorem embedIdealBlock_isometry {W_tot W_rest : Type*} {q : ℕ}
    [Fintype W_tot] [DecidableEq W_tot] [Fintype W_rest] [DecidableEq W_rest]
    (φ : W_tot ≃ BohrWorkSpace q ⊕ W_rest)
    (A : CMatrix (Basis (Fin q)) (Basis (Fin q))) (hA : Aᴴ * A = 1) :
    (embedIdealBlock φ A)ᴴ * embedIdealBlock φ A = 1 := by
  unfold embedIdealBlock
  dsimp only
  set Φ := (wireSplitBasisEquiv φ).trans
    ((Equiv.sumArrowEquivProdArrow (Fin q) (Fin (q - 2)) Qubit).prodCongr (Equiv.refl _))
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ Φ,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    hA, Matrix.one_mul, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

private theorem embedIdealBlock_apply {W_tot W_rest : Type*} {q : ℕ}
    [Fintype W_tot] [DecidableEq W_tot] [Fintype W_rest] [DecidableEq W_rest]
    (φ : W_tot ≃ BohrWorkSpace q ⊕ W_rest)
    (A : CMatrix (Basis (Fin q)) (Basis (Fin q))) (y z : Basis W_tot) :
    embedIdealBlock φ A y z =
      A (fun i => y (φ.symm (Sum.inl (Sum.inl i)))) (fun i => z (φ.symm (Sum.inl (Sum.inl i)))) *
        (if (fun j => y (φ.symm (Sum.inl (Sum.inr j)))) =
            (fun j => z (φ.symm (Sum.inl (Sum.inr j)))) then 1 else 0) *
        (if (fun w => y (φ.symm (Sum.inr w))) =
            (fun w => z (φ.symm (Sum.inr w))) then 1 else 0) := by
  unfold embedIdealBlock
  rfl

set_option maxHeartbeats 600000 in
/-- One-step clean-workspace compilation error on an embedded block inside a larger wire
layout `W_tot`, assuming ONLY that the ideal state `σ` has the active `q - 2` work wires
in `|0⟩` (i.e. `σ` is supported on the clean-zero subspace of `Fin (q - 2)`). -/
theorem bohr_embedded_workspace_step_error {W_tot W_rest : Type} {q : ℕ}
    [Fintype W_tot] [DecidableEq W_tot] [Fintype W_rest] [DecidableEq W_rest]
    (φ : W_tot ≃ BohrWorkSpace q ⊕ W_rest)
    (A : CMatrix (Basis (Fin q)) (Basis (Fin q)))
    (w : List (NativeLetter (BohrWorkSpace q))) {ε : ℝ}
    (hw : ∀ {R : Type} [Fintype R] [DecidableEq R]
        (X : Matrix (R × Basis (Fin q)) (R × Basis (Fin q)) ℂ),
        let P := (1 : Matrix R R ℂ) ⊗ₖ bohrCleanPrepMatrix q
        let MA := (1 : Matrix R R ℂ) ⊗ₖ A
        let N := (1 : Matrix R R ℂ) ⊗ₖ nativeListMatrix w
        traceNorm (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ) ≤
          (ε / 16) * traceNorm X)
    {R : Type} [Fintype R] [DecidableEq R]
    (ρ σ : CMatrix (R × Basis W_tot) (R × Basis W_tot))
    (hσ_clean : ∀ (r₁ r₂ : R) (y₁ y₂ : Basis W_tot),
      (∃ j : Fin (q - 2), y₁ (φ.symm (Sum.inl (Sum.inr j))) ≠ 0 ∨
                          y₂ (φ.symm (Sum.inl (Sum.inr j))) ≠ 0) →
      σ (r₁, y₁) (r₂, y₂) = 0) :
    let e : BohrWorkSpace q ↪ W_tot := Function.Embedding.inl.trans φ.symm.toEmbedding
    let V : CMatrix (R × Basis W_tot) (R × Basis W_tot) :=
      (1 : CMatrix R R) ⊗ₖ nativeListMatrix (liftNativeWord e w)
    let U : CMatrix (R × Basis W_tot) (R × Basis W_tot) :=
      (1 : CMatrix R R) ⊗ₖ embedIdealBlock φ A
    traceNorm (V * ρ * Vᴴ - U * σ * Uᴴ) ≤ traceNorm (ρ - σ) + (ε / 16) * traceNorm σ := by
  dsimp only
  set e : BohrWorkSpace q ↪ W_tot := Function.Embedding.inl.trans φ.symm.toEmbedding
  set V : CMatrix (R × Basis W_tot) (R × Basis W_tot) :=
    (1 : CMatrix R R) ⊗ₖ nativeListMatrix (liftNativeWord e w)
  set U : CMatrix (R × Basis W_tot) (R × Basis W_tot) :=
    (1 : CMatrix R R) ⊗ₖ embedIdealBlock φ A
  have hsplit : V * ρ * Vᴴ - U * σ * Uᴴ = V * (ρ - σ) * Vᴴ + (V * σ * Vᴴ - U * σ * Uᴴ) := by
    noncomm_ring
  rw [hsplit]
  refine (traceNorm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hV_iso : Vᴴ * V = 1 := by
      dsimp only [V]
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
        Matrix.one_mul, native_list_isometry, Matrix.one_kronecker_one]
    exact traceNorm_unitary_conj_le V hV_iso (ρ - σ)
  · -- Reindex R × Basis W_tot ≃ (R × Basis W_rest) × Basis (BohrWorkSpace q)
    let Φ₁ : Basis W_tot ≃ Basis (BohrWorkSpace q) × Basis W_rest := wireSplitBasisEquiv φ
    let Ψ : (R × Basis W_rest) × Basis (BohrWorkSpace q) ≃ R × Basis W_tot :=
      { toFun := fun p => (p.1.1, Φ₁.symm (p.2, p.1.2))
        invFun := fun p => ((p.1, (Φ₁ p.2).2), (Φ₁ p.2).1)
        left_inv := fun ⟨⟨r, wr⟩, ws⟩ => by simp
        right_inv := fun ⟨r, y⟩ => by simp }
    let R' := R × Basis W_rest
    -- Extract the clean-zero reduced matrix X on R' × Basis (Fin q)
    let X : CMatrix (R' × Basis (Fin q)) (R' × Basis (Fin q)) :=
      fun p₁ p₂ => σ (Ψ (p₁.1, bohrCleanEmbed p₁.2)) (Ψ (p₂.1, bohrCleanEmbed p₂.2))
    let P := (1 : CMatrix R' R') ⊗ₖ bohrCleanPrepMatrix q
    let MA := (1 : CMatrix R' R') ⊗ₖ A
    let N := (1 : CMatrix R' R') ⊗ₖ nativeListMatrix w
    -- Show σ.submatrix Ψ Ψ = P * X * Pᴴ
    have hσ_eq : σ.submatrix Ψ Ψ = P * X * Pᴴ := by
      ext ⟨⟨r₁, wr₁⟩, ws₁⟩ ⟨⟨r₂, wr₂⟩, ws₂⟩
      rw [Matrix.submatrix_apply]
      have hPX : (P * X * Pᴴ) ((r₁, wr₁), ws₁) ((r₂, wr₂), ws₂) =
          if (∀ j : Fin (q - 2), ws₁ (Sum.inr j) = 0) ∧
             (∀ j : Fin (q - 2), ws₂ (Sum.inr j) = 0) then
            X ((r₁, wr₁), fun i => ws₁ (Sum.inl i)) ((r₂, wr₂), fun i => ws₂ (Sum.inl i))
          else 0 := by
        rw [Matrix.mul_apply]
        have hP_entry (a b : R') (u : Basis (BohrWorkSpace q)) (v : Basis (Fin q)) :
            P (a, u) (b, v) = if a = b ∧ u = bohrCleanEmbed v then 1 else 0 := by
          by_cases h1 : a = b <;> by_cases h2 : u = bohrCleanEmbed v <;>
            simp [P, bohrCleanPrepMatrix, h1, h2]
        have hPh_entry (a b : R') (v : Basis (Fin q)) (u : Basis (BohrWorkSpace q)) :
            Pᴴ (a, v) (b, u) = if a = b ∧ u = bohrCleanEmbed v then 1 else 0 := by
          rw [Matrix.conjTranspose_apply, hP_entry]
          by_cases h : b = a ∧ u = bohrCleanEmbed v
          · rw [if_pos h, if_pos ⟨h.1.symm, h.2⟩, star_one]
          · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2⟩), star_zero]
        by_cases h2 : ∀ j : Fin (q - 2), ws₂ (Sum.inr j) = 0
        · let x₂ : Basis (Fin q) := fun i => ws₂ (Sum.inl i)
          have hws₂ : ws₂ = bohrCleanEmbed x₂ := by
            funext s; cases s with | inl i => rfl | inr j => exact h2 j
          rw [Finset.sum_eq_single ((r₂, wr₂), x₂)]
          · rw [hPh_entry, if_pos ⟨rfl, hws₂⟩, mul_one, Matrix.mul_apply]
            by_cases h1 : ∀ j : Fin (q - 2), ws₁ (Sum.inr j) = 0
            · let x₁ : Basis (Fin q) := fun i => ws₁ (Sum.inl i)
              have hws₁ : ws₁ = bohrCleanEmbed x₁ := by
                funext s; cases s with | inl i => rfl | inr j => exact h1 j
              rw [Finset.sum_eq_single ((r₁, wr₁), x₁)]
              · rw [hP_entry, if_pos ⟨rfl, hws₁⟩, one_mul, if_pos ⟨h1, h2⟩]
              · intro ⟨a, v⟩ _ hne
                rw [hP_entry]
                have hf : ¬((r₁, wr₁) = a ∧ ws₁ = bohrCleanEmbed v) := by
                  rintro ⟨rfl, hv⟩
                  apply hne
                  refine Prod.ext rfl (funext fun i => ?_)
                  have := congrFun hv (Sum.inl i)
                  simpa [bohrCleanEmbed, x₁] using this.symm
                rw [if_neg hf, zero_mul]
              · simp
            · rw [if_neg (fun h => h1 h.1)]
              refine Finset.sum_eq_zero fun ⟨a, v⟩ _ => ?_
              rw [hP_entry]
              have hf : ¬((r₁, wr₁) = a ∧ ws₁ = bohrCleanEmbed v) := by
                rintro ⟨_, hv⟩
                exact h1 fun j => by simpa [bohrCleanEmbed] using congrFun hv (Sum.inr j)
              rw [if_neg hf, zero_mul]
          · intro ⟨b, v⟩ _ hne
            rw [hPh_entry]
            have hf : ¬(b = (r₂, wr₂) ∧ ws₂ = bohrCleanEmbed v) := by
              rintro ⟨rfl, hv⟩
              apply hne
              refine Prod.ext rfl (funext fun i => ?_)
              have := congrFun hv (Sum.inl i)
              simpa [bohrCleanEmbed, x₂] using this.symm
            rw [if_neg hf, mul_zero]
          · simp
        · rw [if_neg (fun h => h2 h.2)]
          refine Finset.sum_eq_zero fun ⟨b, v⟩ _ => ?_
          rw [hPh_entry]
          have hf : ¬(b = (r₂, wr₂) ∧ ws₂ = bohrCleanEmbed v) := by
            rintro ⟨_, hv⟩
            exact h2 fun j => by simpa [bohrCleanEmbed] using congrFun hv (Sum.inr j)
          rw [if_neg hf, mul_zero]
      rw [hPX]
      by_cases hclean : (∀ j : Fin (q - 2), ws₁ (Sum.inr j) = 0) ∧
                        (∀ j : Fin (q - 2), ws₂ (Sum.inr j) = 0)
      · rw [if_pos hclean]
        have h1 : bohrCleanEmbed (fun i => ws₁ (Sum.inl i)) = ws₁ := by
          funext s; cases s with | inl i => rfl | inr j => exact (hclean.1 j).symm
        have h2 : bohrCleanEmbed (fun i => ws₂ (Sum.inl i)) = ws₂ := by
          funext s; cases s with | inl i => rfl | inr j => exact (hclean.2 j).symm
        simp only [X, h1, h2]
      · rw [if_neg hclean]
        apply hσ_clean
        rw [not_and_or] at hclean
        rcases hclean with h1 | h2
        · push_neg at h1
          obtain ⟨j, hj⟩ := h1
          refine ⟨j, Or.inl ?_⟩
          simpa [Ψ, Φ₁, wireSplitBasisEquiv_symm_apply] using hj
        · push_neg at h2
          obtain ⟨j, hj⟩ := h2
          refine ⟨j, Or.inr ?_⟩
          simpa [Ψ, Φ₁, wireSplitBasisEquiv_symm_apply] using hj
    -- Show V.submatrix Ψ Ψ = N
    have hV_eq : V.submatrix Ψ Ψ = N := by
      ext ⟨⟨r₁, wr₁⟩, ws₁⟩ ⟨⟨r₂, wr₂⟩, ws₂⟩
      rw [Matrix.submatrix_apply]
      have hΨ1 : Ψ ((r₁, wr₁), ws₁) = (r₁, (wireSplitBasisEquiv φ).symm (ws₁, wr₁)) := rfl
      have hΨ2 : Ψ ((r₂, wr₂), ws₂) = (r₂, (wireSplitBasisEquiv φ).symm (ws₂, wr₂)) := rfl
      rw [hΨ1, hΨ2]
      dsimp only [V, N]
      rw [Matrix.kronecker_apply, Matrix.kronecker_apply, Matrix.one_apply, Matrix.one_apply]
      have hlift := congrFun (congrFun (nativeListMatrix_lift_equiv φ w) (ws₁, wr₁)) (ws₂, wr₂)
      rw [Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply] at hlift
      rw [hlift]
      by_cases hr : r₁ = r₂ <;> by_cases hwr : wr₁ = wr₂ <;> simp [hr, hwr]
    -- Show (U * σ * Uᴴ).submatrix Ψ Ψ = P * (MA * X * MAᴴ) * Pᴴ
    have hU_eq : U.submatrix Ψ Ψ =
        (1 : CMatrix R' R') ⊗ₖ
          ((A ⊗ₖ (1 : CMatrix (Basis (Fin (q - 2))) (Basis (Fin (q - 2))))).submatrix
            (Equiv.sumArrowEquivProdArrow (Fin q) (Fin (q - 2)) Qubit)
            (Equiv.sumArrowEquivProdArrow (Fin q) (Fin (q - 2)) Qubit)) := by
      ext ⟨⟨r₁, wr₁⟩, ws₁⟩ ⟨⟨r₂, wr₂⟩, ws₂⟩
      rw [Matrix.submatrix_apply]
      have hΨ1 : Ψ ((r₁, wr₁), ws₁) = (r₁, (wireSplitBasisEquiv φ).symm (ws₁, wr₁)) := rfl
      have hΨ2 : Ψ ((r₂, wr₂), ws₂) = (r₂, (wireSplitBasisEquiv φ).symm (ws₂, wr₂)) := rfl
      rw [hΨ1, hΨ2]
      dsimp only [U, embedIdealBlock]
      rw [Matrix.kronecker_apply, Matrix.kronecker_apply, Matrix.one_apply, Matrix.one_apply,
        Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply]
      have h1 : ((wireSplitBasisEquiv φ).trans
            ((Equiv.sumArrowEquivProdArrow (Fin q) (Fin (q - 2)) Qubit).prodCongr (Equiv.refl _)))
          ((wireSplitBasisEquiv φ).symm (ws₁, wr₁)) =
          (Equiv.sumArrowEquivProdArrow (Fin q) (Fin (q - 2)) Qubit ws₁, wr₁) := by
        simp
      have h2 : ((wireSplitBasisEquiv φ).trans
            ((Equiv.sumArrowEquivProdArrow (Fin q) (Fin (q - 2)) Qubit).prodCongr (Equiv.refl _)))
          ((wireSplitBasisEquiv φ).symm (ws₂, wr₂)) =
          (Equiv.sumArrowEquivProdArrow (Fin q) (Fin (q - 2)) Qubit ws₂, wr₂) := by
        simp
      rw [h1, h2]
      by_cases hr : r₁ = r₂ <;> by_cases hwr : wr₁ = wr₂ <;> simp [hr, hwr]
    have hUP : U.submatrix Ψ Ψ * P = P * MA := by
      rw [hU_eq]
      dsimp only [P, MA]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      congr 1
      ext ws x
      rw [Matrix.mul_apply, Matrix.mul_apply]
      rw [Finset.sum_eq_single (bohrCleanEmbed x)]
      · rw [bohrCleanPrepMatrix, if_pos rfl, mul_one]
        by_cases hclean : ∀ j : Fin (q - 2), ws (Sum.inr j) = 0
        · let x₁ : Basis (Fin q) := fun i => ws (Sum.inl i)
          have hws : ws = bohrCleanEmbed x₁ := by
            funext s; cases s with | inl i => rfl | inr j => exact hclean j
          rw [Finset.sum_eq_single x₁]
          · simp [bohrCleanPrepMatrix, hws, Matrix.submatrix_apply,
              bohrCleanEmbed, Equiv.sumArrowEquivProdArrow]
          · intro x' _ hx'
            have hne : ws ≠ bohrCleanEmbed x' := fun h => hx' (funext fun i => by
              have := congrFun h (Sum.inl i); simpa [bohrCleanEmbed, x₁] using this.symm)
            simp [bohrCleanPrepMatrix, hne]
          · simp
        · have hR0 : ∑ x' : Basis (Fin q), bohrCleanPrepMatrix q ws x' * A x' x = 0 := by
            refine Finset.sum_eq_zero fun x' _ => ?_
            have hne : ws ≠ bohrCleanEmbed x' := fun h => hclean fun j => by
              simpa [bohrCleanEmbed] using congrFun h (Sum.inr j)
            simp [bohrCleanPrepMatrix, hne]
          rw [hR0]
          simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, Matrix.one_apply,
            Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_mk, bohrCleanEmbed]
          have hne : ws ∘ Sum.inr ≠ (Sum.elim x (fun _ : Fin (q - 2) => (0 : Qubit))) ∘ Sum.inr :=
            fun h => hclean fun j => congrFun h j
          rw [if_neg hne, mul_zero]
      · intro y _ hy
        simp [bohrCleanPrepMatrix, hy]
      · simp
    -- Show traceNorm X = traceNorm σ
    have hX_norm : traceNorm X = traceNorm σ := by
      have hP_iso : Pᴴ * P = 1 := by
        dsimp only [P]
        rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
          Matrix.one_mul, bohr_cleanPrep_isometry, Matrix.one_kronecker_one]
      have h1 : traceNorm (P * X * Pᴴ) ≤ traceNorm X :=
        traceNorm_isometry_conj_le P hP_iso X
      have hX_rec : X = Pᴴ * (P * X * Pᴴ) * P := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hP_iso, Matrix.mul_one, ← Matrix.mul_assoc,
          hP_iso, Matrix.one_mul]
      have h2 : traceNorm X ≤ traceNorm (P * X * Pᴴ) := by
        have hG : ∑ _ : Unit, (Pᴴ)ᴴ * Pᴴ ≤
            (1 : ℝ) • (1 : CMatrix (R' × Basis (BohrWorkSpace q)) (R' × Basis (BohrWorkSpace q))) := by
          simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
            Matrix.conjTranspose_conjTranspose, one_smul]
          -- P * Pᴴ is an orthogonal projection since Pᴴ * P = 1, hence 1 - P * Pᴴ = (1 - P * Pᴴ)ᴴ * (1 - P * Pᴴ) ≥ 0
          rw [← sub_nonneg, Matrix.nonneg_iff_posSemidef]
          have hpp : (P * Pᴴ) * (P * Pᴴ) = P * Pᴴ := by
            rw [Matrix.mul_assoc P Pᴴ (P * Pᴴ), ← Matrix.mul_assoc Pᴴ P Pᴴ, hP_iso, Matrix.one_mul]
          have hproj : (1 - P * Pᴴ)ᴴ * (1 - P * Pᴴ) = 1 - P * Pᴴ := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
              Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
              Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hpp]
            abel
          rw [← hproj]
          exact Matrix.posSemidef_conjTranspose_mul_self (1 - P * Pᴴ)
        conv_lhs => rw [hX_rec]
        have h := bohr_rectangular_kraus_trace_norm_bound (fun _ : Unit => Pᴴ) zero_le_one hG
          (P * X * Pᴴ)
        simpa [krausMap] using h
      rw [← traceNorm_submatrix_equiv Ψ σ, hσ_eq]
      exact le_antisymm h2 h1
    -- Put it together via Ψ
    rw [← traceNorm_submatrix_equiv Ψ (V * σ * Vᴴ - U * σ * Uᴴ)]
    have hmat_eq : (V * σ * Vᴴ - U * σ * Uᴴ).submatrix Ψ Ψ =
        N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ := by
      have hsub_eq : (V * σ * Vᴴ - U * σ * Uᴴ).submatrix Ψ Ψ =
          (V * σ * Vᴴ).submatrix Ψ Ψ - (U * σ * Uᴴ).submatrix Ψ Ψ := rfl
      rw [hsub_eq, ← Matrix.submatrix_mul_equiv _ _ _ Ψ,
        ← Matrix.submatrix_mul_equiv _ _ _ Ψ, ← Matrix.submatrix_mul_equiv _ _ _ Ψ,
        ← Matrix.submatrix_mul_equiv _ _ _ Ψ, ← Matrix.conjTranspose_submatrix,
        ← Matrix.conjTranspose_submatrix, hV_eq, hσ_eq]
      congr 1
      have h1 : U.submatrix Ψ Ψ * (P * X * Pᴴ) * (U.submatrix Ψ Ψ)ᴴ =
          (U.submatrix Ψ Ψ * P) * X * (U.submatrix Ψ Ψ * P)ᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [h1, hUP]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hmat_eq, ← hX_norm]
    exact hw X

/-! ### 3. Whole-layout charged registers and exact ideal streaming-plus-polar channel -/

/-- Explicit bijection `Fin (2 ^ k) ≃ Basis (Fin k)` sending `0` to the all-zeros bitstring. -/
def bohrFinBasisEquiv (k : ℕ) : Fin (2 ^ k) ≃ Basis (Fin k) :=
  let e : Fin (2 ^ k) ≃ Basis (Fin k) :=
    (Fintype.equivFinOfCardEq (by simp [Basis, Qubit] : Fintype.card (Basis (Fin k)) = 2 ^ k)).symm
  (Equiv.swap (0 : Fin (2 ^ k)) (e.symm (fun _ => 0))).trans e

theorem bohrFinBasisEquiv_zero (k : ℕ) :
    bohrFinBasisEquiv k 0 = fun _ => 0 := by
  simp [bohrFinBasisEquiv]

theorem bohrFinBasisEquiv_symm_zero (k : ℕ) :
    (bohrFinBasisEquiv k).symm (fun _ => 0) = 0 :=
  (Equiv.symm_apply_eq _).mpr (bohrFinBasisEquiv_zero k).symm

/-- Charged whole-layout wire bank for `n` packet steps on `d` hole qubits (`D = 2 ^ d`)
with packet width `p_w`: `n * p_w` packet wires, `d` output wires, `2 * d` memory/environment
wires, and `max (2 * d + p_w) (3 * d) - 2` clean work wires. -/
abbrev BohrPacketWires (n p_w : ℕ) := Fin n × Fin p_w
abbrev BohrFinalWires (d : ℕ) := Fin d ⊕ Fin (2 * d)
abbrev BohrWorkBank (d p_w : ℕ) := Fin (max (2 * d + p_w) (3 * d) - 2)
abbrev BohrTotalLayout (n d p_w : ℕ) :=
  BohrPacketWires n p_w ⊕ BohrFinalWires d ⊕ BohrWorkBank d p_w
abbrev BohrGarbageWires (n d p_w : ℕ) :=
  BohrPacketWires n p_w ⊕ Fin (2 * d) ⊕ BohrWorkBank d p_w

/-- Wire-count accounting on `BohrTotalLayout`: matches `bohr_streaming_wire_bill` identically. -/
theorem bohr_total_layout_wire_bill {d : ℕ} (hd : 0 < d) (n : ℕ)
    (E : Fin (2 ^ d) → ℝ) :
    let p_w := bohrPacketWires E
    let final := d + 2 * d
    let data := max (2 * d + p_w) final
    let work := data - 2
    Fintype.card (BohrTotalLayout n d p_w) = d + Fintype.card (BohrGarbageWires n d p_w) ∧
    final + work ≤ 7 * d - 2 ∧
    data + work ≤ 8 * d - 2 := by
  have hbill := bohr_streaming_wire_bill hd n E
  have hcard_tot : Fintype.card (BohrTotalLayout n d (bohrPacketWires E)) =
      n * bohrPacketWires E + (d + 2 * d) +
        (max (2 * d + bohrPacketWires E) (3 * d) - 2) := by
    simp [BohrTotalLayout, BohrPacketWires, BohrFinalWires, BohrWorkBank]
    ring
  have hcard_gar : Fintype.card (BohrGarbageWires n d (bohrPacketWires E)) =
      n * bohrPacketWires E + 2 * d +
        (max (2 * d + bohrPacketWires E) (3 * d) - 2) := by
    simp [BohrGarbageWires, BohrPacketWires, BohrWorkBank]
    ring
  dsimp only
  rw [hcard_tot, hcard_gar]
  have hpe := bohr_polar_environment_width hd
  simp only [hpe] at hbill
  refine ⟨by omega, ?_, ?_⟩
  · simpa [show d + 2 * d = 3 * d by omega] using hbill.2.1
  · simpa [show d + 2 * d = 3 * d by omega] using hbill.2.2

/-- Isometric encoding of a `BohrRadiation E n` sequence into the charged `BohrTotalLayout`
basis, preparing the output, memory, and work banks in `|0⟩`. -/
def bohrEncodeRadiationBasis {d : ℕ} (E : Fin (2 ^ d) → ℝ) (n : ℕ) :
    BohrRadiation E n ↪ Basis (BohrTotalLayout n d (bohrPacketWires E)) where
  toFun r w :=
    match w with
    | Sum.inl (t, b) => bohrFinBasisEquiv (bohrPacketWires E) (bohrPacketEncoding E (r t)) b
    | Sum.inr _ => 0
  inj' r₁ r₂ h := by
    funext t
    apply (bohrPacketEncoding E).injective
    apply (bohrFinBasisEquiv (bohrPacketWires E)).injective
    funext b
    exact congrFun h (Sum.inl (t, b))

/-- The actual charged encoded radiation input channel: executes `bohrRetainedRadiationChannel`
and embeds every arriving frequency packet via `bohrPacketEncoding E` into the `n * p_w`
packet wires, with `output`, `memory`, and `work` initialized to `|0⟩`. -/
def bohrEncodedRadiationChannel {d : ℕ} (E : Fin (2 ^ d) → ℝ)
    (O : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (g Ω : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) :
    KrausFamily (Fin (2 ^ d)) (Basis (BohrTotalLayout n d (bohrPacketWires E))) (Fin (2 ^ d)) where
  op j y i :=
    if h : ∃ r : BohrRadiation E n, bohrEncodeRadiationBasis E n r = y then
      (bohrRetainedRadiationChannel E O g Ω hδ n).op j h.choose i
    else 0
  complete := by
    classical
    let emb := bohrEncodeRadiationBasis E n
    let orig := bohrRetainedRadiationChannel E O g Ω hδ n
    let f (j : Fin (2 ^ d)) :
        CMatrix (Basis (BohrTotalLayout n d (bohrPacketWires E))) (Fin (2 ^ d)) :=
      fun y i => if h : ∃ r, emb r = y then orig.op j h.choose i else 0
    have hV_mul (j : Fin (2 ^ d)) (i₁ i₂ : Fin (2 ^ d)) :
        ((f j)ᴴ * f j) i₁ i₂ = ((orig.op j)ᴴ * orig.op j) i₁ i₂ := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
      · rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hex : ∃ r', emb r' = emb r := ⟨r, rfl⟩
        have hch : hex.choose = r := emb.injective hex.choose_spec
        simp only [f, Matrix.conjTranspose_apply, dif_pos hex, hch]
      · intro y _ hy
        have hno : ¬∃ r, emb r = y := fun ⟨r, hr⟩ => hy (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, hr⟩)
        simp [f, Matrix.conjTranspose_apply, dif_neg hno]
    ext i₁ i₂
    rw [Matrix.sum_apply]
    have hsum : (∑ j : Fin (2 ^ d), ((f j)ᴴ * f j) i₁ i₂) =
        ∑ j : Fin (2 ^ d), ((orig.op j)ᴴ * orig.op j) i₁ i₂ :=
      Finset.sum_congr rfl fun j _ => hV_mul j i₁ i₂
    change (∑ j : Fin (2 ^ d), ((f j)ᴴ * f j) i₁ i₂) = _
    rw [hsum, ← Matrix.sum_apply, orig.complete]

/-- Trace-preserving Kraus family discarding all garbage wires (`packets ⊕ memory ⊕ work`)
and reading the `d`-qubit output bank back as `Fin (2 ^ d)`. -/
def bohrGarbageDiscardKraus (n d p_w : ℕ) :
    KrausFamily (Basis (BohrTotalLayout n d p_w)) (Fin (2 ^ d))
      (Basis (BohrGarbageWires n d p_w)) where
  op gar o y :=
    if y = Sum.elim (fun p => gar (Sum.inl p))
      (Sum.elim (Sum.elim (bohrFinBasisEquiv d o) (fun m => gar (Sum.inr (Sum.inl m))))
        (fun w => gar (Sum.inr (Sum.inr w)))) then 1 else 0
  complete := by
    let φ : BohrTotalLayout n d p_w ≃ Fin d ⊕ BohrGarbageWires n d p_w :=
      { toFun := fun w => match w with
          | Sum.inl p => Sum.inr (Sum.inl p)
          | Sum.inr (Sum.inl (Sum.inl o)) => Sum.inl o
          | Sum.inr (Sum.inl (Sum.inr m)) => Sum.inr (Sum.inr (Sum.inl m))
          | Sum.inr (Sum.inr wk) => Sum.inr (Sum.inr (Sum.inr wk))
        invFun := fun w => match w with
          | Sum.inl o => Sum.inr (Sum.inl (Sum.inl o))
          | Sum.inr (Sum.inl p) => Sum.inl p
          | Sum.inr (Sum.inr (Sum.inl m)) => Sum.inr (Sum.inl (Sum.inr m))
          | Sum.inr (Sum.inr (Sum.inr wk)) => Sum.inr (Sum.inr wk)
        left_inv := fun w => by rcases w with p | (o | m) | wk <;> rfl
        right_inv := fun w => by rcases w with o | p | (m | wk) <;> rfl }
    let target (o : Fin (2 ^ d)) (gar : Basis (BohrGarbageWires n d p_w)) :
        Basis (BohrTotalLayout n d p_w) :=
      Sum.elim (fun p => gar (Sum.inl p))
        (Sum.elim (Sum.elim (bohrFinBasisEquiv d o) (fun m => gar (Sum.inr (Sum.inl m))))
          (fun w => gar (Sum.inr (Sum.inr w))))
    have htarget_eq (o : Fin (2 ^ d)) (gar : Basis (BohrGarbageWires n d p_w)) :
        target o gar = (wireSplitBasisEquiv φ).symm (bohrFinBasisEquiv d o, gar) := by
      funext w
      rcases w with p | (o' | m) | wk <;> rfl
    ext y₁ y₂
    rw [Matrix.sum_apply]
    let pair := wireSplitBasisEquiv φ y₂
    let o₂ : Fin (2 ^ d) := (bohrFinBasisEquiv d).symm pair.1
    let gar₂ : Basis (BohrGarbageWires n d p_w) := pair.2
    have hy₂ : target o₂ gar₂ = y₂ := by
      rw [htarget_eq]
      simp [o₂, gar₂, pair]
    rw [Finset.sum_eq_single gar₂]
    · rw [Matrix.mul_apply, Finset.sum_eq_single o₂]
      · by_cases hy : y₁ = y₂
        · subst hy; simp [Matrix.conjTranspose_apply, target, hy₂]
        · have hne : y₁ ≠ target o₂ gar₂ := by rwa [hy₂]
          simp [Matrix.conjTranspose_apply, target, hne, hy]
      · intro o _ ho
        have hne : y₂ ≠ target o gar₂ := by
          intro heq
          apply ho
          have h1 : (wireSplitBasisEquiv φ) y₂ = (bohrFinBasisEquiv d o, gar₂) := by
            rw [heq, htarget_eq]; simp
          have h2 : pair.1 = bohrFinBasisEquiv d o := congrArg Prod.fst h1
          exact ((Equiv.symm_apply_eq _).mpr h2).symm
        simp [target, hne]
      · simp
    · intro gar _ hgar
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun o _ => ?_
      have hne : y₂ ≠ target o gar := by
        intro heq
        apply hgar
        have h1 : (wireSplitBasisEquiv φ) y₂ = (bohrFinBasisEquiv d o, gar) := by
          rw [heq, htarget_eq]; simp
        exact (congrArg Prod.snd h1).symm
      simp [target, hne]
    · simp

/-- Complete physical channel of executing ONE single strict `{H, S, T, CX}` word `W_total`
on the charged encoded radiation input and discarding all garbage wires. -/
def bohrCompiledStreamingChannel {d : ℕ} (E : Fin (2 ^ d) → ℝ)
    (O : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (g Ω : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (W_total : List (NativeLetter (BohrTotalLayout n d (bohrPacketWires E)))) :
    KrausFamily (Fin (2 ^ d)) (Fin (2 ^ d))
      (Fin (2 ^ d) × Basis (BohrGarbageWires n d (bohrPacketWires E))) where
  op k :=
    (bohrGarbageDiscardKraus n d (bohrPacketWires E)).op k.2 *
      nativeListMatrix W_total *
      (bohrEncodedRadiationChannel E O g Ω hδ n).op k.1
  complete := by
    let Enc := bohrEncodedRadiationChannel E O g Ω hδ n
    let Disc := bohrGarbageDiscardKraus n d (bohrPacketWires E)
    let U := nativeListMatrix W_total
    have hU : Uᴴ * U = 1 := native_list_isometry W_total
    rw [Fintype.sum_prod_type]
    have hinner (j : Fin (2 ^ d)) :
        ∑ gar, (Disc.op gar * U * Enc.op j)ᴴ * (Disc.op gar * U * Enc.op j) =
          (Enc.op j)ᴴ * Enc.op j := by
      have hterm (gar : Basis (BohrGarbageWires n d (bohrPacketWires E))) :
          (Disc.op gar * U * Enc.op j)ᴴ * (Disc.op gar * U * Enc.op j) =
          (Enc.op j)ᴴ * (Uᴴ * ((Disc.op gar)ᴴ * Disc.op gar) * U) * Enc.op j := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [Disc.complete, Matrix.mul_one, hU, Matrix.mul_one]
    change ∑ j : Fin (2 ^ d), ∑ gar,
      (Disc.op gar * U * Enc.op j)ᴴ * (Disc.op gar * U * Enc.op j) = 1
    simp_rw [hinner]
    exact Enc.complete

private def bohrWorkSplitEquiv {a b : ℕ} (hab : a ≤ b) :
    Fin b ≃ Fin a ⊕ Fin (b - a) :=
  (finCongr (Nat.add_sub_of_le hab).symm).trans finSumFinEquiv.symm

/-- Wire split placing `(memory, packet t)` + the first `2d + p_w - 2` work wires as the
active `BohrWorkSpace (2 * d + p_w)` inside `BohrTotalLayout n d p_w`. -/
def bohrPacketStepSplit {n d p_w : ℕ} (t : Fin n) :
    BohrTotalLayout n d p_w ≃
      BohrWorkSpace (2 * d + p_w) ⊕
        (({s : Fin n // s ≠ t} × Fin p_w) ⊕ Fin d ⊕
          Fin ((max (2 * d + p_w) (3 * d) - 2) - (2 * d + p_w - 2))) :=
  let e_work := bohrWorkSplitEquiv (Nat.sub_le_sub_right (le_max_left (2 * d + p_w) (3 * d)) 2)
  { toFun := fun w => match w with
      | Sum.inl (s, b) =>
          if hs : s = t then Sum.inl (Sum.inl (finSumFinEquiv (Sum.inr b)))
          else Sum.inr (Sum.inl (⟨s, hs⟩, b))
      | Sum.inr (Sum.inl (Sum.inl o)) => Sum.inr (Sum.inr (Sum.inl o))
      | Sum.inr (Sum.inl (Sum.inr m)) => Sum.inl (Sum.inl (finSumFinEquiv (Sum.inl m)))
      | Sum.inr (Sum.inr wk) => match e_work wk with
          | Sum.inl w₁ => Sum.inl (Sum.inr w₁)
          | Sum.inr w₂ => Sum.inr (Sum.inr (Sum.inr w₂))
    invFun := fun w => match w with
      | Sum.inl (Sum.inl x) => match finSumFinEquiv.symm x with
          | Sum.inl m => Sum.inr (Sum.inl (Sum.inr m))
          | Sum.inr b => Sum.inl (t, b)
      | Sum.inl (Sum.inr w₁) => Sum.inr (Sum.inr (e_work.symm (Sum.inl w₁)))
      | Sum.inr (Sum.inl (s, b)) => Sum.inl (s.val, b)
      | Sum.inr (Sum.inr (Sum.inl o)) => Sum.inr (Sum.inl (Sum.inl o))
      | Sum.inr (Sum.inr (Sum.inr w₂)) => Sum.inr (Sum.inr (e_work.symm (Sum.inr w₂)))
    left_inv := fun w => by
      rcases w with ⟨s, b⟩ | (o | m) | wk
      · by_cases hs : s = t
        · subst hs; simp
        · simp [hs]
      · rfl
      · simp
      · cases h : e_work wk with
        | inl w₁ =>
          dsimp only; rw [h]; dsimp only
          exact congrArg (Sum.inr ∘ Sum.inr) (by rw [← h, Equiv.symm_apply_apply])
        | inr w₂ =>
          dsimp only; rw [h]; dsimp only
          exact congrArg (Sum.inr ∘ Sum.inr) (by rw [← h, Equiv.symm_apply_apply])
    right_inv := fun w => by
      rcases w with (x | w₁) | (⟨⟨s, hs⟩, b⟩ | (o | w₂))
      · cases h : finSumFinEquiv.symm x with
        | inl m =>
          dsimp only; rw [h]; dsimp only
          exact congrArg (Sum.inl ∘ Sum.inl) (by rw [← h, Equiv.apply_symm_apply])
        | inr b =>
          dsimp only; rw [h]; dsimp only
          rw [dif_pos rfl]
          exact congrArg (Sum.inl ∘ Sum.inl) (by rw [← h, Equiv.apply_symm_apply])
      · simp
      · simp [hs]
      · rfl
      · simp }

/-- Wire split placing `(output, memory)` + the first `3d - 2` work wires as the active
`BohrWorkSpace (3 * d)` inside `BohrTotalLayout n d p_w`. -/
def bohrPolarStepSplit (n d p_w : ℕ) :
    BohrTotalLayout n d p_w ≃
      BohrWorkSpace (3 * d) ⊕
        (BohrPacketWires n p_w ⊕
          Fin ((max (2 * d + p_w) (3 * d) - 2) - (3 * d - 2))) :=
  let e_work := bohrWorkSplitEquiv (Nat.sub_le_sub_right (le_max_right (2 * d + p_w) (3 * d)) 2)
  let e_data : Fin d ⊕ Fin (2 * d) ≃ Fin (3 * d) :=
    finSumFinEquiv.trans (finCongr (by omega))
  { toFun := fun w => match w with
      | Sum.inl p => Sum.inr (Sum.inl p)
      | Sum.inr (Sum.inl om) => Sum.inl (Sum.inl (e_data om))
      | Sum.inr (Sum.inr wk) => match e_work wk with
          | Sum.inl w₁ => Sum.inl (Sum.inr w₁)
          | Sum.inr w₂ => Sum.inr (Sum.inr w₂)
    invFun := fun w => match w with
      | Sum.inl (Sum.inl x) => Sum.inr (Sum.inl (e_data.symm x))
      | Sum.inl (Sum.inr w₁) => Sum.inr (Sum.inr (e_work.symm (Sum.inl w₁)))
      | Sum.inr (Sum.inl p) => Sum.inl p
      | Sum.inr (Sum.inr w₂) => Sum.inr (Sum.inr (e_work.symm (Sum.inr w₂)))
    left_inv := fun w => by
      rcases w with p | om | wk
      · rfl
      · simp
      · cases h : e_work wk with
        | inl w₁ =>
          dsimp only; rw [h]; dsimp only
          exact congrArg (Sum.inr ∘ Sum.inr) (by rw [← h, Equiv.symm_apply_apply])
        | inr w₂ =>
          dsimp only; rw [h]; dsimp only
          exact congrArg (Sum.inr ∘ Sum.inr) (by rw [← h, Equiv.symm_apply_apply])
    right_inv := fun w => by
      rcases w with (x | w₁) | (p | w₂)
      · simp
      · simp
      · rfl
      · simp }

/-- Matrix of a linear isometry equivalence on `EuclideanSpace ℂ α` in the standard basis. -/
private def equivToUnitaryMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) : CMatrix α α :=
  fun y x => U (EuclideanSpace.single x 1) y

private theorem equivToUnitaryMatrix_isometry {α : Type*} [Fintype α] [DecidableEq α]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) :
    (equivToUnitaryMatrix U)ᴴ * equivToUnitaryMatrix U = 1 := by
  ext x₁ x₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hin : ⟪U (EuclideanSpace.single x₁ 1), U (EuclideanSpace.single x₂ 1)⟫ =
      ⟪EuclideanSpace.single x₁ (1 : ℂ), EuclideanSpace.single x₂ 1⟫ :=
    U.inner_map_map _ _
  have hL : ⟪U (EuclideanSpace.single x₁ 1), U (EuclideanSpace.single x₂ 1)⟫ =
      ∑ y : α, (equivToUnitaryMatrix U)ᴴ x₁ y * equivToUnitaryMatrix U y x₂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, equivToUnitaryMatrix, Matrix.conjTranspose_apply, mul_comm]
  have hR : ⟪EuclideanSpace.single x₁ (1 : ℂ), EuclideanSpace.single x₂ 1⟫ =
      if x₁ = x₂ then 1 else 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single_apply]
  rw [← hL, hin, hR]

private theorem equivToUnitaryMatrix_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (U : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (v : EuclideanSpace ℂ α) (y : α) :
    (equivToUnitaryMatrix U *ᵥ (fun x => v x)) y = U v y := by
  have hv : v = ∑ x : α, v x • EuclideanSpace.single x (1 : ℂ) := by
    ext x
    simp [Pi.single_apply]
  have heval (w : EuclideanSpace ℂ α) : w y = ⟪EuclideanSpace.single y (1 : ℂ), w⟫ := by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [heval (U v)]
  conv_rhs => rw [hv]
  rw [map_sum, inner_sum]
  simp only [Matrix.mulVec, dotProduct, equivToUnitaryMatrix, map_smul, inner_smul_right]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← heval (U (EuclideanSpace.single x 1)), mul_comm]

/-- Convert a local unitary matrix on `Fin (2 ^ a) × Fin (2 ^ b)` to `Basis (Fin (a + b))`. -/
private def prodFinToBasisMatrix (a b : ℕ)
    (U : CMatrix (Fin (2 ^ a) × Fin (2 ^ b)) (Fin (2 ^ a) × Fin (2 ^ b))) :
    CMatrix (Basis (Fin (a + b))) (Basis (Fin (a + b))) :=
  let e : Basis (Fin (a + b)) ≃ Fin (2 ^ a) × Fin (2 ^ b) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Qubit)).trans
      ((Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Qubit).trans
        ((bohrFinBasisEquiv a).symm.prodCongr (bohrFinBasisEquiv b).symm))
  U.submatrix e e

private theorem prodFinToBasisMatrix_isometry (a b : ℕ)
    (U : CMatrix (Fin (2 ^ a) × Fin (2 ^ b)) (Fin (2 ^ a) × Fin (2 ^ b)))
    (hU : Uᴴ * U = 1) :
    (prodFinToBasisMatrix a b U)ᴴ * prodFinToBasisMatrix a b U = 1 := by
  unfold prodFinToBasisMatrix
  dsimp only
  set e : Basis (Fin (a + b)) ≃ Fin (2 ^ a) × Fin (2 ^ b) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Qubit)).trans
      ((Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Qubit).trans
        ((bohrFinBasisEquiv a).symm.prodCongr (bohrFinBasisEquiv b).symm))
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e, hU,
    Matrix.submatrix_one_equiv]

/-- Convert a unitary matrix on `Fin (2 ^ d) × Fin ((2 ^ d) ^ 2)` (polar dilation convention)
to `Basis (Fin (3 * d))`. -/
private def polarToBasisMatrix (d : ℕ)
    (U : CMatrix (Fin (2 ^ d) × Fin ((2 ^ d) ^ 2)) (Fin (2 ^ d) × Fin ((2 ^ d) ^ 2))) :
    CMatrix (Basis (Fin (3 * d))) (Basis (Fin (3 * d))) :=
  have h2d : (2 ^ d) ^ 2 = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
  let e : Basis (Fin (3 * d)) ≃ Fin (2 ^ d) × Fin ((2 ^ d) ^ 2) :=
    (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr (by omega : d + 2 * d = 3 * d))).symm
      (Equiv.refl Qubit)).trans
      ((Equiv.sumArrowEquivProdArrow (Fin d) (Fin (2 * d)) Qubit).trans
        ((bohrFinBasisEquiv d).symm.prodCongr ((bohrFinBasisEquiv (2 * d)).symm.trans
          (finCongr h2d.symm))))
  U.submatrix e e

private theorem polarToBasisMatrix_isometry (d : ℕ)
    (U : CMatrix (Fin (2 ^ d) × Fin ((2 ^ d) ^ 2)) (Fin (2 ^ d) × Fin ((2 ^ d) ^ 2)))
    (hU : Uᴴ * U = 1) :
    (polarToBasisMatrix d U)ᴴ * polarToBasisMatrix d U = 1 := by
  unfold polarToBasisMatrix
  dsimp only
  have h2d : (2 ^ d) ^ 2 = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
  set e : Basis (Fin (3 * d)) ≃ Fin (2 ^ d) × Fin ((2 ^ d) ^ 2) :=
    (Equiv.arrowCongr (finSumFinEquiv.trans (finCongr (by omega : d + 2 * d = 3 * d))).symm
      (Equiv.refl Qubit)).trans
      ((Equiv.sumArrowEquivProdArrow (Fin d) (Fin (2 * d)) Qubit).trans
        ((bohrFinBasisEquiv d).symm.prodCongr ((bohrFinBasisEquiv (2 * d)).symm.trans
          (finCongr h2d.symm))))
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e, hU,
    Matrix.submatrix_one_equiv]

/-- Helper: partial-compression Kraus operator after `t ≤ n` exact streaming steps on
`BohrTotalLayout n d p_w`. Packets `< t` are `0`, packets `≥ t` hold the remaining encoded
tail, `output = 0`, `work = 0`, and `memory` holds `memory t`. -/
private def streamPartialOp {d : ℕ} (E : Fin (2 ^ d) → ℝ)
    (O : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (g Ω δ : ℝ) (n : ℕ)
    (memory : ℕ → Fin (2 ^ d) → Fin (2 ^ d) → EuclideanSpace ℂ (Fin (2 ^ (2 * d))))
    (t : ℕ) (ht : t ≤ n) (j : Fin (2 ^ d)) :
    CMatrix (Basis (BohrTotalLayout n d (bohrPacketWires E))) (Fin (2 ^ d)) :=
  fun y i =>
    if (∀ o : Fin d, y (Sum.inr (Sum.inl (Sum.inl o))) = 0) ∧
       (∀ wk : BohrWorkBank d (bohrPacketWires E), y (Sum.inr (Sum.inr wk)) = 0) ∧
       (∀ s : Fin n, s.val < t → ∀ b, y (Sum.inl (s, b)) = 0) then
      if htail : ∃ tail : BohrRadiation E (n - t),
          ∀ s : Fin (n - t), ∀ b,
            y (Sum.inl (⟨t + s.val, by omega⟩, b)) =
              bohrFinBasisEquiv (bohrPacketWires E) (bohrPacketEncoding E (tail s)) b then
        let m : Fin (2 ^ (2 * d)) :=
          (bohrFinBasisEquiv (2 * d)).symm (fun k => y (Sum.inr (Sum.inl (Sum.inr k))))
        ∑ l : Fin (2 ^ d),
          bohrRetainedHoleOp E O g Ω δ (n - t) htail.choose j l * memory t l i m
      else 0
    else 0

private theorem streamPartialOp_zero {d : ℕ} (E : Fin (2 ^ d) → ℝ)
    (O : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (g Ω : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ)
    (memory : ℕ → Fin (2 ^ d) → Fin (2 ^ d) → EuclideanSpace ℂ (Fin (2 ^ (2 * d))))
    (hmem0 : ∀ j i, memory 0 j i = EuclideanSpace.single 0 (if j = i then 1 else 0))
    (j : Fin (2 ^ d)) :
    streamPartialOp E O g Ω δ n memory 0 (Nat.zero_le n) j =
      (bohrEncodedRadiationChannel E O g Ω hδ n).op j := by
  ext y i
  unfold streamPartialOp bohrEncodedRadiationChannel
  dsimp only
  have hiff : (∃ r : BohrRadiation E n, bohrEncodeRadiationBasis E n r = y) ↔
      ((∀ o : Fin d, y (Sum.inr (Sum.inl (Sum.inl o))) = 0) ∧
       (∀ wk : BohrWorkBank d (bohrPacketWires E), y (Sum.inr (Sum.inr wk)) = 0) ∧
       (∀ m : Fin (2 * d), y (Sum.inr (Sum.inl (Sum.inr m))) = 0) ∧
       (∃ tail : BohrRadiation E (n - 0),
          ∀ s : Fin (n - 0), ∀ b,
            y (Sum.inl (⟨0 + s.val, by omega⟩, b)) =
              bohrFinBasisEquiv (bohrPacketWires E) (bohrPacketEncoding E (tail s)) b)) := by
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, ⟨r, fun s b => ?_⟩⟩
      change bohrFinBasisEquiv _ (bohrPacketEncoding E (r ⟨0 + s.val, _⟩)) b = _
      exact congrArg (fun k => bohrFinBasisEquiv _ (bohrPacketEncoding E (r k)) b)
        (Fin.ext (Nat.zero_add s.val))
    · rintro ⟨ho, hwk, hm, ⟨tail, htail⟩⟩
      refine ⟨tail, funext fun w => ?_⟩
      rcases w with ⟨s, b⟩ | (o | m) | wk
      · have hs := (htail ⟨s.val, by omega⟩ b).symm
        simpa [bohrEncodeRadiationBasis] using hs
      · exact (ho o).symm
      · exact (hm m).symm
      · exact (hwk wk).symm
  by_cases hcond : (∀ o : Fin d, y (Sum.inr (Sum.inl (Sum.inl o))) = 0) ∧
      (∀ wk : BohrWorkBank d (bohrPacketWires E), y (Sum.inr (Sum.inr wk)) = 0) ∧
      (∀ s : Fin n, s.val < 0 → ∀ b, y (Sum.inl (s, b)) = 0)
  · rw [if_pos hcond]
    by_cases htail : ∃ tail : BohrRadiation E (n - 0),
        ∀ s : Fin (n - 0), ∀ b,
          y (Sum.inl (⟨0 + s.val, by omega⟩, b)) =
            bohrFinBasisEquiv (bohrPacketWires E) (bohrPacketEncoding E (tail s)) b
    · rw [dif_pos htail]
      by_cases hm0 : ∀ m : Fin (2 * d), y (Sum.inr (Sum.inl (Sum.inr m))) = 0
      · have hex : ∃ r : BohrRadiation E n, bohrEncodeRadiationBasis E n r = y :=
          hiff.mpr ⟨hcond.1, hcond.2.1, hm0, htail⟩
        rw [dif_pos hex]
        have hm_eq : (bohrFinBasisEquiv (2 * d)).symm (fun k => y (Sum.inr (Sum.inl (Sum.inr k)))) = 0 := by
          have hf : (fun k => y (Sum.inr (Sum.inl (Sum.inr k)))) = fun _ => 0 := funext hm0
          rw [hf, bohrFinBasisEquiv_symm_zero]
        rw [hm_eq]
        have htail_eq : htail.choose = hex.choose := by
          funext s
          apply (bohrPacketEncoding E).injective
          apply (bohrFinBasisEquiv (bohrPacketWires E)).injective
          funext b
          have h1 := htail.choose_spec s b
          have h2 := congrFun hex.choose_spec (Sum.inl (s, b))
          dsimp only [bohrEncodeRadiationBasis] at h2
          have hs0 : (⟨0 + s.val, by omega⟩ : Fin n) = s := Fin.ext (by simp)
          rw [← h1, hs0, ← h2]
          rfl
        rw [Finset.sum_eq_single i]
        · rw [hmem0 i i, EuclideanSpace.single_apply, if_pos rfl, if_pos rfl, mul_one, htail_eq]
          rfl
        · intro l _ hl
          rw [hmem0 l i, EuclideanSpace.single_apply, if_pos rfl, if_neg hl, mul_zero]
        · simp
      · have hno : ¬∃ r : BohrRadiation E n, bohrEncodeRadiationBasis E n r = y :=
          fun h => hm0 (hiff.mp h).2.2.1
        rw [dif_neg hno]
        have hm_ne : (bohrFinBasisEquiv (2 * d)).symm (fun k => y (Sum.inr (Sum.inl (Sum.inr k)))) ≠ 0 := by
          intro h0
          apply hm0
          have := (Equiv.symm_apply_eq _).mp h0
          rw [bohrFinBasisEquiv_zero] at this
          intro k; exact congrFun this k
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [hmem0 l i, EuclideanSpace.single_apply, if_neg hm_ne, mul_zero]
    · rw [dif_neg htail]
      have hno : ¬∃ r : BohrRadiation E n, bohrEncodeRadiationBasis E n r = y :=
        fun h => htail (hiff.mp h).2.2.2
      rw [dif_neg hno]
  · rw [if_neg hcond]
    have hno : ¬∃ r : BohrRadiation E n, bohrEncodeRadiationBasis E n r = y := by
      intro h
      obtain ⟨ho, hwk, _, _⟩ := hiff.mp h
      exact hcond ⟨ho, hwk, fun _ hs => (Nat.not_lt_zero _ hs).elim⟩
    rw [dif_neg hno]

private theorem bohrRetainedHoleOp_cast {d : ℕ} (E : Fin (2 ^ d) → ℝ)
    (O : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (g Ω δ : ℝ)
    {a b : ℕ} (hab : a = b) (r : BohrRadiation E a) (r' : BohrRadiation E b)
    (hr : ∀ s : Fin b, r' s = r ⟨s.val, by omega⟩) :
    bohrRetainedHoleOp E O g Ω δ a r = bohrRetainedHoleOp E O g Ω δ b r' := by
  subst hab
  congr 1
  funext s
  exact (hr s).symm

set_option maxHeartbeats 800000 in
private theorem bohr_ideal_step_advance {d : ℕ} (E : Fin (2 ^ d) → ℝ)
    (O : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (g Ω δ : ℝ) (n : ℕ)
    (memory : ℕ → Fin (2 ^ d) → Fin (2 ^ d) → EuclideanSpace ℂ (Fin (2 ^ (2 * d))))
    (unitary : ℕ → EuclideanSpace ℂ (Fin (2 ^ (2 * d)) × Fin (2 ^ bohrPacketWires E)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (2 ^ (2 * d)) × Fin (2 ^ bohrPacketWires E)))
    (hstep : ∀ (t : ℕ) (j i : Fin (2 ^ d)) (b : Fin (2 ^ (2 * d))) (p : Fin (2 ^ bohrPacketWires E)),
      unitary t (bohrPaddedPacket (bohrPacketEncoding E) (bohrPacketSlice
        (finiteEmissionOperations E O g Ω δ) (memory t) j i)) (b, p) =
        if p = 0 then memory (t + 1) j i b else 0)
    (t : Fin n) (j : Fin (2 ^ d)) :
    let U_loc := prodFinToBasisMatrix (2 * d) (bohrPacketWires E)
      (equivToUnitaryMatrix (unitary t.val))
    let U_full := embedIdealBlock (bohrPacketStepSplit (n := n) (d := d) (p_w := bohrPacketWires E) t) U_loc
    U_full * streamPartialOp E O g Ω δ n memory t.val (Nat.le_of_lt t.isLt) j =
      streamPartialOp E O g Ω δ n memory (t.val + 1) t.isLt j := by
  dsimp only
  let p_w := bohrPacketWires E
  let φ := bohrPacketStepSplit (n := n) (d := d) (p_w := p_w) t
  let U_mat := equivToUnitaryMatrix (unitary t.val)
  let U_loc := prodFinToBasisMatrix (2 * d) p_w U_mat
  let U_full := embedIdealBlock φ U_loc
  ext y i
  rw [Matrix.mul_apply]
  -- Decompose U_full y z: U_full only acts on memory (Sum.inr (Sum.inl (Sum.inr ·)))
  -- and packet t (Sum.inl (t, ·)), fixing all other wires!
  let y_m : Fin (2 ^ (2 * d)) := (bohrFinBasisEquiv (2 * d)).symm (fun k => y (Sum.inr (Sum.inl (Sum.inr k))))
  let y_p : Fin (2 ^ p_w) := (bohrFinBasisEquiv p_w).symm (fun b => y (Sum.inl (t, b)))
  let mkZ (m : Fin (2 ^ (2 * d))) (p : Fin (2 ^ p_w)) : Basis (BohrTotalLayout n d p_w) :=
    fun w => match w with
      | Sum.inl (s, b) => if s = t then bohrFinBasisEquiv p_w p b else y (Sum.inl (s, b))
      | Sum.inr (Sum.inl (Sum.inr k)) => bohrFinBasisEquiv (2 * d) m k
      | _ => y w
  have hU_entry (z : Basis (BohrTotalLayout n d p_w)) :
      U_full y z =
        if (∀ o : Fin d, y (Sum.inr (Sum.inl (Sum.inl o))) = z (Sum.inr (Sum.inl (Sum.inl o)))) ∧
           (∀ wk : BohrWorkBank d p_w, y (Sum.inr (Sum.inr wk)) = z (Sum.inr (Sum.inr wk))) ∧
           (∀ s : Fin n, s ≠ t → ∀ b, y (Sum.inl (s, b)) = z (Sum.inl (s, b))) then
          U_mat (y_m, y_p)
            ((bohrFinBasisEquiv (2 * d)).symm (fun k => z (Sum.inr (Sum.inl (Sum.inr k)))),
             (bohrFinBasisEquiv p_w).symm (fun b => z (Sum.inl (t, b))))
        else 0 := by
    dsimp only [U_full]
    rw [embedIdealBlock_apply]
    have hloc (u v : Basis (Fin (2 * d + p_w))) :
        U_loc u v = U_mat
          ((bohrFinBasisEquiv (2 * d)).symm (fun k => u (finSumFinEquiv (Sum.inl k))),
           (bohrFinBasisEquiv p_w).symm (fun b => u (finSumFinEquiv (Sum.inr b))))
          ((bohrFinBasisEquiv (2 * d)).symm (fun k => v (finSumFinEquiv (Sum.inl k))),
           (bohrFinBasisEquiv p_w).symm (fun b => v (finSumFinEquiv (Sum.inr b)))) := rfl
    rw [hloc]
    -- Show equality on active work + rest wires ↔ equality on output, work, and packets s ≠ t
    have hrest_iff :
        (((fun j_w => y (φ.symm (Sum.inl (Sum.inr j_w)))) =
          (fun j_w => z (φ.symm (Sum.inl (Sum.inr j_w))))) ∧
         ((fun w_r => y (φ.symm (Sum.inr w_r))) =
          (fun w_r => z (φ.symm (Sum.inr w_r))))) ↔
        ((∀ o : Fin d, y (Sum.inr (Sum.inl (Sum.inl o))) = z (Sum.inr (Sum.inl (Sum.inl o)))) ∧
         (∀ wk : BohrWorkBank d p_w, y (Sum.inr (Sum.inr wk)) = z (Sum.inr (Sum.inr wk))) ∧
         (∀ s : Fin n, s ≠ t → ∀ b, y (Sum.inl (s, b)) = z (Sum.inl (s, b)))) := by
      constructor
      · rintro ⟨hw₁, hwr⟩
        refine ⟨fun o => ?_, fun wk => ?_, fun s hs b => ?_⟩
        · exact congrFun hwr (Sum.inr (Sum.inl o))
        · cases hφ : φ (Sum.inr (Sum.inr wk)) with
          | inl x =>
            cases x with
            | inl _ =>
              exfalso
              dsimp only [φ, bohrPacketStepSplit, Equiv.coe_fn_mk] at hφ
              cases hwk : bohrWorkSplitEquiv (Nat.sub_le_sub_right (le_max_left (2 * d + p_w) (3 * d)) 2) wk with
              | inl _ => rw [hwk] at hφ; cases hφ
              | inr _ => rw [hwk] at hφ; cases hφ
            | inr j_w =>
              have h1 := congrFun hw₁ j_w
              have h2 : φ.symm (Sum.inl (Sum.inr j_w)) = Sum.inr (Sum.inr wk) :=
                φ.injective (by simp [hφ])
              rwa [h2] at h1
          | inr w_r =>
            have h1 := congrFun hwr w_r
            have h2 : φ.symm (Sum.inr w_r) = Sum.inr (Sum.inr wk) :=
              φ.injective (by simp [hφ])
            rwa [h2] at h1
        · exact congrFun hwr (Sum.inl (⟨s, hs⟩, b))
      · rintro ⟨ho, hwk, hs⟩
        constructor
        · funext j_w
          exact hwk _
        · funext w_r
          rcases w_r with ⟨⟨s, hst⟩, b⟩ | o | w₂
          · exact hs s hst b
          · exact ho o
          · exact hwk _
    have hmem_apply (u : Basis (BohrTotalLayout n d p_w)) :
        (fun k : Fin (2 * d) => u (φ.symm (Sum.inl (Sum.inl (finSumFinEquiv (Sum.inl k)))))) =
          fun k => u (Sum.inr (Sum.inl (Sum.inr k))) := by
      funext k; simp [φ, bohrPacketStepSplit]
    have hpkt_apply (u : Basis (BohrTotalLayout n d p_w)) :
        (fun b : Fin p_w => u (φ.symm (Sum.inl (Sum.inl (finSumFinEquiv (Sum.inr b)))))) =
          fun b => u (Sum.inl (t, b)) := by
      funext b; simp [φ, bohrPacketStepSplit]
    simp only [hmem_apply, hpkt_apply]
    by_cases hcond : (∀ o : Fin d, y (Sum.inr (Sum.inl (Sum.inl o))) = z (Sum.inr (Sum.inl (Sum.inl o)))) ∧
        (∀ wk : BohrWorkBank d p_w, y (Sum.inr (Sum.inr wk)) = z (Sum.inr (Sum.inr wk))) ∧
        (∀ s : Fin n, s ≠ t → ∀ b, y (Sum.inl (s, b)) = z (Sum.inl (s, b)))
    · obtain ⟨h1, h2⟩ := hrest_iff.mpr hcond
      rw [if_pos hcond, if_pos h1, if_pos h2, mul_one, mul_one]
    · have hnot := mt hrest_iff.mp hcond
      rw [if_neg hcond]
      by_cases h1 : (fun j_w => y (φ.symm (Sum.inl (Sum.inr j_w)))) =
          (fun j_w => z (φ.symm (Sum.inl (Sum.inr j_w))))
      · have h2 : (fun w_r => y (φ.symm (Sum.inr w_r))) ≠
            (fun w_r => z (φ.symm (Sum.inr w_r))) := fun h2 => hnot ⟨h1, h2⟩
        rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, mul_zero, zero_mul]
  -- Reduce the sum over z to pairs (m, p) via mkZ
  let embZ : Fin (2 ^ (2 * d)) × Fin (2 ^ p_w) ↪ Basis (BohrTotalLayout n d p_w) :=
    { toFun := fun q => mkZ q.1 q.2
      inj' := fun ⟨m₁, p₁⟩ ⟨m₂, p₂⟩ h => by
        refine Prod.ext ((bohrFinBasisEquiv (2 * d)).injective (funext fun k => ?_))
          ((bohrFinBasisEquiv p_w).injective (funext fun b => ?_))
        · simpa [mkZ] using congrFun h (Sum.inr (Sum.inl (Sum.inr k)))
        · simpa [mkZ] using congrFun h (Sum.inl (t, b)) }
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embZ))]
  · rw [Finset.sum_map]
    have hU_mkZ (q : Fin (2 ^ (2 * d)) × Fin (2 ^ p_w)) : U_full y (embZ q) = U_mat (y_m, y_p) q := by
      rw [hU_entry]
      have hcond : (∀ o, y (Sum.inr (Sum.inl (Sum.inl o))) = embZ q (Sum.inr (Sum.inl (Sum.inl o)))) ∧
          (∀ wk, y (Sum.inr (Sum.inr wk)) = embZ q (Sum.inr (Sum.inr wk))) ∧
          (∀ s, s ≠ t → ∀ b, y (Sum.inl (s, b)) = embZ q (Sum.inl (s, b))) := by
        refine ⟨fun _ => rfl, fun _ => rfl, fun s hs b => ?_⟩
        simp [embZ, mkZ, hs]
      rw [if_pos hcond]
      congr 1
      refine Prod.ext ?_ ?_
      · simp [embZ, mkZ]
      · simp [embZ, mkZ]
    have hsum_eq : ∑ q : Fin (2 ^ (2 * d)) × Fin (2 ^ p_w),
        U_full y (embZ q) *
          streamPartialOp E O g Ω δ n memory t.val (Nat.le_of_lt t.isLt) j (embZ q) i =
        ∑ q : Fin (2 ^ (2 * d)) × Fin (2 ^ p_w),
          U_mat (y_m, y_p) q *
            streamPartialOp E O g Ω δ n memory t.val (Nat.le_of_lt t.isLt) j (embZ q) i :=
      Finset.sum_congr rfl fun q _ => congrArg (· * _) (hU_mkZ q)
    change ∑ q : Fin (2 ^ (2 * d)) × Fin (2 ^ p_w),
        U_full y (embZ q) *
          streamPartialOp E O g Ω δ n memory t.val (Nat.le_of_lt t.isLt) j (embZ q) i = _
    rw [hsum_eq]
    -- Now check whether y satisfies the output/work/earlier-packets/remaining-tail guards
    conv_rhs => unfold streamPartialOp
    dsimp only
    by_cases hbase : (∀ o : Fin d, y (Sum.inr (Sum.inl (Sum.inl o))) = 0) ∧
        (∀ wk : BohrWorkBank d p_w, y (Sum.inr (Sum.inr wk)) = 0) ∧
        (∀ s : Fin n, s.val < t.val → ∀ b, y (Sum.inl (s, b)) = 0)
    · by_cases htail_next : ∃ tail' : BohrRadiation E (n - (t.val + 1)),
          ∀ s : Fin (n - (t.val + 1)), ∀ b,
            y (Sum.inl (⟨t.val + 1 + s.val, by omega⟩, b)) =
              bohrFinBasisEquiv p_w (bohrPacketEncoding E (tail' s)) b
      · -- Main active branch!
        let tail' := htail_next.choose
        have htail'_spec := htail_next.choose_spec
        -- Evaluate streamPartialOp at (embZ (m, p)): nonzero only if p = bohrPacketEncoding E k
        have hterm (m : Fin (2 ^ (2 * d))) (p : Fin (2 ^ p_w)) :
            streamPartialOp E O g Ω δ n memory t.val (Nat.le_of_lt t.isLt) j (embZ (m, p)) i =
              ∑ l : Fin (2 ^ d),
                bohrRetainedHoleOp E O g Ω δ (n - (t.val + 1)) tail' j l *
                  bohrPaddedPacket (bohrPacketEncoding E)
                    (bohrPacketSlice (finiteEmissionOperations E O g Ω δ) (memory t.val) l i)
                    (m, p) := by
          unfold streamPartialOp
          dsimp only
          have hguard : (∀ o, embZ (m, p) (Sum.inr (Sum.inl (Sum.inl o))) = 0) ∧
              (∀ wk, embZ (m, p) (Sum.inr (Sum.inr wk)) = 0) ∧
              (∀ s : Fin n, s.val < t.val → ∀ b, embZ (m, p) (Sum.inl (s, b)) = 0) := by
            refine ⟨hbase.1, hbase.2.1, fun s hs b => ?_⟩
            have hne : s ≠ t := fun heq => by subst heq; omega
            simpa [embZ, mkZ, hne] using hbase.2.2 s hs b
          rw [if_pos hguard]
          by_cases hk : ∃ k : Option (EmissionFrequency E), bohrPacketEncoding E k = p
          · obtain ⟨k, hkp⟩ := hk
            have htail_t : ∃ tail : BohrRadiation E (n - t.val),
                ∀ s : Fin (n - t.val), ∀ b,
                  embZ (m, p) (Sum.inl (⟨t.val + s.val, by omega⟩, b)) =
                    bohrFinBasisEquiv p_w (bohrPacketEncoding E (tail s)) b := by
              let tail_cons : BohrRadiation E (n - t.val) :=
                fun s => if hs0 : s.val = 0 then k
                  else tail' ⟨s.val - 1, by omega⟩
              refine ⟨tail_cons, fun s b => ?_⟩
              by_cases hs0 : s.val = 0
              · have hst : (⟨t.val + s.val, by omega⟩ : Fin n) = t := Fin.ext (by dsimp; omega)
                change mkZ m p (Sum.inl (⟨t.val + s.val, by omega⟩, b)) = _
                rw [hst]
                simp [mkZ, tail_cons, hs0, hkp]
              · have hidx : (⟨t.val + s.val, by omega⟩ : Fin n) =
                    ⟨t.val + 1 + (s.val - 1), by omega⟩ := Fin.ext (by dsimp; omega)
                have hne : (⟨t.val + 1 + (s.val - 1), by omega⟩ : Fin n) ≠ t := fun h => hs0 (by
                  have := congrArg Fin.val h; dsimp at this; omega)
                change mkZ m p (Sum.inl (⟨t.val + s.val, by omega⟩, b)) = _
                rw [hidx]
                simp only [mkZ, hne, ↓reduceIte, tail_cons, hs0, ↓reduceDIte]
                exact htail'_spec ⟨s.val - 1, by omega⟩ b
            rw [dif_pos htail_t]
            have hmem_z : (bohrFinBasisEquiv (2 * d)).symm
                (fun r_k => embZ (m, p) (Sum.inr (Sum.inl (Sum.inr r_k)))) = m := by
              simp [embZ, mkZ]
            rw [hmem_z]
            -- Identify htail_t.choose as Fin.cons k tail' (up to finCongr)
            have hcons_op : bohrRetainedHoleOp E O g Ω δ (n - t.val) htail_t.choose =
                bohrRetainedHoleOp E O g Ω δ (n - (t.val + 1)) tail' *
                  finiteEmissionOperations E O g Ω δ k := by
              have hlen : n - t.val = (n - (t.val + 1)) + 1 := by omega
              let tail_eq : BohrRadiation E ((n - (t.val + 1)) + 1) :=
                fun s => htail_t.choose ⟨s.val, by have := s.isLt; omega⟩
              have htail_eq_cons : tail_eq = Fin.cons (α := fun _ => Option (EmissionFrequency E)) k tail' := by
                funext s
                cases s using Fin.cases with
                | zero =>
                  apply (bohrPacketEncoding E).injective
                  apply (bohrFinBasisEquiv p_w).injective
                  funext b
                  have h1 := htail_t.choose_spec ⟨0, by omega⟩ b
                  have hst : (⟨t.val + 0, by omega⟩ : Fin n) = t := Fin.ext (by simp)
                  simpa [tail_eq, embZ, mkZ, hst, hkp] using h1.symm
                | succ s' =>
                  apply (bohrPacketEncoding E).injective
                  apply (bohrFinBasisEquiv p_w).injective
                  funext b
                  have h1 := htail_t.choose_spec ⟨s'.val + 1, by omega⟩ b
                  have hne : (⟨t.val + (s'.val + 1), by omega⟩ : Fin n) ≠ t := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  have hidx : (⟨t.val + (s'.val + 1), by omega⟩ : Fin n) =
                      ⟨t.val + 1 + s'.val, by omega⟩ := Fin.ext (by dsimp; omega)
                  have h2 := htail'_spec s' b
                  rw [← hidx] at h2
                  simpa [tail_eq, embZ, mkZ, hne, h2] using h1.symm
              have hop_cast : bohrRetainedHoleOp E O g Ω δ (n - t.val) htail_t.choose =
                  bohrRetainedHoleOp E O g Ω δ ((n - (t.val + 1)) + 1) tail_eq :=
                bohrRetainedHoleOp_cast E O g Ω δ hlen htail_t.choose tail_eq (fun _ => rfl)
              rw [hop_cast, htail_eq_cons, bohr_hole_op_cons]
            rw [hcons_op]
            have hpad (l : Fin (2 ^ d)) :
                bohrPaddedPacket (bohrPacketEncoding E)
                  (bohrPacketSlice (finiteEmissionOperations E O g Ω δ) (memory t.val) l i)
                  (m, p) =
                ∑ l' : Fin (2 ^ d),
                  finiteEmissionOperations E O g Ω δ k l l' * memory t.val l' i m := by
              change (∑ k' : Option (EmissionFrequency E),
                if bohrPacketEncoding E k' = p then
                  (bohrPacketSlice (finiteEmissionOperations E O g Ω δ) (memory t.val) l i k') m
                else 0) = _
              rw [Finset.sum_eq_single k]
              · rw [if_pos hkp]
                have heval (w : EuclideanSpace ℂ (Fin (2 ^ (2 * d)))) :
                    w m = ⟪EuclideanSpace.single m (1 : ℂ), w⟫ := by
                  rw [EuclideanSpace.inner_single_left]; simp
                rw [heval, bohrPacketSlice, inner_sum]
                refine Finset.sum_congr rfl fun l' _ => ?_
                rw [inner_smul_right, ← heval]
              · intro k' _ hk'
                have hne : bohrPacketEncoding E k' ≠ p := fun h =>
                  hk' ((bohrPacketEncoding E).injective (h.trans hkp.symm))
                rw [if_neg hne]
              · simp
            simp_rw [hpad, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l' _ => Finset.sum_congr rfl fun l _ => by ring
          · have hno_tail : ¬∃ tail : BohrRadiation E (n - t.val),
                ∀ s : Fin (n - t.val), ∀ b,
                  embZ (m, p) (Sum.inl (⟨t.val + s.val, by omega⟩, b)) =
                    bohrFinBasisEquiv p_w (bohrPacketEncoding E (tail s)) b := by
              rintro ⟨tail, htail⟩
              apply hk
              refine ⟨tail ⟨0, by omega⟩, (bohrFinBasisEquiv p_w).injective (funext fun b => ?_)⟩
              have h1 := htail ⟨0, by omega⟩ b
              have hst : (⟨t.val + 0, by omega⟩ : Fin n) = t := Fin.ext (by simp)
              simpa [embZ, mkZ, hst] using h1.symm
            rw [dif_neg hno_tail]
            refine (Finset.sum_eq_zero fun l _ => ?_).symm
            have hpad0 : bohrPaddedPacket (bohrPacketEncoding E)
                (bohrPacketSlice (finiteEmissionOperations E O g Ω δ) (memory t.val) l i)
                (m, p) = 0 := by
              change (∑ k' : Option (EmissionFrequency E),
                if bohrPacketEncoding E k' = p then
                  (bohrPacketSlice (finiteEmissionOperations E O g Ω δ) (memory t.val) l i k') m
                else 0) = 0
              refine Finset.sum_eq_zero fun k' _ => ?_
              have hne : bohrPacketEncoding E k' ≠ p := fun h => hk ⟨k', h⟩
              rw [if_neg hne]
            rw [hpad0, mul_zero]
        -- Now evaluate ∑ q, U_mat (y_m, y_p) q * hterm q using equivToUnitaryMatrix_mulVec and hstep!
        have hterm_q (q : Fin (2 ^ (2 * d)) × Fin (2 ^ p_w)) :
            streamPartialOp E O g Ω δ n memory t.val (Nat.le_of_lt t.isLt) j (embZ q) i =
              ∑ l : Fin (2 ^ d),
                bohrRetainedHoleOp E O g Ω δ (n - (t.val + 1)) tail' j l *
                  bohrPaddedPacket (bohrPacketEncoding E)
                    (bohrPacketSlice (finiteEmissionOperations E O g Ω δ) (memory t.val) l i) q :=
          hterm q.1 q.2
        have hsum_eval : ∑ q : Fin (2 ^ (2 * d)) × Fin (2 ^ p_w),
            U_mat (y_m, y_p) q *
              streamPartialOp E O g Ω δ n memory t.val (Nat.le_of_lt t.isLt) j (embZ q) i =
            if y_p = 0 then
              ∑ l : Fin (2 ^ d),
                bohrRetainedHoleOp E O g Ω δ (n - (t.val + 1)) tail' j l * memory (t.val + 1) l i y_m
            else 0 := by
          simp_rw [hterm_q, Finset.mul_sum]
          rw [Finset.sum_comm]
          have hlin (l : Fin (2 ^ d)) :
              ∑ q : Fin (2 ^ (2 * d)) × Fin (2 ^ p_w),
                U_mat (y_m, y_p) q *
                  (bohrRetainedHoleOp E O g Ω δ (n - (t.val + 1)) tail' j l *
                    bohrPaddedPacket (bohrPacketEncoding E)
                      (bohrPacketSlice (finiteEmissionOperations E O g Ω δ) (memory t.val) l i) q) =
              bohrRetainedHoleOp E O g Ω δ (n - (t.val + 1)) tail' j l *
                (if y_p = 0 then memory (t.val + 1) l i y_m else 0) := by
            have h1 : ∀ q, U_mat (y_m, y_p) q *
                (bohrRetainedHoleOp E O g Ω δ (n - (t.val + 1)) tail' j l *
                  bohrPaddedPacket (bohrPacketEncoding E)
                    (bohrPacketSlice (finiteEmissionOperations E O g Ω δ) (memory t.val) l i) q) =
                bohrRetainedHoleOp E O g Ω δ (n - (t.val + 1)) tail' j l *
                  (U_mat (y_m, y_p) q *
                    bohrPaddedPacket (bohrPacketEncoding E)
                      (bohrPacketSlice (finiteEmissionOperations E O g Ω δ) (memory t.val) l i) q) :=
              fun _ => by ring
            simp_rw [h1, ← Finset.mul_sum]
            congr 1
            change (U_mat *ᵥ _) (y_m, y_p) = _
            rw [equivToUnitaryMatrix_mulVec, hstep t.val l i y_m y_p]
          simp_rw [hlin]
          by_cases hyp : y_p = 0
          · simp [hyp]
          · simp [hyp]
        rw [hsum_eval]
        -- Compare with RHS
        have hyp_iff : y_p = 0 ↔ ∀ b, y (Sum.inl (t, b)) = 0 := by
          constructor
          · intro h b
            have h1 := (Equiv.symm_apply_eq _).mp h
            rw [bohrFinBasisEquiv_zero] at h1
            exact congrFun h1 b
          · intro h
            have h1 : (fun b => y (Sum.inl (t, b))) = fun _ => 0 := funext h
            rw [show y_p = (bohrFinBasisEquiv p_w).symm (fun b => y (Sum.inl (t, b))) from rfl,
              h1, bohrFinBasisEquiv_symm_zero]
        by_cases hyp : y_p = 0
        · have hguard_next : (∀ o, y (Sum.inr (Sum.inl (Sum.inl o))) = 0) ∧
              (∀ wk, y (Sum.inr (Sum.inr wk)) = 0) ∧
              (∀ s : Fin n, s.val < t.val + 1 → ∀ b, y (Sum.inl (s, b)) = 0) := by
            refine ⟨hbase.1, hbase.2.1, fun s hs b => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | heq
            · exact hbase.2.2 s hlt b
            · have hst : s = t := Fin.ext heq
              subst hst; exact hyp_iff.mp hyp b
          rw [if_pos hyp, if_pos hguard_next, dif_pos htail_next]
        · have hnot_next : ¬((∀ o, y (Sum.inr (Sum.inl (Sum.inl o))) = 0) ∧
              (∀ wk, y (Sum.inr (Sum.inr wk)) = 0) ∧
              (∀ s : Fin n, s.val < t.val + 1 → ∀ b, y (Sum.inl (s, b)) = 0)) := by
            intro h
            exact hyp (hyp_iff.mpr (h.2.2 t (Nat.lt_succ_self t.val)))
          rw [if_neg hyp, if_neg hnot_next]
      · -- Tail after t+1 invalid => both sides 0
        have hzero : ∀ q : Fin (2 ^ (2 * d)) × Fin (2 ^ p_w),
            streamPartialOp E O g Ω δ n memory t.val (Nat.le_of_lt t.isLt) j (embZ q) i = 0 := by
          intro ⟨m, p⟩
          unfold streamPartialOp
          dsimp only
          split_ifs with h1 h2
          · exfalso
            apply htail_next
            refine ⟨fun s => h2.choose ⟨s.val + 1, by omega⟩, fun s b => ?_⟩
            have hidx : (⟨t.val + (s.val + 1), by omega⟩ : Fin n) =
                ⟨t.val + 1 + s.val, by omega⟩ := Fin.ext (by dsimp; omega)
            have hne : (⟨t.val + 1 + s.val, by omega⟩ : Fin n) ≠ t := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hspec := h2.choose_spec ⟨s.val + 1, by omega⟩ b
            rw [hidx] at hspec
            simpa [embZ, mkZ, hne] using hspec
          · rfl
          · rfl
        simp_rw [hzero, mul_zero, Finset.sum_const_zero]
        by_cases hgn : (∀ o, y (Sum.inr (Sum.inl (Sum.inl o))) = 0) ∧
            (∀ wk, y (Sum.inr (Sum.inr wk)) = 0) ∧
            (∀ s : Fin n, s.val < t.val + 1 → ∀ b, y (Sum.inl (s, b)) = 0)
        · rw [if_pos hgn, dif_neg htail_next]
        · rw [if_neg hgn]
    · -- Base guard fails => both sides 0
      have hzero : ∀ q : Fin (2 ^ (2 * d)) × Fin (2 ^ p_w),
          streamPartialOp E O g Ω δ n memory t.val (Nat.le_of_lt t.isLt) j (embZ q) i = 0 := by
        intro ⟨m, p⟩
        unfold streamPartialOp
        dsimp only
        have hfail : ¬((∀ o, embZ (m, p) (Sum.inr (Sum.inl (Sum.inl o))) = 0) ∧
            (∀ wk, embZ (m, p) (Sum.inr (Sum.inr wk)) = 0) ∧
            (∀ s : Fin n, s.val < t.val → ∀ b, embZ (m, p) (Sum.inl (s, b)) = 0)) := by
          rintro ⟨ho, hwk, hs⟩
          apply hbase
          refine ⟨ho, hwk, fun s hst b => ?_⟩
          have hne : s ≠ t := fun h => by subst h; omega
          simpa [embZ, mkZ, hne] using hs s hst b
        rw [if_neg hfail]
      simp_rw [hzero, mul_zero, Finset.sum_const_zero]
      have hfail_next : ¬((∀ o, y (Sum.inr (Sum.inl (Sum.inl o))) = 0) ∧
          (∀ wk, y (Sum.inr (Sum.inr wk)) = 0) ∧
          (∀ s : Fin n, s.val < t.val + 1 → ∀ b, y (Sum.inl (s, b)) = 0)) := fun h =>
        hbase ⟨h.1, h.2.1, fun s hst b => h.2.2 s (Nat.lt_succ_of_lt hst) b⟩
      rw [if_neg hfail_next]
  · intro z _ hz
    have hU0 : embedIdealBlock φ U_loc y z = 0 := by
      change U_full y z = 0
      rw [hU_entry]
      have hnot : ¬((∀ o, y (Sum.inr (Sum.inl (Sum.inl o))) = z (Sum.inr (Sum.inl (Sum.inl o)))) ∧
          (∀ wk, y (Sum.inr (Sum.inr wk)) = z (Sum.inr (Sum.inr wk))) ∧
          (∀ s, s ≠ t → ∀ b, y (Sum.inl (s, b)) = z (Sum.inl (s, b)))) := by
        rintro ⟨ho, hwk, hs⟩
        apply hz
        refine Finset.mem_map.mpr ⟨((bohrFinBasisEquiv (2 * d)).symm (fun k => z (Sum.inr (Sum.inl (Sum.inr k)))),
          (bohrFinBasisEquiv p_w).symm (fun b => z (Sum.inl (t, b)))), Finset.mem_univ _, ?_⟩
        funext w
        rcases w with ⟨s, b⟩ | (o | k) | wk
        · by_cases hst : s = t
          · subst hst; simp [embZ, mkZ]
          · simpa [embZ, mkZ, hst] using hs s hst b
        · exact ho o
        · simp [embZ, mkZ]
        · exact hwk wk
      rw [if_neg hnot]
    dsimp only [U_loc, U_mat, p_w] at hU0
    rw [hU0, zero_mul]

private theorem bohrRetainedHoleOp_zero {d : ℕ} (E : Fin (2 ^ d) → ℝ)
    (O : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (g Ω δ : ℝ)
    (m : ℕ) (hm : m = 0) (r : BohrRadiation E m) :
    bohrRetainedHoleOp E O g Ω δ m r = 1 := by
  subst hm; rfl

set_option maxHeartbeats 800000 in
/-- After all `n` exact packet compression steps, applying the `3d`-qubit polar dilation
unitary on `(output, memory)` and discarding all garbage wires equals the direct
polar-decoded memory channel `M.comp C_pol` on every finite reference `Fin r` and every
matrix input `X`. -/
private theorem bohr_ideal_polar_discard_eq {d : ℕ} (E : Fin (2 ^ d) → ℝ)
    (O : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (g Ω δ : ℝ) (n : ℕ)
    (memory : ℕ → Fin (2 ^ d) → Fin (2 ^ d) → EuclideanSpace ℂ (Fin (2 ^ (2 * d))))
    (C_pol : KrausFamily (Fin ((2 ^ d) ^ 2)) (Fin (2 ^ d)) (Option (Fin ((2 ^ d) ^ 2 - 2 ^ d))))
    (U_pol : EuclideanSpace ℂ (Fin (2 ^ d) × Fin ((2 ^ d) ^ 2)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (2 ^ d) × Fin ((2 ^ d) ^ 2)))
    (env : Option (Fin ((2 ^ d) ^ 2 - 2 ^ d)) ↪ Fin ((2 ^ d) ^ 2))
    (hU_pol : ∀ i o k, U_pol (EuclideanSpace.single (0, i) 1) (o, env k) = C_pol.op k o i)
    (hU_zero : ∀ i o p, p ∉ Set.range env → U_pol (EuclideanSpace.single (0, i) 1) (o, p) = 0)
    (M_chan : KrausFamily (Fin (2 ^ d)) (Fin ((2 ^ d) ^ 2)) (Fin (2 ^ d)))
    (hM_op : ∀ j m i, M_chan.op j m i =
      memory n j i (finCongr (by rw [← pow_mul, mul_comm] : (2 ^ d) ^ 2 = 2 ^ (2 * d)) m))
    (r : ℕ) (X : Matrix (Fin r × Fin (2 ^ d)) (Fin r × Fin (2 ^ d)) ℂ) :
    let p_w := bohrPacketWires E
    let U_pol_full := embedIdealBlock (bohrPolarStepSplit n d p_w)
      (polarToBasisMatrix d (equivToUnitaryMatrix U_pol))
    let Disc := bohrGarbageDiscardKraus n d p_w
    let K_ideal : Fin (2 ^ d) × Basis (BohrGarbageWires n d p_w) →
        CMatrix (Fin (2 ^ d)) (Fin (2 ^ d)) :=
      fun k => Disc.op k.2 * U_pol_full * streamPartialOp E O g Ω δ n memory n le_rfl k.1
    krausMap (fun k => (1 : CMatrix (Fin r) (Fin r)) ⊗ₖ K_ideal k) X =
      krausMap ((M_chan.comp C_pol).withReference (Fin r)).op X := by
  dsimp only
  set p_w := bohrPacketWires E
  set U_pol_mat := equivToUnitaryMatrix U_pol
  set U_pol_full := embedIdealBlock (bohrPolarStepSplit n d p_w)
    (polarToBasisMatrix d U_pol_mat)
  set Disc := bohrGarbageDiscardKraus n d p_w
  have h2d : (2 ^ d) ^ 2 = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
  -- Evaluate K_ideal (j, gar) explicitly!
  have hK_eval (j : Fin (2 ^ d)) (gar : Basis (BohrGarbageWires n d p_w)) :
      Disc.op gar * U_pol_full * streamPartialOp E O g Ω δ n memory n le_rfl j =
        if (∀ p, gar (Sum.inl p) = 0) ∧ (∀ wk, gar (Sum.inr (Sum.inr wk)) = 0) then
          let m_gar : Fin ((2 ^ d) ^ 2) :=
            finCongr h2d.symm ((bohrFinBasisEquiv (2 * d)).symm (fun k => gar (Sum.inr (Sum.inl k))))
          if hk : ∃ k, env k = m_gar then C_pol.op hk.choose * M_chan.op j else 0
        else 0 := by
    ext o i
    let y_gar : Basis (BohrTotalLayout n d p_w) :=
      Sum.elim (fun p => gar (Sum.inl p))
        (Sum.elim (Sum.elim (bohrFinBasisEquiv d o) (fun m => gar (Sum.inr (Sum.inl m))))
          (fun w => gar (Sum.inr (Sum.inr w))))
    have hD_mul : (Disc.op gar * U_pol_full * streamPartialOp E O g Ω δ n memory n le_rfl j) o i =
        (U_pol_full * streamPartialOp E O g Ω δ n memory n le_rfl j) y_gar i := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single y_gar]
      · simp [Disc, bohrGarbageDiscardKraus, y_gar]
      · intro y _ hy; simp [Disc, bohrGarbageDiscardKraus, y_gar, hy]
      · simp
    rw [hD_mul, Matrix.mul_apply]
    -- Evaluate streamPartialOp at n: supported ONLY on packets = 0, output = 0, work = 0!
    let mkMem (m : Fin (2 ^ (2 * d))) : Basis (BohrTotalLayout n d p_w) :=
      Sum.elim (fun _ => 0)
        (Sum.elim (Sum.elim (fun _ => 0) (bohrFinBasisEquiv (2 * d) m)) (fun _ => 0))
    have hS_eval (z : Basis (BohrTotalLayout n d p_w)) :
        streamPartialOp E O g Ω δ n memory n le_rfl j z i =
          if (∀ p, z (Sum.inl p) = 0) ∧
             (∀ o', z (Sum.inr (Sum.inl (Sum.inl o'))) = 0) ∧
             (∀ wk, z (Sum.inr (Sum.inr wk)) = 0) then
            memory n j i ((bohrFinBasisEquiv (2 * d)).symm (fun k => z (Sum.inr (Sum.inl (Sum.inr k)))))
          else 0 := by
      unfold streamPartialOp
      dsimp only
      have hpkt_iff : (∀ s : Fin n, s.val < n → ∀ b, z (Sum.inl (s, b)) = 0) ↔
          (∀ p : BohrPacketWires n p_w, z (Sum.inl p) = 0) :=
        ⟨fun h ⟨s, b⟩ => h s s.isLt b, fun h s _ b => h (s, b)⟩
      by_cases h1 : (∀ p, z (Sum.inl p) = 0) ∧
          (∀ o', z (Sum.inr (Sum.inl (Sum.inl o'))) = 0) ∧
          (∀ wk, z (Sum.inr (Sum.inr wk)) = 0)
      · have hguard : (∀ o', z (Sum.inr (Sum.inl (Sum.inl o'))) = 0) ∧
            (∀ wk, z (Sum.inr (Sum.inr wk)) = 0) ∧
            (∀ s : Fin n, s.val < n → ∀ b, z (Sum.inl (s, b)) = 0) :=
          ⟨h1.2.1, h1.2.2, hpkt_iff.mpr h1.1⟩
        have htail : ∃ tail : BohrRadiation E (n - n),
            ∀ s : Fin (n - n), ∀ b,
              z (Sum.inl (⟨n + s.val, by omega⟩, b)) =
                bohrFinBasisEquiv p_w (bohrPacketEncoding E (tail s)) b :=
          ⟨fun s => False.elim (by have := s.isLt; omega),
           fun s => False.elim (by have := s.isLt; omega)⟩
        rw [if_pos h1, if_pos hguard, dif_pos htail]
        have hop1 : bohrRetainedHoleOp E O g Ω δ (n - n) htail.choose = 1 :=
          bohrRetainedHoleOp_zero E O g Ω δ (n - n) (Nat.sub_self n) htail.choose
        rw [hop1]
        simp [Matrix.one_apply]
      · rw [if_neg h1]
        have hfail : ¬((∀ o', z (Sum.inr (Sum.inl (Sum.inl o'))) = 0) ∧
            (∀ wk, z (Sum.inr (Sum.inr wk)) = 0) ∧
            (∀ s : Fin n, s.val < n → ∀ b, z (Sum.inl (s, b)) = 0)) := fun h =>
          h1 ⟨hpkt_iff.mp h.2.2, h.1, h.2.1⟩
        rw [if_neg hfail]
    -- Reduce sum over z to mkMem m (m : Fin (2 ^ (2 * d)))
    let embM : Fin (2 ^ (2 * d)) ↪ Basis (BohrTotalLayout n d p_w) :=
      { toFun := mkMem
        inj' := fun m₁ m₂ h => (bohrFinBasisEquiv (2 * d)).injective (funext fun k => by
          simpa [mkMem] using congrFun h (Sum.inr (Sum.inl (Sum.inr k)))) }
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embM))]
    · rw [Finset.sum_map]
      -- Evaluate U_pol_full y_gar (mkMem m)
      have hU_mem (m : Fin (2 ^ (2 * d))) :
          U_pol_full y_gar (embM m) =
            if (∀ p, gar (Sum.inl p) = 0) ∧ (∀ wk, gar (Sum.inr (Sum.inr wk)) = 0) then
              U_pol_mat (o, finCongr h2d.symm ((bohrFinBasisEquiv (2 * d)).symm (fun k => gar (Sum.inr (Sum.inl k)))))
                (0, finCongr h2d.symm m)
            else 0 := by
        dsimp only [U_pol_full]
        rw [embedIdealBlock_apply]
        have hloc (u v : Basis (Fin (3 * d))) :
            polarToBasisMatrix d U_pol_mat u v = U_pol_mat
              ((bohrFinBasisEquiv d).symm (fun i_d : Fin d =>
                u ((finSumFinEquiv.trans (finCongr (by omega : d + 2 * d = 3 * d))) (Sum.inl i_d))),
               finCongr h2d.symm ((bohrFinBasisEquiv (2 * d)).symm (fun i_m : Fin (2 * d) =>
                u ((finSumFinEquiv.trans (finCongr (by omega : d + 2 * d = 3 * d))) (Sum.inr i_m)))))
              ((bohrFinBasisEquiv d).symm (fun i_d : Fin d =>
                v ((finSumFinEquiv.trans (finCongr (by omega : d + 2 * d = 3 * d))) (Sum.inl i_d))),
               finCongr h2d.symm ((bohrFinBasisEquiv (2 * d)).symm (fun i_m : Fin (2 * d) =>
                v ((finSumFinEquiv.trans (finCongr (by omega : d + 2 * d = 3 * d))) (Sum.inr i_m))))) := rfl
        rw [hloc]
        have hcond_iff :
            (((fun j_w => y_gar ((bohrPolarStepSplit n d p_w).symm (Sum.inl (Sum.inr j_w)))) =
              (fun j_w => embM m ((bohrPolarStepSplit n d p_w).symm (Sum.inl (Sum.inr j_w))))) ∧
             ((fun w_r => y_gar ((bohrPolarStepSplit n d p_w).symm (Sum.inr w_r))) =
              (fun w_r => embM m ((bohrPolarStepSplit n d p_w).symm (Sum.inr w_r))))) ↔
            ((∀ p, gar (Sum.inl p) = 0) ∧ (∀ wk, gar (Sum.inr (Sum.inr wk)) = 0)) := by
          constructor
          · rintro ⟨hw₁, hwr⟩
            refine ⟨fun p => ?_, fun wk => ?_⟩
            · exact congrFun hwr (Sum.inl p)
            · cases hφ : bohrPolarStepSplit n d p_w (Sum.inr (Sum.inr wk)) with
              | inl x =>
                cases x with
                | inl _ =>
                  exfalso
                  dsimp only [bohrPolarStepSplit, Equiv.coe_fn_mk] at hφ
                  cases hwk : bohrWorkSplitEquiv (Nat.sub_le_sub_right (le_max_right (2 * d + p_w) (3 * d)) 2) wk with
                  | inl _ => rw [hwk] at hφ; cases hφ
                  | inr _ => rw [hwk] at hφ; cases hφ
                | inr j_w =>
                  have h1 := congrFun hw₁ j_w
                  have h2 : (bohrPolarStepSplit n d p_w).symm (Sum.inl (Sum.inr j_w)) =
                      Sum.inr (Sum.inr wk) := (bohrPolarStepSplit n d p_w).injective (by simp [hφ])
                  simpa [h2, y_gar, embM] using h1
              | inr w_r =>
                have h1 := congrFun hwr w_r
                have h2 : (bohrPolarStepSplit n d p_w).symm (Sum.inr w_r) =
                    Sum.inr (Sum.inr wk) := (bohrPolarStepSplit n d p_w).injective (by simp [hφ])
                simpa [h2, y_gar, embM] using h1
          · rintro ⟨hp, hwk⟩
            constructor
            · funext j_w
              exact hwk _
            · funext w_r
              rcases w_r with p | w₂
              · exact hp p
              · exact hwk _
        have harg_y1 : (fun i_d : Fin d =>
            y_gar ((bohrPolarStepSplit n d p_w).symm (Sum.inl (Sum.inl
              ((finSumFinEquiv.trans (finCongr (by omega : d + 2 * d = 3 * d))) (Sum.inl i_d)))))) =
            bohrFinBasisEquiv d o := by
          funext i_d; simp [bohrPolarStepSplit, y_gar]
        have harg_y2 : (fun i_m : Fin (2 * d) =>
            y_gar ((bohrPolarStepSplit n d p_w).symm (Sum.inl (Sum.inl
              ((finSumFinEquiv.trans (finCongr (by omega : d + 2 * d = 3 * d))) (Sum.inr i_m)))))) =
            fun k => gar (Sum.inr (Sum.inl k)) := by
          funext i_m; simp [bohrPolarStepSplit, y_gar]
        have harg_z1 : (fun i_d : Fin d =>
            embM m ((bohrPolarStepSplit n d p_w).symm (Sum.inl (Sum.inl
              ((finSumFinEquiv.trans (finCongr (by omega : d + 2 * d = 3 * d))) (Sum.inl i_d)))))) =
            fun _ => 0 := by
          funext i_d; simp [bohrPolarStepSplit, embM, mkMem]
        have harg_z2 : (fun i_m : Fin (2 * d) =>
            embM m ((bohrPolarStepSplit n d p_w).symm (Sum.inl (Sum.inl
              ((finSumFinEquiv.trans (finCongr (by omega : d + 2 * d = 3 * d))) (Sum.inr i_m)))))) =
            bohrFinBasisEquiv (2 * d) m := by
          funext i_m; simp [bohrPolarStepSplit, embM, mkMem]
        simp only [harg_y1, harg_y2, harg_z1, harg_z2, Equiv.symm_apply_apply,
          bohrFinBasisEquiv_symm_zero]
        by_cases hc : (∀ p, gar (Sum.inl p) = 0) ∧ (∀ wk, gar (Sum.inr (Sum.inr wk)) = 0)
        · obtain ⟨h1, h2⟩ := hcond_iff.mpr hc
          rw [if_pos hc, if_pos h1, if_pos h2, mul_one, mul_one]
        · have hnot := mt hcond_iff.mp hc
          rw [if_neg hc]
          by_cases h1 : (fun j_w => y_gar ((bohrPolarStepSplit n d p_w).symm (Sum.inl (Sum.inr j_w)))) =
              (fun j_w => embM m ((bohrPolarStepSplit n d p_w).symm (Sum.inl (Sum.inr j_w))))
          · have h2 : (fun w_r => y_gar ((bohrPolarStepSplit n d p_w).symm (Sum.inr w_r))) ≠
                (fun w_r => embM m ((bohrPolarStepSplit n d p_w).symm (Sum.inr w_r))) :=
              fun h2 => hnot ⟨h1, h2⟩
            rw [if_pos h1, if_neg h2, mul_zero]
          · rw [if_neg h1, mul_zero, zero_mul]
      have hS_mem (m : Fin (2 ^ (2 * d))) :
          streamPartialOp E O g Ω δ n memory n le_rfl j (embM m) i = memory n j i m := by
        rw [hS_eval]
        have h1 : (∀ p, embM m (Sum.inl p) = 0) ∧
            (∀ o', embM m (Sum.inr (Sum.inl (Sum.inl o'))) = 0) ∧
            (∀ wk, embM m (Sum.inr (Sum.inr wk)) = 0) := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
        rw [if_pos h1]
        simp [embM, mkMem]
      simp_rw [hU_mem, hS_mem]
      by_cases hc : (∀ p, gar (Sum.inl p) = 0) ∧ (∀ wk, gar (Sum.inr (Sum.inr wk)) = 0)
      · rw [if_pos hc]
        simp_rw [if_pos hc]
        set m_gar : Fin ((2 ^ d) ^ 2) :=
          finCongr h2d.symm ((bohrFinBasisEquiv (2 * d)).symm (fun k => gar (Sum.inr (Sum.inl k))))
        by_cases hk : ∃ k, env k = m_gar
        · rw [dif_pos hk, Matrix.mul_apply]
          have he : Equiv.sum_comp (finCongr h2d) (fun m : Fin (2 ^ (2 * d)) =>
              U_pol_mat (o, m_gar) (0, finCongr h2d.symm m) * memory n j i m) = _ := rfl
          rw [← (finCongr h2d).sum_comp]
          refine Finset.sum_congr rfl fun m' _ => ?_
          have hfin : finCongr h2d.symm (finCongr h2d m') = m' := Fin.ext rfl
          rw [hfin, ← hM_op j m' i]
          congr 1
          let k := hk.choose
          have hk_eq : env k = m_gar := hk.choose_spec
          change U_pol (EuclideanSpace.single (0, m') 1) (o, m_gar) = C_pol.op k o m'
          rw [← hk_eq, hU_pol]
        · rw [dif_neg hk]
          refine Finset.sum_eq_zero fun m _ => ?_
          have h0 : U_pol_mat (o, m_gar) (0, finCongr h2d.symm m) = 0 :=
            hU_zero (finCongr h2d.symm m) o m_gar (by rintro ⟨k, hk'⟩; exact hk ⟨k, hk'⟩)
          rw [h0, zero_mul]
      · simp_rw [if_neg hc]
        simp
    · intro z _ hz
      have hS0 : streamPartialOp E O g Ω δ n memory n le_rfl j z i = 0 := by
        rw [hS_eval]
        have hnot : ¬((∀ p, z (Sum.inl p) = 0) ∧
            (∀ o', z (Sum.inr (Sum.inl (Sum.inl o'))) = 0) ∧
            (∀ wk, z (Sum.inr (Sum.inr wk)) = 0)) := by
          rintro ⟨hp, ho, hwk⟩
          apply hz
          refine Finset.mem_map.mpr
            ⟨(bohrFinBasisEquiv (2 * d)).symm (fun k => z (Sum.inr (Sum.inl (Sum.inr k)))),
             Finset.mem_univ _, ?_⟩
          funext w
          rcases w with p | (o' | k) | wk
          · exact (hp p).symm
          · exact (ho o').symm
          · simp [embM, mkMem]
          · exact (hwk wk).symm
        rw [if_neg hnot]
      rw [hS0, mul_zero]
  -- Now compare the two Kraus sums over (j, gar) vs (j, k_pol)
  unfold krausMap
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  let embGar : Option (Fin ((2 ^ d) ^ 2 - 2 ^ d)) ↪ Basis (BohrGarbageWires n d p_w) :=
    { toFun := fun k =>
        Sum.elim (fun _ => 0)
          (Sum.elim (bohrFinBasisEquiv (2 * d) (finCongr h2d (env k))) (fun _ => 0))
      inj' := fun k₁ k₂ h => by
        apply env.injective
        apply (finCongr h2d).injective
        apply (bohrFinBasisEquiv (2 * d)).injective
        funext b
        simpa using congrFun h (Sum.inr (Sum.inl b)) }
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embGar))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [hK_eval]
    have hc : (∀ p, embGar k (Sum.inl p) = 0) ∧ (∀ wk, embGar k (Sum.inr (Sum.inr wk)) = 0) :=
      ⟨fun _ => rfl, fun _ => rfl⟩
    rw [if_pos hc]
    have hm_eq : finCongr h2d.symm
        ((bohrFinBasisEquiv (2 * d)).symm (fun b => embGar k (Sum.inr (Sum.inl b)))) = env k := by
      simp [embGar]
    have hex : ∃ k', env k' = finCongr h2d.symm
        ((bohrFinBasisEquiv (2 * d)).symm (fun b => embGar k (Sum.inr (Sum.inl b)))) :=
      ⟨k, hm_eq.symm⟩
    have hch : hex.choose = k := env.injective (hex.choose_spec.trans hm_eq)
    rw [dif_pos hex, hch]
    rfl
  · intro gar _ hgar
    dsimp only
    rw [hK_eval]
    by_cases hc : (∀ p, gar (Sum.inl p) = 0) ∧ (∀ wk, gar (Sum.inr (Sum.inr wk)) = 0)
    · rw [if_pos hc]
      have hno : ¬∃ k, env k = finCongr h2d.symm
          ((bohrFinBasisEquiv (2 * d)).symm (fun b => gar (Sum.inr (Sum.inl b)))) := by
        rintro ⟨k, hk⟩
        apply hgar
        refine Finset.mem_map.mpr ⟨k, Finset.mem_univ k, ?_⟩
        funext w
        rcases w with p | b | wk
        · exact (hc.1 p).symm
        · have h1 := congrArg (finCongr h2d) hk
          have hfin : finCongr h2d (finCongr h2d.symm
              ((bohrFinBasisEquiv (2 * d)).symm (fun b => gar (Sum.inr (Sum.inl b))))) =
              (bohrFinBasisEquiv (2 * d)).symm (fun b => gar (Sum.inr (Sum.inl b))) := Fin.ext rfl
          rw [hfin] at h1
          have h2 := congrArg (bohrFinBasisEquiv (2 * d)) h1
          rw [Equiv.apply_symm_apply] at h2
          exact congrFun h2 b
        · exact (hc.2 wk).symm
      rw [dif_neg hno]
      simp
    · rw [if_neg hc]
      simp

/-! ### 4. Deterministic fixed-source compiled streaming-plus-polar theorem -/

set_option maxHeartbeats 1200000 in
/-- For any fixed simple `2^d`-level Bohr source (`d ≥ 1`) with excited population bounded by
`η` at tick `n` such that `2 * (1 - √(1 - η)) + η ≤ ε_tol / 2`, there exists ONE single
concatenated strict `{H, S, T, CX}` word `W_total` on the exact charged `BohrTotalLayout`
(using one universal constant `C > 0` independent of `d, n, ε_tol, E, O`) whose physical
channel on `bohrEncodedRadiationChannel` + garbage discard has arbitrary-reference trace-norm
error `≤ ε_tol * traceNorm X`, with explicit gate-count, T-count, and wire bills. -/
theorem bohr_streaming_compiled_hstcx_receiver :
    ∃ C : ℝ, 0 < C ∧
    ∀ {d : ℕ}, 0 < d →
      ∀ (E : Fin (2 ^ d) → ℝ)
        (O : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) (g Ω : ℝ) {δ η ε_tol : ℝ}
        (hδ : 0 ≤ δ), Function.Injective E →
        ∀ (ground : Fin (2 ^ d)) (n : ℕ),
        0 ≤ η → η < 1 → 0 < ε_tol → ε_tol ≤ 1 →
        2 * (1 - Real.sqrt (1 - η)) + η ≤ ε_tol / 2 →
        (∀ i, bohrExcitedPopulation ground
          (bohrTickDensity E O g Ω hδ (SixBirdsBH.Evaporation.basisState i) n) ≤ η) →
      let p_w := bohrPacketWires E
      let q_pkt := 2 * d + p_w
      let q_pol := 3 * d
      let ε_step := min 1 (8 * ε_tol / ((n : ℝ) + 1))
      let B_pkt : ℕ := 92 * q_pkt ^ 2 * 4 ^ q_pkt
      let A_pkt : ℕ := 8 * q_pkt * 4 ^ q_pkt
      let T_pkt : ℕ := 28 * q_pkt ^ 2 * 4 ^ q_pkt
      let ζ_pkt : ℝ := ε_step / (32 * max (A_pkt : ℝ) 1)
      let L_pkt : ℝ := C * (1 + Real.log (1 / ζ_pkt)) ^ bohrNativeExponent
      let B_pol : ℕ := 92 * q_pol ^ 2 * 4 ^ q_pol
      let A_pol : ℕ := 8 * q_pol * 4 ^ q_pol
      let T_pol : ℕ := 28 * q_pol ^ 2 * 4 ^ q_pol
      let ζ_pol : ℝ := ε_step / (32 * max (A_pol : ℝ) 1)
      let L_pol : ℝ := C * (1 + Real.log (1 / ζ_pol)) ^ bohrNativeExponent
      ∃ W_total : List (NativeLetter (BohrTotalLayout n d p_w)),
        (W_total.length : ℝ) ≤
          (n : ℝ) * (4 * ((B_pkt : ℝ) + (A_pkt : ℝ) * L_pkt)) +
            4 * ((B_pol : ℝ) + (A_pol : ℝ) * L_pol) ∧
        (bohrNativeTCount W_total : ℝ) ≤
          (n : ℝ) * ((T_pkt : ℝ) + (A_pkt : ℝ) * L_pkt) +
            ((T_pol : ℝ) + (A_pol : ℝ) * L_pol) ∧
        ∀ (r : ℕ) (X : Matrix (Fin r × Fin (2 ^ d)) (Fin r × Fin (2 ^ d)) ℂ),
          traceNorm (krausMap
            ((bohrCompiledStreamingChannel E O g Ω hδ n W_total).withReference (Fin r)).op X - X) ≤
            ε_tol * traceNorm X := by
  obtain ⟨C, hC, hcomp⟩ := bohr_streaming_workspace_hstcx_compile
  refine ⟨C, hC, ?_⟩
  intro d hd E O g Ω δ η ε_tol hδ hs ground n hη₀ hη₁ hε₀ hε₁ hPol hPop
  dsimp only
  set p_w := bohrPacketWires E
  set q_pkt := 2 * d + p_w
  set q_pol := 3 * d
  set ε_step := min 1 (8 * ε_tol / ((n : ℝ) + 1))
  have hεs_pos : 0 < ε_step := lt_min zero_lt_one (by positivity)
  have hεs_le1 : ε_step ≤ 1 := min_le_left _ _
  have hεs_le : ε_step / 16 ≤ ε_tol / (2 * ((n : ℝ) + 1)) := by
    have h1 : ε_step ≤ 8 * ε_tol / ((n : ℝ) + 1) := min_le_right _ _
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc
      ε_step / 16 ≤ (8 * ε_tol / ((n : ℝ) + 1)) / 16 := by linarith
      _ = ε_tol / (2 * ((n : ℝ) + 1)) := by field_simp [hn1.ne']; ring
  have hq_pkt : 0 < q_pkt := by omega
  have hq_pol : 0 < q_pol := by omega
  -- 1. Obtain exact streaming sequence (memory, unitary) and polar dilation (C_pol, U_pol)
  have hB : Fintype.card (Fin (2 ^ d)) ^ 2 ≤ 2 ^ (2 * d) := by
    rw [Fintype.card_fin, ← pow_mul, Nat.mul_comm]
  obtain ⟨memory, unitary, hmem0, hstep, hGram⟩ :=
    bohr_streaming_sequence E O g Ω δ hB (0 : Fin (2 ^ (2 * d))) (0 : Fin (2 ^ p_w))
      (bohrPacketEncoding E)
  have h2d : (2 ^ d) ^ 2 = 2 ^ (2 * d) := by rw [← pow_mul, mul_comm]
  let original := bohrRetainedRadiationChannel E O g Ω hδ n
  let M_op (j : Fin (2 ^ d)) : CMatrix (Fin ((2 ^ d) ^ 2)) (Fin (2 ^ d)) :=
    fun m i => memory n j i (finCongr h2d m)
  have hM_gram (j : Fin (2 ^ d)) :
      (M_op j)ᴴ * M_op j = (original.op j)ᴴ * original.op j := by
    ext i₁ i₂
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [M_op, Matrix.conjTranspose_apply]
    rw [(finCongr h2d).sum_comp (fun m' =>
      star (memory n j i₁ m') * memory n j i₂ m')]
    have hG := hGram n j i₁ j i₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at hG
    simpa only [dotProduct, Pi.star_apply, original, bohrRetainedRadiationChannel,
      bohrRadiationVector, Matrix.conjTranspose_apply, mul_comm] using hG
  let M_chan : KrausFamily (Fin (2 ^ d)) (Fin ((2 ^ d) ^ 2)) (Fin (2 ^ d)) :=
    { op := M_op
      complete := by
        simp_rw [hM_gram]
        exact original.complete }
  obtain ⟨hlo_orig, hhi_orig⟩ := bohr_retained_ground_gram E O g Ω hδ hs ground n hPop
  have hM_ground_gram : (M_chan.op ground)ᴴ * M_chan.op ground =
      (original.op ground)ᴴ * original.op ground := hM_gram ground
  have hlo : (1 - η) • (1 : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℂ) ≤
      (M_chan.op ground)ᴴ * M_chan.op ground := by rwa [hM_ground_gram]
  have hhi : (M_chan.op ground)ᴴ * M_chan.op ground ≤ 1 := by rwa [hM_ground_gram]
  obtain ⟨C_pol, U_pol, hU_pol, hU_zero, hPol_err⟩ :=
    bohr_polar_dilated_decoder_error hη₀ hη₁ ground M_chan hlo hhi
  -- 2. Compile each of the n packet steps and the final polar step via bohr_streaming_workspace_hstcx_compile
  have hstep_compile (t : Fin n) :
      let A_t := prodFinToBasisMatrix (2 * d) p_w (equivToUnitaryMatrix (unitary t.val))
      let B_pkt : ℕ := 92 * q_pkt ^ 2 * 4 ^ q_pkt
      let A_pkt : ℕ := 8 * q_pkt * 4 ^ q_pkt
      let T_pkt : ℕ := 28 * q_pkt ^ 2 * 4 ^ q_pkt
      let ζ_pkt : ℝ := ε_step / (32 * max (A_pkt : ℝ) 1)
      let L_pkt : ℝ := C * (1 + Real.log (1 / ζ_pkt)) ^ bohrNativeExponent
      ∃ w_t : List (NativeLetter (BohrWorkSpace q_pkt)),
        (w_t.length : ℝ) ≤ 4 * ((B_pkt : ℝ) + (A_pkt : ℝ) * L_pkt) ∧
        (bohrNativeTCount w_t : ℝ) ≤ (T_pkt : ℝ) + (A_pkt : ℝ) * L_pkt ∧
        ∀ {R : Type} [Fintype R] [DecidableEq R]
          (X : Matrix (R × Basis (Fin q_pkt)) (R × Basis (Fin q_pkt)) ℂ),
          let P := (1 : Matrix R R ℂ) ⊗ₖ bohrCleanPrepMatrix q_pkt
          let MA := (1 : Matrix R R ℂ) ⊗ₖ A_t
          let N := (1 : Matrix R R ℂ) ⊗ₖ nativeListMatrix w_t
          traceNorm (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ) ≤
            (ε_step / 16) * traceNorm X := by
    dsimp only
    let A_t := prodFinToBasisMatrix (2 * d) p_w (equivToUnitaryMatrix (unitary t.val))
    let A_bit : Matrix (BohrBitWord q_pkt) (BohrBitWord q_pkt) ℂ :=
      A_t.submatrix bohrBitEquiv.symm bohrBitEquiv.symm
    have hA_t : A_tᴴ * A_t = 1 :=
      prodFinToBasisMatrix_isometry (2 * d) p_w _ (equivToUnitaryMatrix_isometry (unitary t.val))
    have hA_bit : A_bitᴴ * A_bit = 1 := by
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ bohrBitEquiv.symm,
        hA_t, Matrix.submatrix_one_equiv]
    obtain ⟨out, hlen, hT, herr⟩ := hcomp hq_pkt A_bit hA_bit ε_step hεs_pos hεs_le1
    have hback : A_bit.submatrix bohrBitEquiv bohrBitEquiv = A_t := by
      ext x y; simp [A_bit]
    refine ⟨out, hlen, hT, fun X => ?_⟩
    simpa only [hback] using (herr X).1
  choose w_step hw_len hw_T hw_err using hstep_compile
  -- Compile polar step
  let A_pol_mat := polarToBasisMatrix d (equivToUnitaryMatrix U_pol)
  let A_pol_bit : Matrix (BohrBitWord q_pol) (BohrBitWord q_pol) ℂ :=
    A_pol_mat.submatrix bohrBitEquiv.symm bohrBitEquiv.symm
  have hA_pol_mat : A_pol_matᴴ * A_pol_mat = 1 :=
    polarToBasisMatrix_isometry d _ (equivToUnitaryMatrix_isometry U_pol)
  have hA_pol_bit : A_pol_bitᴴ * A_pol_bit = 1 := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ bohrBitEquiv.symm,
      hA_pol_mat, Matrix.submatrix_one_equiv]
  obtain ⟨w_pol, hpol_len, hpol_T, hpol_err_raw⟩ :=
    hcomp hq_pol A_pol_bit hA_pol_bit ε_step hεs_pos hεs_le1
  have hpol_err : ∀ {R : Type} [Fintype R] [DecidableEq R]
      (X : Matrix (R × Basis (Fin q_pol)) (R × Basis (Fin q_pol)) ℂ),
      let P := (1 : Matrix R R ℂ) ⊗ₖ bohrCleanPrepMatrix q_pol
      let MA := (1 : Matrix R R ℂ) ⊗ₖ A_pol_mat
      let N := (1 : Matrix R R ℂ) ⊗ₖ nativeListMatrix w_pol
      traceNorm (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ) ≤
        (ε_step / 16) * traceNorm X := by
    intro R _ _ X
    have hback : A_pol_bit.submatrix bohrBitEquiv bohrBitEquiv = A_pol_mat := by
      ext x y; simp [A_pol_bit]
    simpa only [hback] using (hpol_err_raw X).1
  -- 3. Lift all n + 1 words into BohrTotalLayout and concatenate chronologically!
  let emb_step (t : Fin n) : BohrWorkSpace q_pkt ↪ BohrTotalLayout n d p_w :=
    Function.Embedding.inl.trans (bohrPacketStepSplit (n := n) (d := d) (p_w := p_w) t).symm.toEmbedding
  let emb_pol : BohrWorkSpace q_pol ↪ BohrTotalLayout n d p_w :=
    Function.Embedding.inl.trans (bohrPolarStepSplit n d p_w).symm.toEmbedding
  let lifted_steps : ℕ → List (NativeLetter (BohrTotalLayout n d p_w)) :=
    Nat.rec [] (fun t acc => if ht : t < n then acc ++ liftNativeWord (emb_step ⟨t, ht⟩) (w_step ⟨t, ht⟩) else acc)
  let W_pkt_all : List (NativeLetter (BohrTotalLayout n d p_w)) := lifted_steps n
  let W_pol_lifted : List (NativeLetter (BohrTotalLayout n d p_w)) := liftNativeWord emb_pol w_pol
  let W_total : List (NativeLetter (BohrTotalLayout n d p_w)) := W_pkt_all ++ W_pol_lifted
  -- Length and T-count bounds by induction on k ≤ n
  have hlifted_bills : ∀ k : ℕ, k ≤ n →
      ((lifted_steps k).length : ℝ) ≤
        (k : ℝ) * (4 * ((92 * q_pkt ^ 2 * 4 ^ q_pkt : ℕ) +
          (8 * q_pkt * 4 ^ q_pkt : ℕ) *
            (C * (1 + Real.log (1 / (ε_step / (32 * max ((8 * q_pkt * 4 ^ q_pkt : ℕ) : ℝ) 1)))) ^
              bohrNativeExponent))) ∧
      (bohrNativeTCount (lifted_steps k) : ℝ) ≤
        (k : ℝ) * (((28 * q_pkt ^ 2 * 4 ^ q_pkt : ℕ) : ℝ) +
          (8 * q_pkt * 4 ^ q_pkt : ℕ) *
            (C * (1 + Real.log (1 / (ε_step / (32 * max ((8 * q_pkt * 4 ^ q_pkt : ℕ) : ℝ) 1)))) ^
              bohrNativeExponent)) := by
    intro k
    induction k with
    | zero => intro _; simp [lifted_steps, bohrNativeTCount]
    | succ k ih =>
      intro hk
      obtain ⟨hl, hT⟩ := ih (Nat.le_of_lt hk)
      have hrec : lifted_steps (k + 1) =
          lifted_steps k ++ liftNativeWord (emb_step ⟨k, hk⟩) (w_step ⟨k, hk⟩) := by
        change (if ht : k < n then lifted_steps k ++ liftNativeWord (emb_step ⟨k, ht⟩) (w_step ⟨k, ht⟩)
          else lifted_steps k) = _
        rw [dif_pos (Nat.lt_of_succ_le hk)]
      rw [hrec, List.length_append, liftNativeWord_length, Nat.cast_add]
      have hT_app : bohrNativeTCount (lifted_steps k ++ liftNativeWord (emb_step ⟨k, hk⟩) (w_step ⟨k, hk⟩)) =
          bohrNativeTCount (lifted_steps k) + bohrNativeTCount (w_step ⟨k, hk⟩) := by
        rw [bohrNativeTCount, List.countP_append, ← bohrNativeTCount, ← bohrNativeTCount,
          liftNativeWord_tcount]
      rw [hT_app, Nat.cast_add, Nat.cast_succ]
      constructor
      · have hstep_l := hw_len ⟨k, hk⟩
        linarith
      · have hstep_t := hw_T ⟨k, hk⟩
        rw [Nat.cast_add]
        linarith
  obtain ⟨hpkt_len, hpkt_T⟩ := hlifted_bills n le_rfl
  refine ⟨W_total, ?_, ?_, ?_⟩
  · -- Gate count
    have hlen_tot : W_total.length = W_pkt_all.length + w_pol.length := by
      simp [W_total, W_pol_lifted, liftNativeWord_length]
    rw [hlen_tot, Nat.cast_add]
    linarith
  · -- T-count
    have hT_tot : bohrNativeTCount W_total = bohrNativeTCount W_pkt_all + bohrNativeTCount w_pol := by
      dsimp only [W_total, W_pol_lifted]
      rw [bohrNativeTCount, List.countP_append, ← bohrNativeTCount, ← bohrNativeTCount,
        liftNativeWord_tcount]
    rw [hT_tot, Nat.cast_add]
    linarith
  · -- 4. Full arbitrary-reference trace-norm bound via non-resetting clean-workspace telescoping!
    intro r X
    let Enc := bohrEncodedRadiationChannel E O g Ω hδ n
    let Disc := bohrGarbageDiscardKraus n d p_w
    let ρ₀ : CMatrix (Fin r × Basis (BohrTotalLayout n d p_w))
        (Fin r × Basis (BohrTotalLayout n d p_w)) :=
      krausMap (Enc.withReference (Fin r)).op X
    -- Define ideal partial state σ_k for k ≤ n via streamPartialOp
    let σ_step (k : ℕ) (hk : k ≤ n) :
        CMatrix (Fin r × Basis (BohrTotalLayout n d p_w))
          (Fin r × Basis (BohrTotalLayout n d p_w)) :=
      krausMap (fun j : Fin (2 ^ d) =>
        (1 : CMatrix (Fin r) (Fin r)) ⊗ₖ streamPartialOp E O g Ω δ n memory k hk j) X
    -- Define compiled partial state ρ_k for k ≤ n via lifted_steps k
    let ρ_step (k : ℕ) :
        CMatrix (Fin r × Basis (BohrTotalLayout n d p_w))
          (Fin r × Basis (BohrTotalLayout n d p_w)) :=
      let V_k := (1 : CMatrix (Fin r) (Fin r)) ⊗ₖ nativeListMatrix (lifted_steps k)
      V_k * ρ₀ * V_kᴴ
    have hρ₀_norm : traceNorm ρ₀ ≤ traceNorm X := by
      have hG : ∑ j, ((Enc.withReference (Fin r)).op j)ᴴ * (Enc.withReference (Fin r)).op j ≤
          (1 : ℝ) • 1 := by
        rw [(Enc.withReference (Fin r)).complete, one_smul]
      simpa only [one_mul] using bohr_rectangular_kraus_trace_norm_bound
        (Enc.withReference (Fin r)).op zero_le_one hG X
    -- Ideal state σ_step k has work bank = 0 and traceNorm σ_step k ≤ traceNorm X
    have hσ_clean_work (k : ℕ) (hk : k ≤ n) (r₁ r₂ : Fin r)
        (y₁ y₂ : Basis (BohrTotalLayout n d p_w))
        (hwk : ∃ wk : BohrWorkBank d p_w, y₁ (Sum.inr (Sum.inr wk)) ≠ 0 ∨ y₂ (Sum.inr (Sum.inr wk)) ≠ 0) :
        σ_step k hk (r₁, y₁) (r₂, y₂) = 0 := by
      unfold σ_step krausMap
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun ⟨r', i'⟩ _ => ?_
      rcases hwk with ⟨wk, h1 | h2⟩
      · rw [Matrix.mul_apply]
        have hzero : ∀ p, ((1 : CMatrix (Fin r) (Fin r)) ⊗ₖ
            streamPartialOp E O g Ω δ n memory k hk j) (r₁, y₁) p = 0 := by
          intro ⟨r'', i''⟩
          rw [Matrix.kronecker_apply]
          unfold streamPartialOp
          have hfail : ¬((∀ o, y₁ (Sum.inr (Sum.inl (Sum.inl o))) = 0) ∧
              (∀ wk', y₁ (Sum.inr (Sum.inr wk')) = 0) ∧
              (∀ s : Fin n, s.val < k → ∀ b, y₁ (Sum.inl (s, b)) = 0)) := fun h => h1 (h.2.1 wk)
          rw [if_neg hfail, mul_zero]
        simp_rw [hzero, zero_mul, Finset.sum_const_zero, zero_mul]
      · dsimp only
        rw [Matrix.conjTranspose_apply, Matrix.kronecker_apply]
        unfold streamPartialOp
        have hfail : ¬((∀ o, y₂ (Sum.inr (Sum.inl (Sum.inl o))) = 0) ∧
            (∀ wk', y₂ (Sum.inr (Sum.inr wk')) = 0) ∧
            (∀ s : Fin n, s.val < k → ∀ b, y₂ (Sum.inl (s, b)) = 0)) := fun h => h2 (h.2.1 wk)
        rw [if_neg hfail, mul_zero, star_zero, mul_zero]
    -- Inductive step relation for σ_step and traceNorm bound
    have hσ_advance (k : ℕ) (hk : k < n) :
        let U_k := (1 : CMatrix (Fin r) (Fin r)) ⊗ₖ
          embedIdealBlock (bohrPacketStepSplit (n := n) (d := d) (p_w := p_w) ⟨k, hk⟩)
            (prodFinToBasisMatrix (2 * d) p_w (equivToUnitaryMatrix (unitary k)))
        σ_step (k + 1) hk = U_k * σ_step k (Nat.le_of_lt hk) * U_kᴴ := by
      dsimp only
      set U_loc := prodFinToBasisMatrix (2 * d) p_w (equivToUnitaryMatrix (unitary k))
      set U_f := embedIdealBlock (bohrPacketStepSplit (n := n) (d := d) (p_w := p_w) ⟨k, hk⟩) U_loc
      set U_k := (1 : CMatrix (Fin r) (Fin r)) ⊗ₖ U_f
      unfold σ_step krausMap
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      have hmul : U_k * ((1 : CMatrix (Fin r) (Fin r)) ⊗ₖ
          streamPartialOp E O g Ω δ n memory k (Nat.le_of_lt hk) j) =
          (1 : CMatrix (Fin r) (Fin r)) ⊗ₖ streamPartialOp E O g Ω δ n memory (k + 1) hk j := by
        dsimp only [U_k]
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul,
          bohr_ideal_step_advance E O g Ω δ n memory unitary hstep ⟨k, hk⟩ j]
      rw [← hmul]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hσ_norm (k : ℕ) (hk : k ≤ n) : traceNorm (σ_step k hk) ≤ traceNorm X := by
      induction k with
      | zero =>
        have h0 : σ_step 0 hk = ρ₀ := by
          unfold σ_step ρ₀ krausMap
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only
          rw [streamPartialOp_zero E O g Ω hδ n memory hmem0 j]
          rfl
        rwa [h0]
      | succ k ih =>
        rw [hσ_advance k hk]
        have hU_iso : (((1 : CMatrix (Fin r) (Fin r)) ⊗ₖ
            embedIdealBlock (bohrPacketStepSplit (n := n) (d := d) (p_w := p_w) ⟨k, hk⟩)
              (prodFinToBasisMatrix (2 * d) p_w (equivToUnitaryMatrix (unitary k))))ᴴ *
            ((1 : CMatrix (Fin r) (Fin r)) ⊗ₖ
            embedIdealBlock (bohrPacketStepSplit (n := n) (d := d) (p_w := p_w) ⟨k, hk⟩)
              (prodFinToBasisMatrix (2 * d) p_w (equivToUnitaryMatrix (unitary k))))) = 1 := by
          rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
            Matrix.one_mul, embedIdealBlock_isometry _ _ (prodFinToBasisMatrix_isometry (2 * d) p_w _
              (equivToUnitaryMatrix_isometry (unitary k))), Matrix.one_kronecker_one]
        exact (traceNorm_unitary_conj_le _ hU_iso _).trans (ih (Nat.le_of_lt hk))
    -- Non-resetting telescoping over all k = 0..n packet steps!
    have htelescope : ∀ k : ℕ, (hk : k ≤ n) →
        traceNorm (ρ_step k - σ_step k hk) ≤ (k : ℝ) * (ε_step / 16) * traceNorm X := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : ρ_step 0 = σ_step 0 hk := by
          have hρ0 : ρ_step 0 = ρ₀ := by
            simp [ρ_step, lifted_steps, nativeListMatrix, placedWordMatrix]
          have hσ0 : σ_step 0 hk = ρ₀ := by
            unfold σ_step ρ₀ krausMap
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only
            rw [streamPartialOp_zero E O g Ω hδ n memory hmem0 j]; rfl
          rw [hρ0, hσ0]
        rw [h0, sub_self]
        simp [traceNorm]
      | succ k ih =>
        intro hk
        have hrec : lifted_steps (k + 1) =
            lifted_steps k ++ liftNativeWord (emb_step ⟨k, hk⟩) (w_step ⟨k, hk⟩) := by
          change (if ht : k < n then lifted_steps k ++ liftNativeWord (emb_step ⟨k, ht⟩) (w_step ⟨k, ht⟩)
            else lifted_steps k) = _
          rw [dif_pos (Nat.lt_of_succ_le hk)]
        have hρ_adv : ρ_step (k + 1) =
            ((1 : CMatrix (Fin r) (Fin r)) ⊗ₖ
              nativeListMatrix (liftNativeWord (emb_step ⟨k, hk⟩) (w_step ⟨k, hk⟩))) *
            ρ_step k *
            ((1 : CMatrix (Fin r) (Fin r)) ⊗ₖ
              nativeListMatrix (liftNativeWord (emb_step ⟨k, hk⟩) (w_step ⟨k, hk⟩)))ᴴ := by
          dsimp only [ρ_step]
          have hkron : (1 : CMatrix (Fin r) (Fin r)) ⊗ₖ
              nativeListMatrix (lifted_steps (k + 1)) =
              ((1 : CMatrix (Fin r) (Fin r)) ⊗ₖ
                nativeListMatrix (liftNativeWord (emb_step ⟨k, hk⟩) (w_step ⟨k, hk⟩))) *
              ((1 : CMatrix (Fin r) (Fin r)) ⊗ₖ nativeListMatrix (lifted_steps k)) := by
            rw [hrec, native_list_append, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
          rw [hkron, Matrix.conjTranspose_mul]
          noncomm_ring
        rw [hρ_adv, hσ_advance k hk]
        have hstep_clean : ∀ (r₁ r₂ : Fin r) (y₁ y₂ : Basis (BohrTotalLayout n d p_w)),
            (∃ j_w : Fin (q_pkt - 2),
              y₁ ((bohrPacketStepSplit (n := n) (d := d) (p_w := p_w) ⟨k, hk⟩).symm (Sum.inl (Sum.inr j_w))) ≠ 0 ∨
              y₂ ((bohrPacketStepSplit (n := n) (d := d) (p_w := p_w) ⟨k, hk⟩).symm (Sum.inl (Sum.inr j_w))) ≠ 0) →
            σ_step k (Nat.le_of_lt hk) (r₁, y₁) (r₂, y₂) = 0 := by
          intro r₁ r₂ y₁ y₂ ⟨j_w, hj⟩
          apply hσ_clean_work k (Nat.le_of_lt hk) r₁ r₂ y₁ y₂
          unfold bohrPacketStepSplit at hj
          dsimp only at hj
          exact ⟨_, hj⟩
        have h1 := bohr_embedded_workspace_step_error
          (bohrPacketStepSplit (n := n) (d := d) (p_w := p_w) ⟨k, hk⟩)
          (prodFinToBasisMatrix (2 * d) p_w (equivToUnitaryMatrix (unitary k)))
          (w_step ⟨k, hk⟩) (hw_err ⟨k, hk⟩)
          (ρ_step k) (σ_step k (Nat.le_of_lt hk)) hstep_clean
        have h2 := ih (Nat.le_of_lt hk)
        have h3 := mul_le_mul_of_nonneg_left (hσ_norm k (Nat.le_of_lt hk)) (by positivity : 0 ≤ ε_step / 16)
        rw [Nat.cast_succ]
        linarith
    -- Final polar step on top of step n!
    let V_pol_full := (1 : CMatrix (Fin r) (Fin r)) ⊗ₖ nativeListMatrix W_pol_lifted
    let U_pol_full_ref := (1 : CMatrix (Fin r) (Fin r)) ⊗ₖ
      embedIdealBlock (bohrPolarStepSplit n d p_w) A_pol_mat
    have hpol_clean : ∀ (r₁ r₂ : Fin r) (y₁ y₂ : Basis (BohrTotalLayout n d p_w)),
        (∃ j_w : Fin (q_pol - 2),
          y₁ ((bohrPolarStepSplit n d p_w).symm (Sum.inl (Sum.inr j_w))) ≠ 0 ∨
          y₂ ((bohrPolarStepSplit n d p_w).symm (Sum.inl (Sum.inr j_w))) ≠ 0) →
        σ_step n le_rfl (r₁, y₁) (r₂, y₂) = 0 := by
      intro r₁ r₂ y₁ y₂ ⟨j_w, hj⟩
      apply hσ_clean_work n le_rfl r₁ r₂ y₁ y₂
      unfold bohrPolarStepSplit at hj
      dsimp only at hj
      exact ⟨_, hj⟩
    have hfinal_comp :
        traceNorm (V_pol_full * ρ_step n * V_pol_fullᴴ -
                   U_pol_full_ref * σ_step n le_rfl * U_pol_full_refᴴ) ≤
          (ε_tol / 2) * traceNorm X := by
      have h1 := bohr_embedded_workspace_step_error (bohrPolarStepSplit n d p_w)
        A_pol_mat w_pol hpol_err (ρ_step n) (σ_step n le_rfl) hpol_clean
      have h2 := htelescope n le_rfl
      have h3 := mul_le_mul_of_nonneg_left (hσ_norm n le_rfl) (by positivity : 0 ≤ ε_step / 16)
      have hsum_le : ((n : ℝ) + 1) * (ε_step / 16) ≤ ε_tol / 2 := by
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        calc
          ((n : ℝ) + 1) * (ε_step / 16) ≤ ((n : ℝ) + 1) * (ε_tol / (2 * ((n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hεs_le hn1.le
          _ = ε_tol / 2 := by field_simp [hn1.ne']
      calc
        traceNorm (V_pol_full * ρ_step n * V_pol_fullᴴ -
            U_pol_full_ref * σ_step n le_rfl * U_pol_full_refᴴ)
            ≤ ((n : ℝ) + 1) * (ε_step / 16) * traceNorm X := by linarith
        _ ≤ (ε_tol / 2) * traceNorm X :=
            mul_le_mul_of_nonneg_right hsum_le (traceNorm_nonneg_all X)
    -- Apply garbage discard to both sides and triangle-inequality with ideal polar error!
    have hcomp_out :
        krausMap ((bohrCompiledStreamingChannel E O g Ω hδ n W_total).withReference (Fin r)).op X =
          krausMap (Disc.withReference (Fin r)).op (V_pol_full * ρ_step n * V_pol_fullᴴ) := by
      have hW_mat : ((1 : CMatrix (Fin r) (Fin r)) ⊗ₖ nativeListMatrix W_total) =
          V_pol_full * ((1 : CMatrix (Fin r) (Fin r)) ⊗ₖ nativeListMatrix W_pkt_all) := by
        dsimp only [W_total, V_pol_full, W_pol_lifted]
        rw [native_list_append, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
      dsimp only [ρ_step, ρ₀, krausMap, bohrCompiledStreamingChannel, KrausFamily.withReference,
        W_pkt_all]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun gar _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : (1 : CMatrix (Fin r) (Fin r)) ⊗ₖ (Disc.op gar * nativeListMatrix W_total * Enc.op j) =
          ((1 : CMatrix (Fin r) (Fin r)) ⊗ₖ Disc.op gar) *
          (V_pol_full * ((1 : CMatrix (Fin r) (Fin r)) ⊗ₖ nativeListMatrix (lifted_steps n))) *
          ((1 : CMatrix (Fin r) (Fin r)) ⊗ₖ Enc.op j) := by
        rw [← hW_mat, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
          Matrix.one_mul]
      rw [h1]
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hideal_out :
        krausMap (Disc.withReference (Fin r)).op (U_pol_full_ref * σ_step n le_rfl * U_pol_full_refᴴ) =
          krausMap ((M_chan.comp C_pol).withReference (Fin r)).op X := by
      have h1 : krausMap (Disc.withReference (Fin r)).op
            (U_pol_full_ref * σ_step n le_rfl * U_pol_full_refᴴ) =
          krausMap (fun k : Fin (2 ^ d) × Basis (BohrGarbageWires n d p_w) =>
            (1 : CMatrix (Fin r) (Fin r)) ⊗ₖ
              (Disc.op k.2 * embedIdealBlock (bohrPolarStepSplit n d p_w) A_pol_mat *
                streamPartialOp E O g Ω δ n memory n le_rfl k.1)) X := by
        dsimp only [krausMap, σ_step, KrausFamily.withReference]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun gar _ => ?_
        rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hm : (1 : CMatrix (Fin r) (Fin r)) ⊗ₖ
            (Disc.op gar * embedIdealBlock (bohrPolarStepSplit n d p_w) A_pol_mat *
              streamPartialOp E O g Ω δ n memory n le_rfl j) =
            ((1 : CMatrix (Fin r) (Fin r)) ⊗ₖ Disc.op gar) * U_pol_full_ref *
            ((1 : CMatrix (Fin r) (Fin r)) ⊗ₖ streamPartialOp E O g Ω δ n memory n le_rfl j) := by
          dsimp only [U_pol_full_ref]
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
            Matrix.one_mul]
        rw [hm]
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [h1]
      exact bohr_ideal_polar_discard_eq E O g Ω δ n memory C_pol U_pol _ hU_pol hU_zero
        M_chan (fun _ _ _ => rfl) r X
    have hdisc_contraction :
        traceNorm (krausMap (Disc.withReference (Fin r)).op
            (V_pol_full * ρ_step n * V_pol_fullᴴ) -
          krausMap (Disc.withReference (Fin r)).op
            (U_pol_full_ref * σ_step n le_rfl * U_pol_full_refᴴ)) ≤
          traceNorm (V_pol_full * ρ_step n * V_pol_fullᴴ -
            U_pol_full_ref * σ_step n le_rfl * U_pol_full_refᴴ) := by
      have hlin : krausMap (Disc.withReference (Fin r)).op
            (V_pol_full * ρ_step n * V_pol_fullᴴ) -
          krausMap (Disc.withReference (Fin r)).op
            (U_pol_full_ref * σ_step n le_rfl * U_pol_full_refᴴ) =
          krausMap (Disc.withReference (Fin r)).op
            (V_pol_full * ρ_step n * V_pol_fullᴴ -
              U_pol_full_ref * σ_step n le_rfl * U_pol_full_refᴴ) := by
        unfold krausMap
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun gar _ => ?_
        rw [Matrix.mul_sub, Matrix.sub_mul]
      rw [hlin]
      have hG : ∑ gar, ((Disc.withReference (Fin r)).op gar)ᴴ * (Disc.withReference (Fin r)).op gar ≤
          (1 : ℝ) • 1 := by
        rw [(Disc.withReference (Fin r)).complete, one_smul]
      simpa only [one_mul] using bohr_rectangular_kraus_trace_norm_bound
        (Disc.withReference (Fin r)).op zero_le_one hG _
    have htri :
        krausMap ((bohrCompiledStreamingChannel E O g Ω hδ n W_total).withReference (Fin r)).op X - X =
          (krausMap (Disc.withReference (Fin r)).op (V_pol_full * ρ_step n * V_pol_fullᴴ) -
           krausMap (Disc.withReference (Fin r)).op (U_pol_full_ref * σ_step n le_rfl * U_pol_full_refᴴ)) +
          (krausMap ((M_chan.comp C_pol).withReference (Fin r)).op X - X) := by
      rw [hcomp_out, hideal_out]; abel
    rw [htri]
    have hideal_bnd :
        traceNorm (krausMap ((M_chan.comp C_pol).withReference (Fin r)).op X - X) ≤
          (ε_tol / 2) * traceNorm X :=
      (hPol_err r X).trans (mul_le_mul_of_nonneg_right hPol (traceNorm_nonneg_all X))
    calc
      traceNorm _ ≤ traceNorm _ + traceNorm _ := traceNorm_add_le _ _
      _ ≤ (ε_tol / 2) * traceNorm X + (ε_tol / 2) * traceNorm X :=
          add_le_add (hdisc_contraction.trans hfinal_comp) hideal_bnd
      _ = ε_tol * traceNorm X := by ring

/-! ### 5. End-to-end theorem on the literal selected soft Bohr source -/

private theorem soft_bohr_excited_population_clock {D : ℕ} (hD : 0 < D)
    {q Φ g Ω δ gap cap R τ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hg : 0 < g) (hΩ : 0 < Ω) (hδ : 0 < δ)
    (hgap : 0 < gap) (hcap : 0 ≤ cap) (hR : 0 ≤ R) (hτ : 0 < τ) :
    ∃ N : ℕ, ∀ {y : Fin D → ℝ} {B : Matrix (Fin D) (Fin D) ℂ} {ξ : ℝ}
      (ground : Fin D) (n : ℕ), N ≤ n →
      let E := softBohrEnergy q Φ y
      let O := selectedBohrCoupling q (softBohrCoupling B ξ)
      Function.Injective E →
      (∀ i ≠ ground, E i - E ground ∈ Set.Icc gap cap ∧
        softBohrSmallBallRadius D ≤ ‖softBohrCoupling B ξ ground i‖) →
      g ^ 2 * ‖O‖ ^ 2 ≤ R →
      ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧ 2 * (1 - Real.sqrt (1 - η)) + η ≤ τ ∧
        ∀ i : Fin D, bohrExcitedPopulation ground
          (bohrTickDensity E O g Ω hδ.le (SixBirdsBH.Evaporation.basisState i) n) ≤ η := by
  let κ := g ^ 2 * selectedBohrCouplingScale q ^ 2 * softBohrSmallBallRadius D ^ 2 *
    gap / (Ω + cap)
  let θ := min (1 / 2) (κ * (δ / (1 + δ * R)))
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have halpha : 0 < selectedBohrCouplingScale q := by
    unfold selectedBohrCouplingScale
    exact inv_pos.mpr (Real.sqrt_pos.mpr
      (mul_pos (neg_pos.mpr (Real.log_neg hq₀ hq₁)) (pow_pos (sub_pos.mpr hq₁) _)))
  have hb : 0 < softBohrSmallBallRadius D := by unfold softBohrSmallBallRadius plusBohrEpsilon; positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hθ : 0 < θ := lt_min (by norm_num) (mul_pos hκ (div_pos hδ (by positivity)))
  have hθ₁ : θ ≤ 1 / 2 := min_le_left _ _
  have hstep : 0 ≤ 1 - θ := by linarith
  let N := ⌈Real.log (3 / τ) / θ⌉₊ + 1
  refine ⟨N, fun {y B ξ} ground n hn => ?_⟩
  dsimp only
  intro hs hGood hNorm
  let E := softBohrEnergy q Φ y
  let O := selectedBohrCoupling q (softBohrCoupling B ξ)
  let η := (1 - θ) ^ n
  have hmin (i : Fin D) : E ground ≤ E i := by
    by_cases hi : i = ground
    · rw [hi]
    · linarith [(hGood i hi).1.1]
  have hHazard (i : Fin D) (hi : i ≠ ground) : θ ≤ bohrTickPopulation E O g Ω δ i ground := by
    obtain ⟨hEi, hBi⟩ := hGood i hi
    have hki := soft_bohr_ground_rate_bound (q := q) (g := g) hD hΩ hgap E B ground i hEi hBi
    have hri := (bohr_total_rate_operator_bound E O (g := g) hΩ i).trans hNorm
    exact (min_le_right _ _).trans (bohr_fixed_tick_ground_hazard E O g Ω hδ.le hκ.le
      i ground hi hri hki)
  have hη₀ : 0 ≤ η := pow_nonneg hstep _
  have hn₀ : 0 < n := (by unfold N; omega : 0 < N).trans_le hn
  have hη₁ : η < 1 := pow_lt_one₀ hstep (by linarith) hn₀.ne'
  have hz : 1 - η ≤ Real.sqrt (1 - η) := Real.le_sqrt_of_sq_le
    (by nlinarith only [mul_nonneg hη₀ (sub_nonneg.mpr hη₁.le)])
  have hbnd : 2 * (1 - Real.sqrt (1 - η)) + η ≤ τ := by
    have h : 3 * η ≤ τ := bohr_geometric_recovery_tick hθ (hθ₁.trans (by norm_num)) hτ hn
    linarith
  exact ⟨η, hη₀, hη₁, hbnd, fun i => bohr_excited_population_decay E O hΩ hδ.le hs ground hmin
    hθ.le (hθ₁.trans (by norm_num)) hHazard (SixBirdsBH.Evaporation.basisState i) n⟩

set_option maxHeartbeats 1500000 in
/-- End-to-end composed streaming packet-plus-polar strict `{H, S, T, CX}` decoder directly on
the literal selected soft Bohr source (`D = 2 ^ d`) with NO external second-moment premise:
given the supplied source-law data (raw spectrum law `bohrRawSpectrumLaw`, bounded reference
spectrum `s`, bounded off-diagonal coupling `C_off`, measurable winding kernels `R` with
summable Schur envelopes `P`, and Gaussian marginal variance envelopes `Λ, V, t`), one
universal Solovay–Kitaev constant `C > 0` and one deterministic draw-independent late clock
`N` yield good-draw probability `≥ 1 - 2 / D - (D - 1) / D^2`, and on every good draw and tick
`n ≥ N` ONE single concatenated strict `{H, S, T, CX}` word `W_total` on the exact charged
`BohrTotalLayout` (charging every encoded packet, fresh zero, memory, and clean work wire,
with NO resetting of work wires between approximate steps) achieving arbitrary-reference
trace-norm recovery error `≤ ε_tol * traceNorm X`, plus exact wire, gate, T-count, and depth
bills. -/
theorem bohr_soft_composed_streaming_native_decoder {W : Type*} [MeasurableSpace W]
    {lam b₀ C_star p t : ℝ} (h : 0 < lam) (hb₀ : 0 < b₀)
    (hC : 0 ≤ C_star) (hp : 0 ≤ p) (ht : 0 < t) (ht₁ : t < 1) (Λ V : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧
    ∀ᶠ d : ℕ in atTop,
      let D := 2 ^ d
      ∀ (μ : Measure W) [IsProbabilityMeasure μ]
        {Φ g Ω δ ε_tol : ℝ}, 0 < Φ → 0 < g → 0 < Ω → ∀ (hδ : 0 < δ),
        0 < ε_tol → ε_tol ≤ 1 →
        ∀ (raw : W → Fin D → ℝ), Measurable raw →
        Measure.map raw μ = bohrRawSpectrumLaw D (bohrRawPotential (canonicalHeatQ lam))
          (-(bohrRawWallScale (canonicalHeatQ lam) * bohrRawWallFactor (canonicalHeatQ lam)))
          (bohrRawWallScale (canonicalHeatQ lam) * bohrRawWallFactor (canonicalHeatQ lam)) →
        ∀ (s : Fin D → ℝ), (∀ i, |s i / bohrRawRadius lam| ≤ 1) →
        ∀ (C_off : Matrix (Fin D) (Fin D) ℂ), ‖C_off‖ ≤ C_star →
        ∀ (R : ℕ → (Fin D → ℝ) → Fin D → Fin D → ℝ) (P : ℕ → ℝ),
        (∀ n i j, Measurable fun v : Fin D → ℝ => R n v i j) →
        (∀ n, 0 ≤ P n ∧ P n ≤ p * (n + 1 : ℝ) * Real.exp (-(3 * lam / 2) * (n + 1 : ℝ))) →
        (∀ n (z : Fin D → ℝ), (∀ i, |z i / bohrRawRadius lam| ≤ 1) →
          ∀ Cmat : Matrix (Fin D) (Fin D) ℂ, ‖bohrWindingSchur (R n z) Cmat‖ ≤ P n * ‖Cmat‖) →
        ∀ (η_g : Fin D → W → ℝ) (Y : ℕ × ℕ → W → ℝ)
          (vη : Fin D → ℝ≥0) (vY : ℕ × ℕ → ℝ≥0),
        (∀ i, Measurable (η_g i)) → (∀ q, Measurable (Y q)) →
        (∀ i, μ.map (η_g i) = ProbabilityTheory.gaussianReal 0 (vη i)) →
        (∀ q, μ.map (Y q) = ProbabilityTheory.gaussianReal 0 (vY q)) →
        (∀ i, vη i ≤ Λ) →
        (∀ q, (vY q : ℝ) ≤ (V : ℝ) * t ^ (2 * q.1 + 2 * q.2)) →
        ∃ (N : ℕ) (good : Set (W × ℝ)), MeasurableSet good ∧
          ENNReal.ofReal (1 - 2 / (D : ℝ) - (D - 1 : ℝ) / (D : ℝ) ^ 2) ≤
            (μ.prod softBohrUniform) good ∧
          ∀ q_draw ∈ good, ∀ n ≥ N,
            let E := bohrNativeSoftEnergy μ raw lam b₀ Φ q_draw.1
            let B := bohrNativePairCoupling μ raw lam b₀ s C_off R η_g Y q_draw.1
            let O := selectedBohrCoupling (canonicalHeatQ lam) (softBohrCoupling B q_draw.2)
            let p_w := bohrPacketWires E
            let q_pkt := 2 * d + p_w
            let q_pol := 3 * d
            let ε_step := min 1 (8 * ε_tol / ((n : ℝ) + 1))
            let B_pkt : ℕ := 92 * q_pkt ^ 2 * 4 ^ q_pkt
            let A_pkt : ℕ := 8 * q_pkt * 4 ^ q_pkt
            let T_pkt : ℕ := 28 * q_pkt ^ 2 * 4 ^ q_pkt
            let ζ_pkt : ℝ := ε_step / (32 * max (A_pkt : ℝ) 1)
            let L_pkt : ℝ := C * (1 + Real.log (1 / ζ_pkt)) ^ bohrNativeExponent
            let B_pol : ℕ := 92 * q_pol ^ 2 * 4 ^ q_pol
            let A_pol : ℕ := 8 * q_pol * 4 ^ q_pol
            let T_pol : ℕ := 28 * q_pol ^ 2 * 4 ^ q_pol
            let ζ_pol : ℝ := ε_step / (32 * max (A_pol : ℝ) 1)
            let L_pol : ℝ := C * (1 + Real.log (1 / ζ_pol)) ^ bohrNativeExponent
            ∃ W_total : List (NativeLetter (BohrTotalLayout n d p_w)),
              Fintype.card (BohrTotalLayout n d p_w) =
                d + Fintype.card (BohrGarbageWires n d p_w) ∧
              (3 * d + (max q_pkt q_pol - 2) ≤ 7 * d - 2) ∧
              (max q_pkt q_pol + (max q_pkt q_pol - 2) ≤ 8 * d - 2) ∧
              (W_total.length : ℝ) ≤
                (n : ℝ) * (4 * ((B_pkt : ℝ) + (A_pkt : ℝ) * L_pkt)) +
                  4 * ((B_pol : ℝ) + (A_pol : ℝ) * L_pol) ∧
              (bohrNativeTCount W_total : ℝ) ≤
                (n : ℝ) * ((T_pkt : ℝ) + (A_pkt : ℝ) * L_pkt) +
                  ((T_pol : ℝ) + (A_pol : ℝ) * L_pol) ∧
              ∀ (r : ℕ) (X : Matrix (Fin r × Fin D) (Fin r × Fin D) ℂ),
                traceNorm (krausMap
                  ((bohrCompiledStreamingChannel E O g Ω hδ.le n W_total).withReference (Fin r)).op X - X) ≤
                  ε_tol * traceNorm X := by
  obtain ⟨C, hC_pos, hcomp_rec⟩ := bohr_streaming_compiled_hstcx_receiver
  obtain ⟨M, hM, hMoment⟩ := bohr_native_pair_coupling_moment (b₀ := b₀) h hC hp ht ht₁ Λ V
  obtain ⟨R_an, S₀, S₁, hR_an, hPrice⟩ := bohr_actual_annular_clipped_series_prices h hb₀
  refine ⟨C, hC_pos, ?_⟩
  have hpow_atTop : Tendsto (fun d : ℕ => 2 ^ d) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b, fun d hd => hd.trans (Nat.lt_two_pow_self.le)⟩
  have hsmall_d : ∀ᶠ d : ℕ in atTop,
      bohrLatentScale (2 ^ d) * S₁ ≤ 1 / 2 :=
    hpow_atTop.eventually (bohr_latent_scale_small S₁)
  filter_upwards [eventually_ge_atTop (1 : ℕ), hsmall_d] with d hd hSmall
  dsimp only
  set D := 2 ^ d
  have hD2 : 2 ≤ D := by
    have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    simpa using this
  have hD₀ : 0 < D := by omega
  intro μ inst Φ g Ω δ ε_tol hΦ hg hΩ hδ hε₀ hε₁ raw hraw hRaw s hs C_off hCoff
    R P hR_meas hP hR_schur η_g Y vη vY hη_meas hY_meas hmapη hmapY hΛ hV
  -- Build smooth bump extension matching annular latent map on [-b, b]
  let q := canonicalHeatQ lam
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
  let a := bohrRawWallScale q
  let b := a * bohrRawWallFactor q
  have ha : 0 < a := div_pos (by norm_num) (Real.sqrt_pos.mpr (sub_pos.mpr hq₁))
  have hb : 0 < b := mul_pos ha (zero_lt_one.trans_le (bohr_raw_wall_factor_ge_one q))
  have hbR : b < R_an := hR_an
  let cut : ContDiffBump (0 : ℝ) := ⟨(2 * b + R_an) / 3, (b + 2 * R_an) / 3, by linarith, by linarith⟩
  have hin : b < cut.rIn := by change b < (2 * b + R_an) / 3; linarith
  have hout : cut.rOut < R_an := by change (b + 2 * R_an) / 3 < R_an; linarith
  have hcut : Differentiable ℝ cut := (cut.contDiff (n := 1)).differentiable (by simp)
  let S := bohrLatentScale D * max S₀ 0
  have hscale : 0 ≤ bohrLatentScale D := by unfold bohrLatentScale; positivity
  have hS : 0 ≤ S := mul_nonneg hscale (le_max_right _ _)
  let corr (X : ℕ → ℝ) (y : ℝ) :=
    bohrLatentCorrection D (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) X
      (bohrWardMode lam) y
  let f (X : ℕ → ℝ) (y : ℝ) := y + cut y * corr X y
  have hf (X : ℕ → ℝ) : Differentiable ℝ (f X) := by
    intro y
    by_cases hy : y ∈ Ioo (-R_an) R_an
    · exact differentiableAt_id.add ((hcut y).mul (hPrice D hD₀ X y hy).2.1)
    · have hyOut : cut.rOut < |y| := hout.trans_le (le_of_not_gt fun hh => hy (abs_lt.mp hh))
      have he : f X =ᶠ[𝓝 y] (fun z : ℝ => z) := by
        filter_upwards [continuous_abs.continuousAt.eventually (Ioi_mem_nhds hyOut)] with z hz
        have hzero : cut z = 0 := cut.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero]; exact (show cut.rOut < |z| from hz).le)
        simp [f, hzero]
      exact differentiableAt_id.congr_of_eventuallyEq he
  have hmatch (X : ℕ → ℝ) (y : ℝ) (hy : y ∈ Icc (-b) b) :
      f X y = y + corr X y ∧ |f X y - y| ≤ S ∧ 1 / 2 ≤ deriv (f X) y := by
    have hyR : y ∈ Ioo (-R_an) R_an := ⟨by linarith [hy.1], hy.2.trans_lt hbR⟩
    have hyIn : y ∈ ball (0 : ℝ) cut.rIn := by
      rw [mem_ball, Real.dist_eq, sub_zero]; exact ((abs_le.mpr hy).trans_lt hin)
    have hEq : f X =ᶠ[𝓝 y] (fun z => z + corr X z) := by
      filter_upwards [cut.eventuallyEq_one_of_mem_ball hyIn] with z hz
      simp [f, show cut z = 1 from hz]
    obtain ⟨hdisp, hdiff, hderiv⟩ := hPrice D hD₀ X y hyR
    have hSlope := (bohr_latent_positive_slope (corr X) y (bohrLatentScale D * S₀)
      (bohrLatentScale D * S₁) hdiff hdisp hderiv hSmall).2
    refine ⟨hEq.eq_of_nhds, ?_, hEq.deriv_eq.symm ▸ hSlope⟩
    rw [hEq.eq_of_nhds, add_sub_cancel_left]
    exact hdisp.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hscale)
  let latent (w : W) := f (bohrNativeAnnularModes μ raw lam w)
  let B_fn (w : W) := bohrNativePairCoupling μ raw lam b₀ s C_off R η_g Y w
  obtain ⟨hB_entry, hB_norm⟩ :=
    bohr_native_pair_coupling_measurable (b₀ := b₀) h μ raw hraw s hs C_off R hR_meas η_g hη_meas Y hY_meas
  have hB_mom := hMoment μ hD₀ raw s hs C_off hCoff R P hP hR_schur
    η_g Y vη vY hη_meas hY_meas hmapη hmapY hΛ hV
  -- Clock & good draw set with tolerance ε_tol / 2
  let sp := bohrRawSafeSpacing D (2 * b) (bohrRawPotentialMajorant q)
  let c := 1 / (2 * Φ * (-Real.log q) ^ 2)
  let dstar := 1 / (4 * Φ)
  let A_gap := c * (bohrRawWallFactor q - 1 + S / a)
  let U_gap := 2 * c + A_gap
  let gap := (2 * c * (dstar * plusBohrEpsilon D) ^ 2 /
    (2 * (Real.sqrt (U_gap ^ 2 + dstar ^ 2)) ^ 3)) * (c / a * (sp / 2))
  let R_rate := g ^ 2 * (|selectedBohrCouplingScale q| *
    (M * Real.sqrt (D : ℝ) + 2 * plusBohrEpsilon D)) ^ 2
  let ground : Fin D := ⟨D - 1, by omega⟩
  have hD₂ : (2 : ℝ) ≤ D := by exact_mod_cast hD2
  have hD₁ : (1 : ℝ) < D := by linarith
  have hsp : 0 < sp := by
    unfold sp bohrRawSafeSpacing
    exact div_pos (mul_pos (div_pos (mul_pos (by norm_num) hb)
      (mul_pos (by linarith) (sub_pos.mpr hD₁))) (Real.exp_pos _)) (by positivity)
  have hlog : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq₀ hq₁)
  have hc : 0 < c := by unfold c; positivity
  have heps : 0 < plusBohrEpsilon D := by unfold plusBohrEpsilon; positivity
  have hdstar : 0 < dstar := by unfold dstar; positivity
  have hgap : 0 < gap := by unfold gap; positivity
  obtain ⟨N, hN⟩ := soft_bohr_excited_population_clock (Φ := Φ) hD₀
    hq₀ hq₁ hg hΩ hδ hgap (by positivity : 0 ≤ 2 * c) (by unfold R_rate; positivity : 0 ≤ R_rate)
    (half_pos hε₀)
  letI : IsProbabilityMeasure softBohrUniform := soft_bohr_uniform_probability
  let ν := μ.prod softBohrUniform
  let wall := bohrOrderedSpectrum D (-b) b
  let support := (raw ⁻¹' wall) ×ˢ Icc (1 : ℝ) 2
  let good := support ∩ softBohrGoodDraw raw B_fn ground q M
  have hwall : MeasurableSet wall := bohrOrderedSpectrum_measurable D (-b) b
  have hsupport : MeasurableSet support := (hwall.preimage hraw).prod measurableSet_Icc
  have hraw_support : μ ((raw ⁻¹' wall)ᶜ) = 0 := by
    rw [← preimage_compl, ← Measure.map_apply hraw hwall.compl, hRaw,
      bohr_raw_spectrum_law_apply _ _ _ hwall.compl]
    simp [wall, b, a, q]
  have heta_support : softBohrUniform ((Icc (1 : ℝ) 2)ᶜ) = 0 := by
    rw [softBohrUniform, Measure.restrict_apply measurableSet_Icc.compl]; simp
  have hsupport_ae : ∀ᵐ x ∂ν, x ∈ support := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hsupport]
    filter_upwards [mem_ae_iff.mpr hraw_support] with x hx
    filter_upwards [mem_ae_iff.mpr heta_support] with y hy
    exact ⟨hx, hy⟩
  have hgoodmeasure := soft_bohr_good_draw_probability μ hD2 hq₀ hq₁ hM raw hraw hRaw
    B_fn ground (hB_entry ground) hB_norm hB_mom
  have hmeasure : ν good = ν (softBohrGoodDraw raw B_fn ground q M) := by
    apply measure_congr
    filter_upwards [hsupport_ae] with x hx
    exact propext (and_iff_right hx)
  refine ⟨N, good, hsupport.inter (soft_bohr_good_draw_measurable raw hraw B_fn ground q M
    (hB_entry ground) hB_norm), hgoodmeasure.trans_eq hmeasure.symm, ?_⟩
  intro q_draw hq_mem n hn
  obtain ⟨⟨hpwall, hη_draw⟩, hgood⟩ := hq_mem
  obtain ⟨hraw_gap, hcoupling, hnorm⟩ := hgood
  have hE_eq : softBohrEnergy q Φ (fun i => latent q_draw.1 (raw q_draw.1 i)) =
      bohrNativeSoftEnergy μ raw lam b₀ Φ q_draw.1 := by
    unfold bohrNativeSoftEnergy
    congr 1; funext i
    exact (hmatch _ _ (hpwall.2 i)).1
  have hspec : 0 < gap ∧ StrictAnti (softBohrEnergy q Φ (fun i => latent q_draw.1 (raw q_draw.1 i))) ∧
      ∀ i j : Fin D, i < j →
        softBohrEnergy q Φ (fun i => latent q_draw.1 (raw q_draw.1 i)) i -
          softBohrEnergy q Φ (fun i => latent q_draw.1 (raw q_draw.1 i)) j ∈ Icc gap (2 * c) :=
    bohr_soft_spectral_gap_return hD2 hq₀ hq₁ hΦ hS hsp (raw q_draw.1) (latent q_draw.1) hpwall
      hraw_gap (hf _) (fun y hy => (hmatch _ _ hy).2.1) (fun y hy => (hmatch _ _ hy).2.2)
  have hground_lt (i : Fin D) (hi : i ≠ ground) : i < ground := by
    have hv := i.isLt
    have hne : i.val ≠ D - 1 := fun hv' => hi (Fin.ext hv')
    show i.val < D - 1; omega
  have hsmall (i : Fin D) (hi : i ≠ ground) :
      softBohrSmallBallRadius D ≤ ‖softBohrCoupling (B_fn q_draw.1) q_draw.2 ground i‖ :=
    le_of_not_gt fun hlt => hcoupling ⟨i, hi, hlt⟩
  have hOnorm : ‖selectedBohrCoupling q (softBohrCoupling (B_fn q_draw.1) q_draw.2)‖ ≤
      |selectedBohrCouplingScale q| * (M * Real.sqrt (D : ℝ) + 2 * plusBohrEpsilon D) := by
    rw [selectedBohrCoupling, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((soft_bohr_perturbation_norm hD₀ (B_fn q_draw.1) hη_draw).trans (add_le_add_left hnorm _))
      (abs_nonneg _)
  obtain ⟨η_pop, hη₀, hη₁, hPol_bnd, hPop⟩ :=
    hN ground n hn hspec.2.1.injective
      (fun i hi => ⟨hspec.2.2 i ground (hground_lt i hi), hsmall i hi⟩)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hOnorm 2) (sq_nonneg _))
  rw [hE_eq] at hPop
  have hE_inj : Function.Injective (bohrNativeSoftEnergy μ raw lam b₀ Φ q_draw.1) := by
    rw [← hE_eq]; exact hspec.2.1.injective
  obtain ⟨W_total, hlen, hT, herr⟩ :=
    hcomp_rec hd (bohrNativeSoftEnergy μ raw lam b₀ Φ q_draw.1)
      (selectedBohrCoupling q (softBohrCoupling (B_fn q_draw.1) q_draw.2))
      g Ω hδ.le hE_inj ground n hη₀ hη₁ hε₀ hε₁ hPol_bnd hPop
  have hbill := bohr_total_layout_wire_bill hd n (bohrNativeSoftEnergy μ raw lam b₀ Φ q_draw.1)
  refine ⟨W_total, hbill.1, by simpa [show d + 2 * d = 3 * d by omega] using hbill.2.1,
    by simpa [show d + 2 * d = 3 * d by omega] using hbill.2.2, hlen, hT, herr⟩

#print axioms liftNativeWord_length
#print axioms liftNativeWord_tcount
#print axioms nativeListMatrix_lift_equiv
#print axioms bohr_embedded_workspace_step_error
#print axioms bohr_total_layout_wire_bill
#print axioms bohr_streaming_compiled_hstcx_receiver
#print axioms bohr_soft_composed_streaming_native_decoder

end SixBirdsBH.Replica.Gravitational
