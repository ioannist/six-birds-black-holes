import SixBirdsBH.Replica.Gravitational.BohrStreamingMixed
import SixBirdsBH.Replica.Gravitational.BohrStreamingNativeCost

/-! Exact clean-workspace assembly of multi-controlled Gray blocks and full
q-qubit unitaries into placed mixed circuits, `PlacedGate` (`{H, S, S†, X, Z, T, T†, CX}`)
circuits, and strict `NativeLetter` (`{H, S, T, CX}`) circuits, with exact manuscript gate, T,
and wire bills and arbitrary-reference error bounds. -/
noncomputable section
open Matrix Finset SixBirdsQGGR SixBirdsBH.Decoding SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling
open scoped BigOperators Matrix Kronecker MatrixOrder Matrix.Norms.L2Operator

namespace SixBirdsBH.Replica.Gravitational

section PlacedBasisAction

variable {W : Type} [Fintype W] [DecidableEq W]

private theorem bohr_singleLift_apply (q : W) (U : CMatrix Qubit Qubit) (f g : Basis W) :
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
        (∀ w, w ≠ q → f w = g w) := by
    constructor
    · intro h w hw; exact congrFun h ⟨w, hw⟩
    · intro h; funext w; exact h w.val w.property
  by_cases h : ∀ w, w ≠ q → f w = g w
  · rw [if_pos h, if_pos (hEq.mpr h), mul_one]
  · rw [if_neg h, if_neg (fun he => h (hEq.mp he)), mul_zero]

private def bohrCxMap (c t : W) (g : Basis W) : Basis W :=
  Function.update g t (g t + g c)

private theorem bohr_fin2_add_self (a b : Qubit) : (a + b) + b = a := by
  fin_cases a <;> fin_cases b <;> rfl

omit [Fintype W] in
private theorem bohr_cxMap_invol (c t : W) (hct : c ≠ t) (g : Basis W) :
    bohrCxMap c t (bohrCxMap c t g) = g := by
  funext w
  by_cases hw : w = t
  · subst hw
    simp [bohrCxMap, hct, bohr_fin2_add_self]
  · simp [bohrCxMap, hw]

private theorem bohr_cx_apply (c t : W) (hct : c ≠ t) (f g : Basis W) :
    (PlacedGate.cx ⟨(c, t), hct⟩).matrix f g =
      if f = bohrCxMap c t g then 1 else 0 := by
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
        f = bohrCxMap c t g := by
    constructor
    · rintro ⟨⟨hc, ht⟩, hrest⟩
      funext w
      by_cases hwt : w = t
      · subst hwt; simpa [bohrCxMap] using ht
      · by_cases hwc : w = c
        · subst hwc; simpa [bohrCxMap, hct] using hc
        · have := congrFun hrest ⟨w, hwc, hwt⟩
          simpa [bohrCxMap, hwt] using this
    · intro h
      subst h
      refine ⟨⟨by simp [bohrCxMap, hct], by simp [bohrCxMap]⟩, ?_⟩
      funext w
      simp [bohrCxMap, w.property.2]
  by_cases h : f = bohrCxMap c t g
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

private theorem bohr_mul_perm_apply (M P : CMatrix (Basis W) (Basis W))
    (σ : Basis W → Basis W) (hP : ∀ f g, P f g = if f = σ g then 1 else 0) (f g : Basis W) :
    (M * P) f g = M f (σ g) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ g)]
  · simp [hP]
  · intro h _ hh; simp [hP, hh]
  · simp

private theorem bohr_perm_mul_apply (P M : CMatrix (Basis W) (Basis W))
    (σ : Basis W → Basis W) (hσ : ∀ g, σ (σ g) = g)
    (hP : ∀ f g, P f g = if f = σ g then 1 else 0) (f g : Basis W) :
    (P * M) f g = M (σ f) g := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (σ f)]
  · simp [hP, hσ]
  · intro h _ hh
    have hne : f ≠ σ h := fun he => hh (by rw [he, hσ])
    simp [hP, hne]
  · simp

private theorem bohr_diag_mul_diag (D₁ D₂ : CMatrix (Basis W) (Basis W))
    (d₁ d₂ : Basis W → ℂ)
    (h₁ : ∀ f g, D₁ f g = if f = g then d₁ g else 0)
    (h₂ : ∀ f g, D₂ f g = if f = g then d₂ g else 0) (f g : Basis W) :
    (D₁ * D₂) f g = if f = g then d₁ g * d₂ g else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single g]
  · by_cases hfg : f = g <;> simp [h₁, h₂, hfg]
  · intro h _ hh; simp [h₂, hh]
  · simp

private theorem bohr_perm_conj_diag (P D : CMatrix (Basis W) (Basis W))
    (σ : Basis W → Basis W) (hσ : ∀ g, σ (σ g) = g)
    (hP : ∀ f g, P f g = if f = σ g then 1 else 0)
    (d : Basis W → ℂ) (hD : ∀ f g, D f g = if f = g then d g else 0) (f g : Basis W) :
    (P * D * P) f g = if f = g then d (σ g) else 0 := by
  rw [bohr_mul_perm_apply _ P σ hP, bohr_perm_mul_apply P D σ hσ hP, hD]
  have hiff : σ f = σ g ↔ f = g :=
    ⟨fun h => by simpa [hσ] using congrArg σ h, fun h => by rw [h]⟩
  by_cases hfg : f = g
  · simp [hfg]
  · simp [hfg, hiff.not.mpr hfg]

private theorem bohr_mixed_append (u v : List (BohrMixedGate W)) :
    bohrMixedMatrix (u ++ v) = bohrMixedMatrix v * bohrMixedMatrix u := by
  induction u with
  | nil => simp [bohrMixedMatrix]
  | cons g u ih =>
    cases g <;> simp [bohrMixedMatrix, ih, Matrix.mul_assoc]

private theorem bohr_mixed_map_inl (w : List (PlacedGate W)) :
    bohrMixedMatrix (w.map Sum.inl) = placedWordMatrix w := by
  induction w with
  | nil => rfl
  | cons g w ih => simp [bohrMixedMatrix, placedWordMatrix, ih]

omit [Fintype W] [DecidableEq W] in
private theorem bohr_arb_append (u v : List (BohrMixedGate W)) :
    bohrArbitrarySlots (u ++ v) = bohrArbitrarySlots u + bohrArbitrarySlots v := by
  simp [bohrArbitrarySlots, List.countP_append]

omit [Fintype W] [DecidableEq W] in
private theorem bohr_fixedT_append (u v : List (BohrMixedGate W)) :
    bohrFixedTCount (u ++ v) = bohrFixedTCount u + bohrFixedTCount v := by
  simp [bohrFixedTCount, List.countP_append]

omit [Fintype W] [DecidableEq W] in
private theorem bohr_arb_map_inl (w : List (PlacedGate W)) :
    bohrArbitrarySlots (w.map Sum.inl) = 0 := by
  induction w with
  | nil => rfl
  | cons g w ih => simp [bohrArbitrarySlots]

omit [Fintype W] [DecidableEq W] in
private theorem bohr_fixedT_map_inl (w : List (PlacedGate W)) :
    bohrFixedTCount (w.map Sum.inl) = bohrPlacedTCount w := by
  unfold bohrFixedTCount bohrPlacedTCount
  rw [List.countP_map]
  congr 1
  funext g
  cases g <;> rfl

/-- The exact 19-gate, 7-T/TDG native Toffoli word on three distinct wires. -/
def bohrToffoliWord (c₁ c₂ t : W) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    List (PlacedGate W) :=
  [ .single .h t, .single .t c₁, .single .t c₂, .single .t t,
    .cx ⟨(c₁, c₂), h12⟩, .single .tdg c₂, .cx ⟨(c₁, c₂), h12⟩,
    .cx ⟨(c₁, t), h1t⟩, .single .tdg t, .cx ⟨(c₁, t), h1t⟩,
    .cx ⟨(c₂, t), h2t⟩, .single .tdg t, .cx ⟨(c₂, t), h2t⟩,
    .cx ⟨(c₁, t), h1t⟩, .cx ⟨(c₂, t), h2t⟩, .single .t t,
    .cx ⟨(c₂, t), h2t⟩, .cx ⟨(c₁, t), h1t⟩, .single .h t ]

omit [Fintype W] [DecidableEq W] in
/-- Exact length (19) and T/TDG count (7) of the placed Toffoli word. -/
theorem bohr_toffoli_word_bills (c₁ c₂ t : W) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) :
    (bohrToffoliWord c₁ c₂ t h12 h1t h2t).length = 19 ∧
      bohrPlacedTCount (bohrToffoliWord c₁ c₂ t h12 h1t h2t) = 7 := by
  refine ⟨rfl, ?_⟩
  simp [bohrToffoliWord, bohrPlacedTCount]

private def bohrTPhase (b : Qubit) : ℂ :=
  if b = 0 then 1 else hadamardCoefficient * (1 + Complex.I)

private def bohrTdgPhase (b : Qubit) : ℂ :=
  if b = 0 then 1 else hadamardCoefficient * (1 - Complex.I)

private theorem bohr_t_apply (q : W) (f g : Basis W) :
    (PlacedGate.single .t q).matrix f g = if f = g then bohrTPhase (g q) else 0 := by
  change singleLift q OneGate.t.matrix f g = _
  rw [bohr_singleLift_apply]
  by_cases hfg : f = g
  · subst hfg
    simp only [↓reduceIte, bohrTPhase]
    generalize hq : f q = b
    fin_cases b <;> simp [OneGate.matrix, tMatrix]
  · by_cases hrest : ∀ w, w ≠ q → f w = g w
    · have hne : f q ≠ g q := fun he => hfg (funext fun w =>
        if hw : w = q then hw ▸ he else hrest w hw)
      rw [if_pos hrest, if_neg hfg]
      generalize hfq : f q = bf at hne
      generalize hgq : g q = bg at hne
      fin_cases bf <;> fin_cases bg <;> simp_all [OneGate.matrix, tMatrix]
    · simp [hfg, hrest]

private theorem bohr_tdg_apply (q : W) (f g : Basis W) :
    (PlacedGate.single .tdg q).matrix f g = if f = g then bohrTdgPhase (g q) else 0 := by
  change singleLift q OneGate.tdg.matrix f g = _
  rw [bohr_singleLift_apply]
  by_cases hfg : f = g
  · subst hfg
    simp only [↓reduceIte, bohrTdgPhase]
    generalize hq : f q = b
    fin_cases b <;>
      simp [OneGate.matrix, tMatrix, Matrix.conjTranspose_apply, hadamardCoefficient_star,
        sub_eq_add_neg]
  · by_cases hrest : ∀ w, w ≠ q → f w = g w
    · have hne : f q ≠ g q := fun he => hfg (funext fun w =>
        if hw : w = q then hw ▸ he else hrest w hw)
      rw [if_pos hrest, if_neg hfg]
      generalize hfq : f q = bf at hne
      generalize hgq : g q = bg at hne
      fin_cases bf <;> fin_cases bg <;>
        simp_all [OneGate.matrix, tMatrix, Matrix.conjTranspose_apply]
    · simp [hfg, hrest]

private theorem bohr_toffoli_phase_eval (a b x : Qubit) :
    bohrTPhase (x + b + a) * bohrTdgPhase (x + b) * bohrTdgPhase (x + a) *
      bohrTdgPhase (b + a) * bohrTPhase x * bohrTPhase b * bohrTPhase a =
      if a = 1 ∧ b = 1 ∧ x = 1 then -1 else 1 := by
  have hh : hadamardCoefficient * hadamardCoefficient = (1 / 2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  let u : ℂ := hadamardCoefficient * (1 + Complex.I)
  let v : ℂ := hadamardCoefficient * (1 - Complex.I)
  have hpm : u * v = 1 := by
    dsimp [u, v]
    calc
      _ = (hadamardCoefficient * hadamardCoefficient) * (1 - Complex.I ^ 2) := by ring
      _ = 1 := by rw [hh, Complex.I_sq]; norm_num
  have hu2 : u ^ 2 = Complex.I := by
    dsimp [u]
    calc
      _ = (hadamardCoefficient * hadamardCoefficient) * (1 + 2 * Complex.I + Complex.I ^ 2) := by ring
      _ = Complex.I := by rw [hh, Complex.I_sq]; ring
  have hpp : u ^ 4 = -1 := by
    calc
      u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = Complex.I ^ 2 := by rw [hu2]
      _ = -1 := Complex.I_sq
  fin_cases a <;> fin_cases b <;> fin_cases x <;>
    simp only [Fin.zero_eta, Fin.mk_one, bohrTPhase, bohrTdgPhase, Fin.isValue, Fin.reduceAdd,
      Fin.reduceEq, ↓reduceIte, one_mul, mul_one, and_false, and_self, and_true]
  · linear_combination (u * v + 1) * hpm
  · linear_combination (u * v + 1) * hpm
  · linear_combination (u * v + 1) * hpm
  · linear_combination (u * v + 1) * hpm
  · linear_combination (u * v + 1) * hpm
  · linear_combination (u * v + 1) * hpm
  · linear_combination hpp

private theorem bohr_hadamard_ccz_eval (c₁ c₂ ft gt : Qubit) :
    OneGate.h.matrix ft 0 * OneGate.h.matrix 0 gt +
      OneGate.h.matrix ft 1 * (if c₁ = 1 ∧ c₂ = 1 then -1 else 1) * OneGate.h.matrix 1 gt =
      if ft = gt + c₁ * c₂ then 1 else 0 := by
  have hh : hadamardCoefficient * hadamardCoefficient = (1 / 2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  have h2 : hadamardCoefficient ^ 2 * 2 = 1 := by linear_combination 2 * hh
  fin_cases c₁ <;> fin_cases c₂ <;> fin_cases ft <;> fin_cases gt <;>
    simp [OneGate.matrix, SingleClifford.matrix] <;> (ring_nf; try exact h2)

private def bohrToffoliMap (c₁ c₂ t : W) (g : Basis W) : Basis W :=
  Function.update g t (g t + g c₁ * g c₂)

omit [Fintype W] in
private theorem bohr_toffoliMap_invol (c₁ c₂ t : W) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (g : Basis W) :
    bohrToffoliMap c₁ c₂ t (bohrToffoliMap c₁ c₂ t g) = g := by
  funext w
  by_cases hw : w = t
  · subst hw
    simp [bohrToffoliMap, h1t, h2t, bohr_fin2_add_self]
  · simp [bohrToffoliMap, hw]

set_option maxHeartbeats 400000 in
/-- Exact computational-basis matrix of the 19-gate placed Toffoli word on any wire type. -/
theorem bohr_toffoli_word_matrix (c₁ c₂ t : W)
    (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t) (h2t : c₂ ≠ t) (f g : Basis W) :
    placedWordMatrix (bohrToffoliWord c₁ c₂ t h12 h1t h2t) f g =
      if f = bohrToffoliMap c₁ c₂ t g then 1 else 0 := by
  let H := (PlacedGate.single .h t).matrix
  let Tc1 := (PlacedGate.single .t c₁).matrix
  let Tc2 := (PlacedGate.single .t c₂).matrix
  let Tt := (PlacedGate.single .t t).matrix
  let Tdgc2 := (PlacedGate.single .tdg c₂).matrix
  let Tdgt := (PlacedGate.single .tdg t).matrix
  let C12 := (PlacedGate.cx ⟨(c₁, c₂), h12⟩).matrix
  let C1t := (PlacedGate.cx ⟨(c₁, t), h1t⟩).matrix
  let C2t := (PlacedGate.cx ⟨(c₂, t), h2t⟩).matrix
  have hsplit : placedWordMatrix (bohrToffoliWord c₁ c₂ t h12 h1t h2t) =
      H * ((C1t * (C2t * Tt * C2t) * C1t) * (C2t * Tdgt * C2t) * (C1t * Tdgt * C1t) *
        (C12 * Tdgc2 * C12) * Tt * Tc2 * Tc1) * H := by
    simp only [bohrToffoliWord, placedWordMatrix, Matrix.one_mul, Matrix.mul_assoc,
      H, Tc1, Tc2, Tt, Tdgc2, Tdgt, C12, C1t, C2t]
  have h12d (u v : Basis W) : (C12 * Tdgc2 * C12) u v =
      if u = v then bohrTdgPhase (v c₂ + v c₁) else 0 := by
    rw [bohr_perm_conj_diag C12 Tdgc2 (bohrCxMap c₁ c₂) (bohr_cxMap_invol c₁ c₂ h12)
      (bohr_cx_apply c₁ c₂ h12) (fun x => bohrTdgPhase (x c₂)) (bohr_tdg_apply c₂)]
    simp [bohrCxMap]
  have h1td (u v : Basis W) : (C1t * Tdgt * C1t) u v =
      if u = v then bohrTdgPhase (v t + v c₁) else 0 := by
    rw [bohr_perm_conj_diag C1t Tdgt (bohrCxMap c₁ t) (bohr_cxMap_invol c₁ t h1t)
      (bohr_cx_apply c₁ t h1t) (fun x => bohrTdgPhase (x t)) (bohr_tdg_apply t)]
    simp [bohrCxMap]
  have h2td (u v : Basis W) : (C2t * Tdgt * C2t) u v =
      if u = v then bohrTdgPhase (v t + v c₂) else 0 := by
    rw [bohr_perm_conj_diag C2t Tdgt (bohrCxMap c₂ t) (bohr_cxMap_invol c₂ t h2t)
      (bohr_cx_apply c₂ t h2t) (fun x => bohrTdgPhase (x t)) (bohr_tdg_apply t)]
    simp [bohrCxMap]
  have h2tt (u v : Basis W) : (C2t * Tt * C2t) u v =
      if u = v then bohrTPhase (v t + v c₂) else 0 := by
    rw [bohr_perm_conj_diag C2t Tt (bohrCxMap c₂ t) (bohr_cxMap_invol c₂ t h2t)
      (bohr_cx_apply c₂ t h2t) (fun x => bohrTPhase (x t)) (bohr_t_apply t)]
    simp [bohrCxMap]
  have h12tt (u v : Basis W) : (C1t * (C2t * Tt * C2t) * C1t) u v =
      if u = v then bohrTPhase (v t + v c₁ + v c₂) else 0 := by
    rw [bohr_perm_conj_diag C1t (C2t * Tt * C2t) (bohrCxMap c₁ t) (bohr_cxMap_invol c₁ t h1t)
      (bohr_cx_apply c₁ t h1t) (fun x => bohrTPhase (x t + x c₂)) h2tt]
    simp [bohrCxMap, h2t]
  let CCZ : CMatrix (Basis W) (Basis W) :=
    (C1t * (C2t * Tt * C2t) * C1t) * (C2t * Tdgt * C2t) * (C1t * Tdgt * C1t) *
      (C12 * Tdgc2 * C12) * Tt * Tc2 * Tc1
  have hCCZ (u v : Basis W) : CCZ u v =
      if u = v then (if v c₁ = 1 ∧ v c₂ = 1 ∧ v t = 1 then -1 else 1) else 0 := by
    dsimp only [CCZ]
    have d1 := bohr_diag_mul_diag _ _ _ _ h12tt h2td
    have d2 := bohr_diag_mul_diag _ _ _ _ d1 h1td
    have d3 := bohr_diag_mul_diag _ _ _ _ d2 h12d
    have d4 := bohr_diag_mul_diag _ _ _ _ d3 (bohr_t_apply t)
    have d5 := bohr_diag_mul_diag _ _ _ _ d4 (bohr_t_apply c₂)
    have d6 := bohr_diag_mul_diag _ _ _ _ d5 (bohr_t_apply c₁) u v
    rw [d6]
    by_cases huv : u = v
    · rw [if_pos huv, if_pos huv]
      have hcomm : v t + v c₁ + v c₂ = v t + v c₂ + v c₁ := by
        generalize hv1 : v t = x1; generalize hv2 : v c₁ = x2; generalize hv3 : v c₂ = x3
        fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> rfl
      rw [hcomm]
      exact bohr_toffoli_phase_eval (v c₁) (v c₂) (v t)
    · simp [huv]
  rw [hsplit]
  change (H * CCZ * H) f g = _
  have hH_entry (u v : Basis W) :
      H u v = if ∀ w, w ≠ t → u w = v w then OneGate.h.matrix (u t) (v t) else 0 :=
    bohr_singleLift_apply t OneGate.h.matrix u v
  have hHCH : (H * CCZ * H) f g =
      ∑ k : Basis W, H f k * (if k c₁ = 1 ∧ k c₂ = 1 ∧ k t = 1 then -1 else 1) * H k g := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · simp [hCCZ]
    · intro l _ hl; simp [hCCZ, hl]
    · simp
  rw [hHCH]
  by_cases hrest : ∀ w, w ≠ t → f w = g w
  · let g0 : Basis W := Function.update g t 0
    let g1 : Basis W := Function.update g t 1
    have hg01 : g0 ≠ g1 := fun h => by have := congrFun h t; simp [g0, g1] at this
    have hsum : ∑ k : Basis W,
        H f k * (if k c₁ = 1 ∧ k c₂ = 1 ∧ k t = 1 then -1 else 1) * H k g =
        H f g0 * (if g0 c₁ = 1 ∧ g0 c₂ = 1 ∧ g0 t = 1 then -1 else 1) * H g0 g +
        H f g1 * (if g1 c₁ = 1 ∧ g1 c₂ = 1 ∧ g1 t = 1 then -1 else 1) * H g1 g := by
      rw [← Finset.sum_subset (Finset.subset_univ ({g0, g1} : Finset (Basis W)))]
      · rw [Finset.sum_pair hg01]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hnot : ¬(∀ w, w ≠ t → k w = g w) := by
          intro hkg
          generalize hkt : k t = bk
          fin_cases bk
          · exact hk.1 (funext fun w => by by_cases hw : w = t <;> simp [g0, hw, hkt, hkg])
          · exact hk.2 (funext fun w => by by_cases hw : w = t <;> simp [g1, hw, hkt, hkg])
        simp [hH_entry k g, hnot]
    rw [hsum]
    have hf0 : ∀ w, w ≠ t → f w = g0 w := fun w hw => by simp [g0, hw, hrest w hw]
    have hf1 : ∀ w, w ≠ t → f w = g1 w := fun w hw => by simp [g1, hw, hrest w hw]
    have h0g : ∀ w, w ≠ t → g0 w = g w := fun w hw => by simp [g0, hw]
    have h1g : ∀ w, w ≠ t → g1 w = g w := fun w hw => by simp [g1, hw]
    rw [hH_entry f g0, hH_entry g0 g, hH_entry f g1, hH_entry g1 g,
      if_pos hf0, if_pos h0g, if_pos hf1, if_pos h1g]
    have hg0t : g0 t = 0 := by simp [g0]
    have hg1t : g1 t = 1 := by simp [g1]
    have hg0c1 : g0 c₁ = g c₁ := by simp [g0, h1t]
    have hg0c2 : g0 c₂ = g c₂ := by simp [g0, h2t]
    have hg1c1 : g1 c₁ = g c₁ := by simp [g1, h1t]
    have hg1c2 : g1 c₂ = g c₂ := by simp [g1, h2t]
    rw [hg0t, hg1t, hg0c1, hg0c2, hg1c1, hg1c2]
    have hfeq : (f = bohrToffoliMap c₁ c₂ t g) ↔ f t = g t + g c₁ * g c₂ := by
      constructor
      · intro he; rw [he]; simp [bohrToffoliMap]
      · intro ht
        funext w
        by_cases hw : w = t
        · subst hw; simpa [bohrToffoliMap] using ht
        · simp [bohrToffoliMap, hw, hrest w hw]
    simp only [hfeq, Fin.zero_ne_one, and_false, ↓reduceIte, mul_one, and_true]
    exact bohr_hadamard_ccz_eval (g c₁) (g c₂) (f t) (g t)
  · have hne : f ≠ bohrToffoliMap c₁ c₂ t g := by
      intro he; apply hrest; intro w hw; rw [he]; simp [bohrToffoliMap, hw]
    rw [if_neg hne]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hfk : ∀ w, w ≠ t → f w = k w
    · have hkg : ¬(∀ w, w ≠ t → k w = g w) := fun h => hrest fun w hw => (hfk w hw).trans (h w hw)
      simp [hH_entry k g, hkg]
    · simp [hH_entry f k, hfk]

private def bohrPhaseU (z : ℂ) (hz : ‖z‖ = 1) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![1, 0; 0, z], Matrix.mem_unitaryGroup_iff'.mpr (by
    have hs : (starRingEnd ℂ) z * z = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
      norm_num
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hs])⟩

private theorem bohr_unitary_abc_full (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ (A B C : Matrix.unitaryGroup (Fin 2) ℂ) (z : ℂ), ‖z‖ = 1 ∧
      A.val * B.val * C.val = 1 ∧
      z • (A.val * xMatrix * B.val * xMatrix * C.val) = U.val := by
  have hdet_norm : ‖U.val.det‖ = 1 := by
    have h : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
    have hdet := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hdet
    have hn := congrArg norm hdet
    rw [norm_mul, norm_star, norm_one] at hn
    nlinarith [norm_nonneg U.val.det]
  let t : ℂ := Complex.exp (-(Complex.I * (U.val.det.arg : ℂ)) / 2)
  have ht : ‖t‖ = 1 := by
    dsimp [t]
    rw [Complex.norm_exp]
    have hre : (-(Complex.I * (U.val.det.arg : ℂ)) / 2).re = 0 := by
      rw [show -(Complex.I * (U.val.det.arg : ℂ)) / 2 = Complex.I * ((-U.val.det.arg / 2 : ℝ) : ℂ) by
        push_cast; ring]
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  have ht0 : t ≠ 0 := by intro h; simp [h] at ht
  have hts : star t * t = 1 := by
    change (starRingEnd ℂ) t * t = 1
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, ht]
    norm_num
  have htdet : t ^ 2 * U.val.det = 1 := by
    have hdet0 : U.val.det ≠ 0 := by intro h; simp [h] at hdet_norm
    have hlog : Complex.log U.val.det = Complex.I * (U.val.det.arg : ℂ) := by
      apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, hdet_norm, Complex.mul_re, Complex.mul_im]
    dsimp [t]
    rw [pow_two, ← Complex.exp_add,
      show -(Complex.I * (U.val.det.arg : ℂ)) / 2 + -(Complex.I * (U.val.det.arg : ℂ)) / 2 =
        -(Complex.I * (U.val.det.arg : ℂ)) by ring,
      ← hlog, Complex.exp_neg, Complex.exp_log hdet0, inv_mul_cancel₀ hdet0]
  let V : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨t • U.val, Matrix.mem_unitaryGroup_iff'.mpr (by
      have hU : U.valᴴ * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.property
      change (t • U.val)ᴴ * (t • U.val) = 1
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU, hts, one_smul])⟩
  have hVdet : V.val.det = 1 := by
    change (t • U.val).det = 1
    rw [Matrix.det_smul, Fintype.card_fin]
    exact htdet
  obtain ⟨A, B, C, hI, hU⟩ := bohr_controlled_special_unitary_factors V hVdet
  refine ⟨A, B, C, t⁻¹, by simp [norm_inv, ht], congrArg Subtype.val hI, ?_⟩
  have hU' : A.val * xMatrix * B.val * xMatrix * C.val = t • U.val := congrArg Subtype.val hU
  rw [hU', smul_smul, inv_mul_cancel₀ ht0, one_smul]

/-- Exact 6-gate, 4-arbitrary-slot, 0-T placed mixed circuit for a single-controlled U(2). -/
theorem bohr_controlled_one_word (c t : W) (hct : c ≠ t) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ word : List (BohrMixedGate W),
      word.length = 6 ∧ bohrArbitrarySlots word = 4 ∧ bohrFixedTCount word = 0 ∧
      ∀ f g : Basis W, bohrMixedMatrix word f g =
        if ∀ w, w ≠ t → f w = g w then
          (if g c = 1 then U.val (f t) (g t) else if f t = g t then 1 else 0)
        else 0 := by
  obtain ⟨A, B, C, z, hz, hI, hU⟩ := bohr_unitary_abc_full U
  let Pz := bohrPhaseU z hz
  let word : List (BohrMixedGate W) :=
    [ .inr (t, C), .inl (.cx ⟨(c, t), hct⟩), .inr (t, B),
      .inl (.cx ⟨(c, t), hct⟩), .inr (t, A), .inr (c, Pz) ]
  refine ⟨word, rfl, by simp [word, bohrArbitrarySlots], by simp [word, bohrFixedTCount], ?_⟩
  intro f g
  have hmat : bohrMixedMatrix word =
      singleLift c Pz.val * singleLift t A.val *
        ((PlacedGate.cx ⟨(c, t), hct⟩).matrix * singleLift t B.val *
          (PlacedGate.cx ⟨(c, t), hct⟩).matrix) * singleLift t C.val := by
    simp only [word, bohrMixedMatrix, Matrix.one_mul, Matrix.mul_assoc]
  have hcx_conj (u v : Basis W) :
      ((PlacedGate.cx ⟨(c, t), hct⟩).matrix * singleLift t B.val *
        (PlacedGate.cx ⟨(c, t), hct⟩).matrix) u v =
        if ∀ w, w ≠ t → u w = v w then
          (if v c = 1 then xMatrix * B.val * xMatrix else B.val) (u t) (v t)
        else 0 := by
    rw [bohr_mul_perm_apply _ _ (bohrCxMap c t) (bohr_cx_apply c t hct),
      bohr_perm_mul_apply _ _ (bohrCxMap c t) (bohr_cxMap_invol c t hct) (bohr_cx_apply c t hct),
      bohr_singleLift_apply]
    have hrest_iff : (∀ w, w ≠ t → bohrCxMap c t u w = bohrCxMap c t v w) ↔
        (∀ w, w ≠ t → u w = v w) := by
      constructor <;> intro h w hw <;> simpa [bohrCxMap, hw] using h w hw
    by_cases hr : ∀ w, w ≠ t → u w = v w
    · rw [if_pos (hrest_iff.mpr hr), if_pos hr]
      have huc : u c = v c := hr c hct
      simp only [bohrCxMap, Function.update_self, huc]
      generalize hvc : v c = bvc
      fin_cases bvc
      · simp
      · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte]
        have hx (a b : Qubit) : (xMatrix * B.val * xMatrix) a b = B.val (a + 1) (b + 1) := by
          fin_cases a <;> fin_cases b <;>
            simp [xMatrix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        rw [hx]
    · rw [if_neg (hrest_iff.not.mpr hr), if_neg hr]
  have hsingle_mul (M N : CMatrix (Basis W) (Basis W)) (fM fN : Basis W → CMatrix Qubit Qubit)
      (hM : ∀ u v, M u v = if ∀ w, w ≠ t → u w = v w then fM v (u t) (v t) else 0)
      (hN : ∀ u v, N u v = if ∀ w, w ≠ t → u w = v w then fN v (u t) (v t) else 0)
      (hfM : ∀ u v, (∀ w, w ≠ t → u w = v w) → fM u = fM v) (u v : Basis W) :
      (M * N) u v = if ∀ w, w ≠ t → u w = v w then (fM v * fN v) (u t) (v t) else 0 := by
    rw [Matrix.mul_apply]
    by_cases hr : ∀ w, w ≠ t → u w = v w
    · rw [if_pos hr]
      let v0 : Basis W := Function.update v t 0
      let v1 : Basis W := Function.update v t 1
      have hv01 : v0 ≠ v1 := fun h => by have := congrFun h t; simp [v0, v1] at this
      rw [← Finset.sum_subset (Finset.subset_univ ({v0, v1} : Finset (Basis W)))]
      · rw [Finset.sum_pair hv01]
        have hu0 : ∀ w, w ≠ t → u w = v0 w := fun w hw => by simp [v0, hw, hr w hw]
        have hu1 : ∀ w, w ≠ t → u w = v1 w := fun w hw => by simp [v1, hw, hr w hw]
        have h0v : ∀ w, w ≠ t → v0 w = v w := fun w hw => by simp [v0, hw]
        have h1v : ∀ w, w ≠ t → v1 w = v w := fun w hw => by simp [v1, hw]
        rw [hM u v0, hN v0 v, hM u v1, hN v1 v, if_pos hu0, if_pos h0v, if_pos hu1, if_pos h1v,
          hfM v0 v h0v, hfM v1 v h1v]
        simp [v0, v1, Matrix.mul_apply, Fin.sum_univ_two]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hnot : ¬(∀ w, w ≠ t → k w = v w) := by
          intro hkv
          generalize hkt : k t = bk
          fin_cases bk
          · exact hk.1 (funext fun w => by by_cases hw : w = t <;> simp [v0, hw, hkt, hkv])
          · exact hk.2 (funext fun w => by by_cases hw : w = t <;> simp [v1, hw, hkt, hkv])
        simp [hN k v, hnot]
    · rw [if_neg hr]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases huk : ∀ w, w ≠ t → u w = k w
      · have hkv : ¬(∀ w, w ≠ t → k w = v w) := fun h => hr fun w hw => (huk w hw).trans (h w hw)
        simp [hN k v, hkv]
      · simp [hM u k, huk]
  have hPz_diag (u v : Basis W) :
      singleLift c Pz.val u v = if u = v then (if v c = 1 then z else 1) else 0 := by
    rw [bohr_singleLift_apply]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      generalize huc : u c = buc
      fin_cases buc <;> simp [Pz, bohrPhaseU]
    · by_cases hr : ∀ w, w ≠ c → u w = v w
      · have hne : u c ≠ v c := fun he => huv (funext fun w =>
          if hw : w = c then hw ▸ he else hr w hw)
        rw [if_pos hr, if_neg huv]
        generalize huc : u c = buc at hne
        generalize hvc : v c = bvc at hne
        fin_cases buc <;> fin_cases bvc
        · exact (hne rfl).elim
        · simp [Pz, bohrPhaseU]
        · simp [Pz, bohrPhaseU]
        · exact (hne rfl).elim
      · simp [huv, hr]
  have hmid := hsingle_mul _ _
    (fun _ => A.val)
    (fun v => if v c = 1 then xMatrix * B.val * xMatrix else B.val)
    (bohr_singleLift_apply t A.val) hcx_conj (fun _ _ _ => rfl)
  have hmid2 := hsingle_mul _ _
    (fun v => A.val * (if v c = 1 then xMatrix * B.val * xMatrix else B.val))
    (fun _ => C.val)
    hmid (bohr_singleLift_apply t C.val) (fun u v h => by dsimp only; rw [h c hct])
  rw [hmat, Matrix.mul_assoc (singleLift c Pz.val), Matrix.mul_assoc (singleLift c Pz.val),
    Matrix.mul_apply, Finset.sum_eq_single f]
  · rw [hPz_diag f f, if_pos rfl, hmid2 f g]
    by_cases hr : ∀ w, w ≠ t → f w = g w
    · rw [if_pos hr, if_pos hr, hr c hct]
      by_cases hgc : g c = 1
      · dsimp only
        rw [if_pos hgc, if_pos hgc, if_pos hgc]
        have hstep : z * (A.val * (xMatrix * B.val * xMatrix) * C.val) (f t) (g t) =
            (z • (A.val * xMatrix * B.val * xMatrix * C.val)) (f t) (g t) := by
          simp [Matrix.mul_assoc]
        rw [hstep, hU]
      · dsimp only
        rw [if_neg hgc, if_neg hgc, if_neg hgc, one_mul, hI]
        by_cases hftg : f t = g t <;> simp [Matrix.one_apply, hftg]
    · simp [hr]
  · intro k _ hk; simp [hPz_diag f k, Ne.symm hk]
  · simp

end PlacedBasisAction

section CleanWorkspace

/-- Conversion between computational basis states `Fin q → Fin 2` and `BohrBitWord q`. -/
def bohrBitEquiv {q : ℕ} : Basis (Fin q) ≃ BohrBitWord q where
  toFun f i := decide (f i = 1)
  invFun b i := if b i then 1 else 0
  left_inv f := by
    funext i
    generalize h : f i = b
    fin_cases b <;> simp [h]
  right_inv b := by
    funext i
    cases h : b i <;> simp [h]

/-- The charged clean-workspace wire type: `q` data wires plus `q - 2` fresh-zero work wires. -/
abbrev BohrWorkSpace (q : ℕ) := Fin q ⊕ Fin (q - 2)

/-- Clean-zero embedding of a `q`-wire computational basis state into `BohrWorkSpace q`. -/
def bohrCleanEmbed {q : ℕ} (x : Basis (Fin q)) : Basis (BohrWorkSpace q) :=
  Sum.elim x (fun _ => 0)

/-- Isometry preparing the `q - 2` fresh-zero work wires on `BohrWorkSpace q`. -/
def bohrCleanPrepMatrix (q : ℕ) : CMatrix (Basis (BohrWorkSpace q)) (Basis (Fin q)) :=
  fun y x => if y = bohrCleanEmbed x then 1 else 0

theorem bohr_cleanPrep_isometry (q : ℕ) : IsEncoding (bohrCleanPrepMatrix q) := by
  ext x₁ x₂
  change ((bohrCleanPrepMatrix q)ᴴ * bohrCleanPrepMatrix q) x₁ x₂ = (1 : CMatrix _ _) x₁ x₂
  rw [Matrix.mul_apply, Finset.sum_eq_single (bohrCleanEmbed x₂)]
  · have hinj : bohrCleanEmbed x₁ = bohrCleanEmbed x₂ ↔ x₁ = x₂ := by
      constructor
      · intro h; funext i; exact congrFun h (Sum.inl i)
      · intro h; rw [h]
    by_cases hx : x₁ = x₂
    · subst hx; simp [bohrCleanPrepMatrix, Matrix.conjTranspose_apply]
    · simp [bohrCleanPrepMatrix, Matrix.conjTranspose_apply, hx,
        Ne.symm (hinj.not.mpr hx)]
  · intro y _ hy; simp [bohrCleanPrepMatrix, hy]
  · simp

/-- Trace-preserving Kraus family discarding the `q - 2` work wires of `BohrWorkSpace q`. -/
def bohrWorkDiscardKraus (q : ℕ) :
    KrausFamily (Basis (BohrWorkSpace q)) (Basis (Fin q)) (Basis (Fin (q - 2))) where
  op w x y := if y = Sum.elim x w then 1 else 0
  complete := by
    ext y₁ y₂
    rw [Matrix.sum_apply]
    let K : Basis (Fin (q - 2)) → CMatrix (Basis (Fin q)) (Basis (BohrWorkSpace q)) :=
      fun w x y => if y = Sum.elim x w then 1 else 0
    have hterm (w : Basis (Fin (q - 2))) :
        ((K w)ᴴ * K w) y₁ y₂ =
          if y₁ = y₂ ∧ (fun j => y₂ (Sum.inr j)) = w then 1 else 0 := by
      rw [Matrix.mul_apply]
      by_cases hw : (fun j => y₂ (Sum.inr j)) = w
      · let x₂ : Basis (Fin q) := fun i => y₂ (Sum.inl i)
        have hy₂ : y₂ = Sum.elim x₂ w := by
          funext s
          cases s with
          | inl i => rfl
          | inr j => exact congrFun hw j
        rw [Finset.sum_eq_single x₂]
        · by_cases hy : y₁ = y₂
          · subst hy; simp [K, hy₂]
          · have hne : y₁ ≠ Sum.elim x₂ w := by rwa [← hy₂]
            simp [K, hy, hne, hw]
        · intro x _ hx
          have hne : y₂ ≠ Sum.elim x w := fun h => hx (funext fun i => by
            have := congrFun h (Sum.inl i); simpa [x₂] using this.symm)
          simp [K, hne]
        · simp
      · rw [if_neg (fun h => hw h.2)]
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : y₂ ≠ Sum.elim x w := fun h => hw (funext fun j => by
          have := congrFun h (Sum.inr j); simpa using this)
        simp [K, hne]
    change (∑ w : Basis (Fin (q - 2)), ((K w)ᴴ * K w) y₁ y₂) = (1 : CMatrix _ _) y₁ y₂
    simp_rw [hterm]
    rw [Finset.sum_eq_single (fun j => y₂ (Sum.inr j))]
    · by_cases hy : y₁ = y₂ <;> simp [Matrix.one_apply, hy]
    · intro w _ hw; simp [Ne.symm hw]
    · simp

theorem bohr_workDiscard_cleanPrep {R : Type*} [Fintype R] [DecidableEq R] (q : ℕ)
    (X : Matrix (R × Basis (Fin q)) (R × Basis (Fin q)) ℂ) :
    let P := (1 : Matrix R R ℂ) ⊗ₖ bohrCleanPrepMatrix q
    krausMap ((bohrWorkDiscardKraus q).withReference R).op (P * X * Pᴴ) = X := by
  intro P
  ext ⟨r₁, x₁⟩ ⟨r₂, x₂⟩
  unfold krausMap
  rw [Matrix.sum_apply, Finset.sum_eq_single (fun _ : Fin (q - 2) => (0 : Qubit))]
  · have hK (r : R) (x : Basis (Fin q)) (s : R) (y : Basis (BohrWorkSpace q)) :
        ((bohrWorkDiscardKraus q).withReference R).op (fun _ => 0) (r, x) (s, y) =
          if s = r ∧ y = bohrCleanEmbed x then 1 else 0 := by
      simp only [KrausFamily.withReference, bohrWorkDiscardKraus, bohrCleanEmbed,
        Matrix.kronecker_apply, Matrix.one_apply]
      by_cases hrs : s = r <;> by_cases hy : y = Sum.elim x (fun _ => 0) <;>
        simp [hrs, hy, Ne.symm]
    have hP (s : R) (y : Basis (BohrWorkSpace q)) (r : R) (x : Basis (Fin q)) :
        P (s, y) (r, x) = if s = r ∧ y = bohrCleanEmbed x then 1 else 0 := by
      simp only [P, bohrCleanPrepMatrix, Matrix.kronecker_apply, Matrix.one_apply]
      by_cases hrs : s = r <;> by_cases hy : y = bohrCleanEmbed x <;> simp [hrs, hy]
    have hKP (a b : R × Basis (Fin q)) :
        (((bohrWorkDiscardKraus q).withReference R).op (fun _ => 0) * P) a b =
          if a = b then 1 else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (b.1, bohrCleanEmbed b.2)]
      · rw [hK, hP]
        have hinj : bohrCleanEmbed b.2 = bohrCleanEmbed a.2 ↔ b.2 = a.2 := by
          constructor
          · intro h; funext i; exact congrFun h (Sum.inl i)
          · intro h; rw [h]
        by_cases hab : a = b
        · subst hab; simp
        · have hnot : ¬(b.1 = a.1 ∧ bohrCleanEmbed b.2 = bohrCleanEmbed a.2) := by
            rintro ⟨h1, h2⟩
            exact hab (Prod.ext h1.symm (hinj.mp h2).symm)
          simp [hab, hnot]
      · intro z _ hz
        rw [hP]
        have hnot : ¬(z.1 = b.1 ∧ z.2 = bohrCleanEmbed b.2) := fun h => hz (Prod.ext h.1 h.2)
        simp [hnot]
      · simp
    have hKP_one : (((bohrWorkDiscardKraus q).withReference R).op (fun _ => 0) * P) = 1 := by
      ext a b; simpa [Matrix.one_apply] using hKP a b
    have hassoc :
        ((bohrWorkDiscardKraus q).withReference R).op (fun _ => 0) * (P * X * Pᴴ) *
          (((bohrWorkDiscardKraus q).withReference R).op (fun _ => 0))ᴴ =
        (((bohrWorkDiscardKraus q).withReference R).op (fun _ => 0) * P) * X *
          ((((bohrWorkDiscardKraus q).withReference R).op (fun _ => 0) * P)ᴴ) := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hassoc, hKP_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  · intro w _ hw
    have hKP0 : (((bohrWorkDiscardKraus q).withReference R).op w * P) = 0 := by
      ext ⟨r₁', x₁'⟩ ⟨r₂', x₂'⟩
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : z.2 = bohrCleanEmbed x₂'
      · have hne : z.2 ≠ Sum.elim x₁' w := by
          intro h; apply hw; funext j
          have h1 := congrFun hz (Sum.inr j)
          have h2 := congrFun h (Sum.inr j)
          simpa [bohrCleanEmbed] using h2.symm.trans h1
        simp [KrausFamily.withReference, bohrWorkDiscardKraus, hne]
      · simp [P, bohrCleanPrepMatrix, hz]
    have hassoc :
        ((bohrWorkDiscardKraus q).withReference R).op w * (P * X * Pᴴ) *
          (((bohrWorkDiscardKraus q).withReference R).op w)ᴴ =
        (((bohrWorkDiscardKraus q).withReference R).op w * P) * X *
          ((((bohrWorkDiscardKraus q).withReference R).op w * P)ᴴ) := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hassoc, hKP0, Matrix.zero_mul, Matrix.zero_mul]
    rfl
  · simp

private def bohrBitFlipMap {W : Type} [DecidableEq W] (q : W) (g : Basis W) : Basis W :=
  Function.update g q (g q + 1)

private theorem bohr_x_apply {W : Type} [Fintype W] [DecidableEq W] (q : W) (f g : Basis W) :
    (PlacedGate.single .x q).matrix f g = if f = bohrBitFlipMap q g then 1 else 0 := by
  change singleLift q OneGate.x.matrix f g = _
  rw [bohr_singleLift_apply]
  have hiff : ((∀ w, w ≠ q → f w = g w) ∧ f q = g q + 1) ↔ f = bohrBitFlipMap q g := by
    constructor
    · rintro ⟨hr, hq⟩
      funext w
      by_cases hw : w = q
      · subst hw; simpa [bohrBitFlipMap] using hq
      · simp [bohrBitFlipMap, hw, hr w hw]
    · intro h
      subst h
      exact ⟨fun w hw => by simp [bohrBitFlipMap, hw], by simp [bohrBitFlipMap]⟩
  by_cases h : f = bohrBitFlipMap q g
  · obtain ⟨hr, hq⟩ := hiff.mpr h
    rw [if_pos hr, if_pos h, hq]
    generalize hgq : g q = bg
    fin_cases bg <;> simp [OneGate.matrix, xMatrix]
  · rw [if_neg h]
    by_cases hr : ∀ w, w ≠ q → f w = g w
    · have hne : f q ≠ g q + 1 := fun hq => h (hiff.mp ⟨hr, hq⟩)
      rw [if_pos hr]
      generalize hfq : f q = bf at hne
      generalize hgq : g q = bg at hne
      fin_cases bf <;> fin_cases bg <;> simp_all [OneGate.matrix, xMatrix]
    · rw [if_neg hr]

private def bohrFlipList {W : Type} (wires : List W) : List (BohrMixedGate W) :=
  wires.map fun w => .inl (.single .x w)

private theorem bohr_flipList_bills {W : Type} [Fintype W] [DecidableEq W] (wires : List W) :
    (bohrFlipList wires).length = wires.length ∧
      bohrArbitrarySlots (bohrFlipList wires) = 0 ∧
      bohrFixedTCount (bohrFlipList wires) = 0 := by
  induction wires with
  | nil => simp [bohrFlipList, bohrArbitrarySlots, bohrFixedTCount]
  | cons w ws ih =>
    simp [bohrFlipList, bohrArbitrarySlots, bohrFixedTCount]

private def bohrApplyFlips {W : Type} [DecidableEq W] : List W → Basis W → Basis W
  | [], g => g
  | w :: ws, g => bohrApplyFlips ws (bohrBitFlipMap w g)

private theorem bohr_flipList_matrix {W : Type} [Fintype W] [DecidableEq W]
    (wires : List W) (f g : Basis W) :
    bohrMixedMatrix (bohrFlipList wires) f g = if f = bohrApplyFlips wires g then 1 else 0 := by
  induction wires generalizing g with
  | nil => simp [bohrFlipList, bohrMixedMatrix, bohrApplyFlips, Matrix.one_apply]
  | cons w ws ih =>
    change (bohrMixedMatrix (bohrFlipList ws) * (PlacedGate.single .x w).matrix) f g = _
    rw [bohr_mul_perm_apply _ _ (bohrBitFlipMap w) (bohr_x_apply w), ih]
    rfl

private theorem bohr_applyFlips_nodup {W : Type} [DecidableEq W]
    (wires : List W) (hnd : wires.Nodup) (g : Basis W) (w : W) :
    bohrApplyFlips wires g w = if w ∈ wires then g w + 1 else g w := by
  induction wires generalizing g with
  | nil => simp [bohrApplyFlips]
  | cons u us ih =>
    rw [List.nodup_cons] at hnd
    rw [bohrApplyFlips, ih hnd.2]
    by_cases hw : w = u
    · subst hw; simp [hnd.1, bohrBitFlipMap]
    · simp [hw, bohrBitFlipMap]

private theorem bohr_applyFlips_invol {W : Type} [DecidableEq W]
    (wires : List W) (hnd : wires.Nodup) (g : Basis W) :
    bohrApplyFlips wires (bohrApplyFlips wires g) = g := by
  funext w
  rw [bohr_applyFlips_nodup wires hnd, bohr_applyFlips_nodup wires hnd]
  split_ifs
  · exact bohr_fin2_add_self _ _
  · rfl

private theorem bohr_getLastD_mem {α : Type*} (l : List α) (d : α) (hl : l ≠ []) :
    l.getLastD d ∈ l := by
  induction l generalizing d with
  | nil => exact (hl rfl).elim
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.getLastD_cons]
      exact List.mem_cons_of_mem _ (ih a (List.cons_ne_nil b t'))

private def bohrToffoliChain {W : Type}
    (c0 : W) (cs : List W) (ws : List W)
    (hdist : ∀ a b, a ∈ c0 :: cs → b ∈ ws → a ≠ b)
    (hnd_w : ws.Nodup) (hnd_c : (c0 :: cs).Nodup) : List (PlacedGate W) :=
  match cs, ws with
  | c :: cs', w :: ws' =>
    have hc0c : c0 ≠ c := (List.nodup_cons.mp hnd_c).1 ∘ (by intro h; simp [h])
    have hc0w : c0 ≠ w := hdist c0 w List.mem_cons_self List.mem_cons_self
    have hcw : c ≠ w := hdist c w (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    bohrToffoliWord c0 c w hc0c hc0w hcw ++
      bohrToffoliChain w cs' ws'
        (fun a b ha hb => by
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact fun h => (List.nodup_cons.mp hnd_w).1 (h ▸ hb)
          · exact hdist a b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha'))
              (List.mem_cons_of_mem _ hb))
        (List.nodup_cons.mp hnd_w).2
        (List.nodup_cons.mpr ⟨fun hw => hdist w w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
          List.mem_cons_self rfl, (List.nodup_cons.mp (List.nodup_cons.mp hnd_c).2).2⟩)
  | _, _ => []

private def bohrToffoliChainRev {W : Type}
    (c0 : W) (cs : List W) (ws : List W)
    (hdist : ∀ a b, a ∈ c0 :: cs → b ∈ ws → a ≠ b)
    (hnd_w : ws.Nodup) (hnd_c : (c0 :: cs).Nodup) : List (PlacedGate W) :=
  match cs, ws with
  | c :: cs', w :: ws' =>
    have hc0c : c0 ≠ c := (List.nodup_cons.mp hnd_c).1 ∘ (by intro h; simp [h])
    have hc0w : c0 ≠ w := hdist c0 w List.mem_cons_self List.mem_cons_self
    have hcw : c ≠ w := hdist c w (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    bohrToffoliChainRev w cs' ws'
      (fun a b ha hb => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact fun h => (List.nodup_cons.mp hnd_w).1 (h ▸ hb)
        · exact hdist a b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha'))
            (List.mem_cons_of_mem _ hb))
      (List.nodup_cons.mp hnd_w).2
      (List.nodup_cons.mpr ⟨fun hw => hdist w w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
        List.mem_cons_self rfl, (List.nodup_cons.mp (List.nodup_cons.mp hnd_c).2).2⟩) ++
      bohrToffoliWord c0 c w hc0c hc0w hcw
  | _, _ => []

private theorem bohr_toffoliChain_bills {W : Type} [Fintype W] [DecidableEq W]
    (c0 : W) (cs ws : List W) (hlen : cs.length = ws.length)
    (hdist : ∀ a b, a ∈ c0 :: cs → b ∈ ws → a ≠ b)
    (hnd_w : ws.Nodup) (hnd_c : (c0 :: cs).Nodup) :
    (bohrToffoliChain c0 cs ws hdist hnd_w hnd_c).length = cs.length * 19 ∧
      bohrPlacedTCount (bohrToffoliChain c0 cs ws hdist hnd_w hnd_c) = cs.length * 7 ∧
      (bohrToffoliChainRev c0 cs ws hdist hnd_w hnd_c).length = cs.length * 19 ∧
      bohrPlacedTCount (bohrToffoliChainRev c0 cs ws hdist hnd_w hnd_c) = cs.length * 7 := by
  induction cs generalizing c0 ws with
  | nil =>
    cases ws with
    | nil => simp [bohrToffoliChain, bohrToffoliChainRev, bohrPlacedTCount]
    | cons _ _ => simp at hlen
  | cons c cs' ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws' =>
      have hlen' : cs'.length = ws'.length := Nat.succ.inj hlen
      have hdist' : ∀ a b, a ∈ w :: cs' → b ∈ ws' → a ≠ b := fun a b ha hb => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact fun h => (List.nodup_cons.mp hnd_w).1 (h ▸ hb)
        · exact hdist a b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha'))
            (List.mem_cons_of_mem _ hb)
      have hnd_w' : ws'.Nodup := (List.nodup_cons.mp hnd_w).2
      have hnd_c' : (w :: cs').Nodup :=
        List.nodup_cons.mpr ⟨fun hw => hdist w w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
          List.mem_cons_self rfl, (List.nodup_cons.mp (List.nodup_cons.mp hnd_c).2).2⟩
      obtain ⟨h1, h2, h3, h4⟩ := ih w ws' hlen' hdist' hnd_w' hnd_c'
      simp only [bohrToffoliChain, bohrToffoliChainRev, List.length_append, List.length_cons,
        bohrPlacedTCount, List.countP_append]
      have hb := bohr_toffoli_word_bills c0 c w
        ((List.nodup_cons.mp hnd_c).1 ∘ (by intro h; simp [h]))
        (hdist c0 w List.mem_cons_self List.mem_cons_self)
        (hdist c w (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
      simp only [bohrPlacedTCount] at hb h2 h4
      rw [h1, h2, h3, h4, hb.1, hb.2]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

private def bohrToffoliChainMap {W : Type} [DecidableEq W] :
    W → List W → List W → Basis W → Basis W
  | c0, c :: cs, w :: ws, g => bohrToffoliChainMap w cs ws (bohrToffoliMap c0 c w g)
  | _, _, _, g => g

private theorem bohr_toffoliChain_matrix {W : Type} [Fintype W] [DecidableEq W]
    (c0 : W) (cs ws : List W) (hlen : cs.length = ws.length)
    (hdist : ∀ a b, a ∈ c0 :: cs → b ∈ ws → a ≠ b)
    (hnd_w : ws.Nodup) (hnd_c : (c0 :: cs).Nodup) :
    (∀ f g : Basis W, placedWordMatrix (bohrToffoliChain c0 cs ws hdist hnd_w hnd_c) f g =
      if f = bohrToffoliChainMap c0 cs ws g then 1 else 0) ∧
    placedWordMatrix (bohrToffoliChainRev c0 cs ws hdist hnd_w hnd_c) *
      placedWordMatrix (bohrToffoliChain c0 cs ws hdist hnd_w hnd_c) = 1 := by
  induction cs generalizing c0 ws with
  | nil =>
    cases ws with
    | nil =>
      exact ⟨fun f g => by simp [bohrToffoliChain, placedWordMatrix, bohrToffoliChainMap,
        Matrix.one_apply], by simp [bohrToffoliChain, bohrToffoliChainRev, placedWordMatrix]⟩
    | cons _ _ => simp at hlen
  | cons c cs' ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws' =>
      have hlen' : cs'.length = ws'.length := Nat.succ.inj hlen
      have hdist' : ∀ a b, a ∈ w :: cs' → b ∈ ws' → a ≠ b := fun a b ha hb => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact fun h => (List.nodup_cons.mp hnd_w).1 (h ▸ hb)
        · exact hdist a b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha'))
            (List.mem_cons_of_mem _ hb)
      have hnd_w' : ws'.Nodup := (List.nodup_cons.mp hnd_w).2
      have hnd_c' : (w :: cs').Nodup :=
        List.nodup_cons.mpr ⟨fun hw => hdist w w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
          List.mem_cons_self rfl, (List.nodup_cons.mp (List.nodup_cons.mp hnd_c).2).2⟩
      obtain ⟨hmat, hinv⟩ := ih w ws' hlen' hdist' hnd_w' hnd_c'
      have hc0c : c0 ≠ c := (List.nodup_cons.mp hnd_c).1 ∘ (by intro h; simp [h])
      have hc0w : c0 ≠ w := hdist c0 w List.mem_cons_self List.mem_cons_self
      have hcw : c ≠ w := hdist c w (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
      have htoff_sq : placedWordMatrix (bohrToffoliWord c0 c w hc0c hc0w hcw) *
          placedWordMatrix (bohrToffoliWord c0 c w hc0c hc0w hcw) = 1 := by
        ext f g
        rw [bohr_mul_perm_apply _ _ (bohrToffoliMap c0 c w) (bohr_toffoli_word_matrix c0 c w hc0c hc0w hcw),
          bohr_toffoli_word_matrix, bohr_toffoliMap_invol c0 c w hc0w hcw, Matrix.one_apply]
      constructor
      · intro f g
        simp only [bohrToffoliChain, placedWord_append]
        rw [bohr_mul_perm_apply _ _ (bohrToffoliMap c0 c w)
          (bohr_toffoli_word_matrix c0 c w hc0c hc0w hcw), hmat]
        rfl
      · simp only [bohrToffoliChain, bohrToffoliChainRev, placedWord_append]
        calc
          placedWordMatrix (bohrToffoliWord c0 c w hc0c hc0w hcw) *
              placedWordMatrix (bohrToffoliChainRev w cs' ws' hdist' hnd_w' hnd_c') *
              (placedWordMatrix (bohrToffoliChain w cs' ws' hdist' hnd_w' hnd_c') *
                placedWordMatrix (bohrToffoliWord c0 c w hc0c hc0w hcw))
            = placedWordMatrix (bohrToffoliWord c0 c w hc0c hc0w hcw) *
                (placedWordMatrix (bohrToffoliChainRev w cs' ws' hdist' hnd_w' hnd_c') *
                  placedWordMatrix (bohrToffoliChain w cs' ws' hdist' hnd_w' hnd_c')) *
                placedWordMatrix (bohrToffoliWord c0 c w hc0c hc0w hcw) := by
              simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hinv, Matrix.mul_one, htoff_sq]

private theorem bohr_toffoliChainMap_eval {W : Type} [DecidableEq W]
    (c0 : W) (cs ws : List W) (hlen : cs.length = ws.length)
    (hdist : ∀ a b, a ∈ c0 :: cs → b ∈ ws → a ≠ b)
    (hnd_w : ws.Nodup) (hnd_c : (c0 :: cs).Nodup)
    (g : Basis W) (hzero : ∀ w ∈ ws, g w = 0) :
    (∀ u, u ∉ ws → bohrToffoliChainMap c0 cs ws g u = g u) ∧
      bohrToffoliChainMap c0 cs ws g (ws.getLastD c0) =
        (c0 :: cs).foldl (fun acc x => acc * g x) 1 := by
  induction cs generalizing c0 ws g with
  | nil =>
    cases ws with
    | nil => simp [bohrToffoliChainMap]
    | cons _ _ => simp at hlen
  | cons c cs' ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws' =>
      have hlen' : cs'.length = ws'.length := Nat.succ.inj hlen
      have hgw : g w = 0 := hzero w List.mem_cons_self
      let g' := bohrToffoliMap c0 c w g
      have hzero' : ∀ u ∈ ws', g' u = 0 := fun u hu => by
        have huw : u ≠ w := fun h => (List.nodup_cons.mp hnd_w).1 (h ▸ hu)
        simp [g', bohrToffoliMap, huw, hzero u (List.mem_cons_of_mem _ hu)]
      have hdist' : ∀ a b, a ∈ w :: cs' → b ∈ ws' → a ≠ b := fun a b ha hb => by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact fun h => (List.nodup_cons.mp hnd_w).1 (h ▸ hb)
        · exact hdist a b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha'))
            (List.mem_cons_of_mem _ hb)
      have hnd_c' : (w :: cs').Nodup :=
        List.nodup_cons.mpr ⟨fun hw => hdist w w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
          List.mem_cons_self rfl, (List.nodup_cons.mp (List.nodup_cons.mp hnd_c).2).2⟩
      obtain ⟨hfix, hlast⟩ := ih w ws' hlen' hdist' (List.nodup_cons.mp hnd_w).2 hnd_c' g' hzero'
      constructor
      · intro u hu
        simp only [List.mem_cons, not_or] at hu
        rw [bohrToffoliChainMap, hfix u hu.2]
        simp [g', bohrToffoliMap, hu.1]
      · rw [bohrToffoliChainMap, List.getLastD_cons, hlast]
        have hg'w : g' w = g c0 * g c := by simp [g', bohrToffoliMap, hgw]
        have hg'cs : ∀ x ∈ cs', g' x = g x := fun x hx => by
          have hxw : x ≠ w := hdist x w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
            List.mem_cons_self
          simp [g', bohrToffoliMap, hxw]
        have hfold_eq : ∀ (a : Qubit) (xs : List W), (∀ x ∈ xs, g' x = g x) →
            xs.foldl (fun acc x => acc * g' x) a = xs.foldl (fun acc x => acc * g x) a := by
          intro a xs hxs
          induction xs generalizing a with
          | nil => rfl
          | cons x xs ihx =>
            rw [List.foldl_cons, List.foldl_cons, hxs x List.mem_cons_self,
              ihx _ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
        simp only [List.foldl_cons, one_mul, hg'w]
        exact hfold_eq (g c0 * g c) cs' hg'cs

private theorem bohr_toffoliChainMap_update_other {W : Type} [DecidableEq W]
    (c0 : W) (cs ws : List W) (k : W) (b : Qubit)
    (hkc : k ∉ c0 :: cs) (hkw : k ∉ ws) (g : Basis W) :
    bohrToffoliChainMap c0 cs ws (Function.update g k b) =
      Function.update (bohrToffoliChainMap c0 cs ws g) k b := by
  induction cs generalizing c0 ws g with
  | nil => rfl
  | cons c cs' ih =>
    cases ws with
    | nil => rfl
    | cons w ws' =>
      simp only [List.mem_cons, not_or] at hkc hkw
      have hcomm : bohrToffoliMap c0 c w (Function.update g k b) =
          Function.update (bohrToffoliMap c0 c w g) k b := by
        funext u
        by_cases huk : u = k
        · subst huk; simp [bohrToffoliMap, hkw.1]
        · by_cases huw : u = w
          · subst huw
            simp [bohrToffoliMap, Ne.symm hkc.1, Ne.symm hkc.2.1, Ne.symm hkw.1]
          · simp [bohrToffoliMap, huk, huw]
      rw [bohrToffoliChainMap, bohrToffoliChainMap, hcomm]
      exact ih w ws' (by simp [hkw.1, hkc.2.2]) hkw.2 _

private def bohrTargetPolarizedU (flip : Bool) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  if flip then bohr_flip_qubit * U * bohr_flip_qubit else U

private theorem bohr_targetPolarizedU_apply (flip : Bool) (U : Matrix.unitaryGroup (Fin 2) ℂ)
    (a b : Qubit) :
    (bohrTargetPolarizedU flip U).val a b =
      U.val (if decide (a = 1) = flip then 0 else 1) (if decide (b = 1) = flip then 0 else 1) := by
  cases flip <;> fin_cases a <;> fin_cases b <;>
    simp [bohrTargetPolarizedU, bohr_flip_qubit, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]

set_option maxHeartbeats 400000 in
/-- Exact clean-workspace realization of a single fully controlled Gray U(2) block
on `Fin q ⊕ Fin (q - 2)` with the exact manuscript per-block bills. -/
theorem bohr_controlled_block_workspace {q : ℕ} (hq : 0 < q) (k : Fin q)
    (controls : BohrBitWord q) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ word : List (BohrMixedGate (BohrWorkSpace q)),
      word.length ≤ (if q = 1 then 1 else 2 * (q - 2) * 19 + 2 * (q - 1) + 6) ∧
      bohrArbitrarySlots word ≤ (if q = 1 then 1 else 4) ∧
      bohrFixedTCount word ≤ 2 * (q - 2) * 7 ∧
      bohrMixedMatrix word * bohrCleanPrepMatrix q =
        bohrCleanPrepMatrix q *
          (bohrGrayFullyControlled k controls U.val).submatrix bohrBitEquiv bohrBitEquiv := by
  let Ueff := bohrTargetPolarizedU (controls k) U
  by_cases hq1 : q = 1
  · subst hq1
    refine ⟨[.inr (Sum.inl k, Ueff)], by simp, by simp [bohrArbitrarySlots],
      by simp [bohrFixedTCount], ?_⟩
    ext y x
    rw [Matrix.mul_apply, Finset.sum_eq_single (bohrCleanEmbed x)]
    · rw [Matrix.mul_apply]
      have hwork : ∀ j : Fin (1 - 2), False := fun j => Nat.not_lt_zero j.val j.isLt
      have hsingle : bohrMixedMatrix [.inr (Sum.inl k, Ueff)] y (bohrCleanEmbed x) =
          Ueff.val (y (Sum.inl k)) (x k) := by
        simp only [bohrMixedMatrix, Matrix.one_mul]
        rw [bohr_singleLift_apply, if_pos]
        · rfl
        · intro w hw
          cases w with
          | inl l => exact (hw (congrArg Sum.inl (Subsingleton.elim l k))).elim
          | inr j => exact (hwork j).elim
      have hy_emb : y = bohrCleanEmbed (fun i => y (Sum.inl i)) := by
        funext w; cases w with | inl l => rfl | inr j => exact (hwork j).elim
      rw [hsingle, bohrCleanPrepMatrix, if_pos rfl, mul_one]
      rw [Finset.sum_eq_single (fun i => y (Sum.inl i))]
      · rw [bohrCleanPrepMatrix, if_pos hy_emb, one_mul, Matrix.submatrix_apply,
          bohrGrayFullyControlled, if_pos]
        · exact bohr_targetPolarizedU_apply (controls k) U (y (Sum.inl k)) (x k)
        · exact ⟨fun l hl => (hl (Subsingleton.elim l k)).elim,
            fun l hl => (hl (Subsingleton.elim l k)).elim⟩
      · intro x' _ hx'
        have hne : y ≠ bohrCleanEmbed x' := fun h => hx' (funext fun i => (congrFun h (Sum.inl i)).symm)
        simp [bohrCleanPrepMatrix, hne]
      · simp
    · intro z _ hz; simp [bohrCleanPrepMatrix, hz]
    · simp
  · have hq2 : 2 ≤ q := by omega
    let other : List (Fin q) := (List.finRange q).filter (fun l => decide (l ≠ k))
    have hother_nodup : other.Nodup := (List.nodup_finRange q).filter _
    have hother_mem (l : Fin q) : l ∈ other ↔ l ≠ k := by
      simp [other, List.mem_finRange]
    have hother_len : other.length = q - 1 := by
      have hcard : other.toFinset.card = q - 1 := by
        have heq : other.toFinset = Finset.univ.erase k := by
          ext l; simp [hother_mem]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
      rw [← List.toFinset_card_of_nodup hother_nodup, hcard]
    let flipData : List (Fin q) := other.filter (fun l => !(controls l))
    let flipWires : List (BohrWorkSpace q) := flipData.map Sum.inl
    have hflip_nodup : flipWires.Nodup :=
      (hother_nodup.filter _).map (@Sum.inl_injective (Fin q) (Fin (q - 2)))
    have hflip_len : flipWires.length ≤ q - 1 := by
      rw [List.length_map, ← hother_len]
      exact List.length_filter_le _ _
    have hflip_mem_inl (l : Fin q) : Sum.inl l ∈ flipWires ↔ l ≠ k ∧ controls l = false := by
      simp [flipWires, flipData, hother_mem]
    have hflip_mem_inr (j : Fin (q - 2)) : Sum.inr j ∉ flipWires := by
      simp [flipWires]
    have hother_ne : other ≠ [] := by intro h; rw [h] at hother_len; simp at hother_len; omega
    obtain ⟨c0, cs, hother_eq⟩ := List.exists_cons_of_ne_nil hother_ne
    have hcs_len : cs.length = q - 2 := by
      have := congrArg List.length hother_eq
      simp only [hother_len, List.length_cons] at this
      omega
    let ws : List (BohrWorkSpace q) := (List.finRange (q - 2)).map Sum.inr
    have hws_len : ws.length = q - 2 := by simp [ws]
    have hws_nodup : ws.Nodup :=
      (List.nodup_finRange _).map (@Sum.inr_injective (Fin q) (Fin (q - 2)))
    let c0W : BohrWorkSpace q := Sum.inl c0
    let csW : List (BohrWorkSpace q) := cs.map Sum.inl
    have hcsW_len : csW.length = ws.length := by rw [List.length_map, hcs_len, hws_len]
    have hnd_cW : (c0W :: csW).Nodup := by
      have h : (other.map (Sum.inl : Fin q → BohrWorkSpace q)).Nodup :=
        hother_nodup.map (@Sum.inl_injective (Fin q) (Fin (q - 2)))
      simpa [hother_eq, c0W, csW] using h
    have hdist : ∀ a b, a ∈ c0W :: csW → b ∈ ws → a ≠ b := by
      intro a b ha hb
      simp only [ws, List.mem_map] at hb
      obtain ⟨j, _, rfl⟩ := hb
      have : ∃ l : Fin q, a = Sum.inl l := by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨c0, rfl⟩
        · obtain ⟨l, _, rfl⟩ := List.mem_map.mp ha'; exact ⟨l, rfl⟩
      obtain ⟨l, rfl⟩ := this
      exact Sum.inl_ne_inr
    let ctrlWire : BohrWorkSpace q := ws.getLastD c0W
    have hctrl_ne_k : ctrlWire ≠ Sum.inl k := by
      by_cases hws0 : ws = []
      · simp only [ctrlWire, hws0, List.getLastD_nil, c0W]
        intro h
        have hc0k : c0 = k := Sum.inl.inj h
        exact (hother_mem c0).mp (by rw [hother_eq]; exact List.mem_cons_self) hc0k
      · have hmem : ctrlWire ∈ ws := bohr_getLastD_mem ws c0W hws0
        obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem
        rw [← hj]
        exact Sum.inr_ne_inl
    obtain ⟨midWord, hmid_len, hmid_arb, hmid_T, hmid_mat⟩ :=
      bohr_controlled_one_word ctrlWire (Sum.inl k) hctrl_ne_k Ueff
    let fwdPlaced := bohrToffoliChain c0W csW ws hdist hws_nodup hnd_cW
    let revPlaced := bohrToffoliChainRev c0W csW ws hdist hws_nodup hnd_cW
    let fullWord : List (BohrMixedGate (BohrWorkSpace q)) :=
      bohrFlipList flipWires ++ fwdPlaced.map Sum.inl ++ midWord ++
        revPlaced.map Sum.inl ++ bohrFlipList flipWires
    refine ⟨fullWord, ?_, ?_, ?_, ?_⟩
    · have hfl := bohr_flipList_bills flipWires
      have hch := bohr_toffoliChain_bills c0W csW ws hcsW_len hdist hws_nodup hnd_cW
      rw [if_neg hq1]
      simp only [fullWord, fwdPlaced, revPlaced, List.length_append, List.length_map,
        hfl.1, hmid_len, hch.1, hch.2.2.1, csW, hcs_len]
      omega
    · have hfl := bohr_flipList_bills flipWires
      rw [if_neg hq1]
      simp only [fullWord, bohr_arb_append, hfl.2.1, bohr_arb_map_inl, hmid_arb]
      omega
    · have hfl := bohr_flipList_bills flipWires
      have hch := bohr_toffoliChain_bills c0W csW ws hcsW_len hdist hws_nodup hnd_cW
      simp only [fullWord, fwdPlaced, revPlaced, bohr_fixedT_append, hfl.2.2, bohr_fixedT_map_inl,
        hmid_T, hch.2.1, hch.2.2.2, csW, List.length_map, hcs_len]
      omega
    · have hchain := bohr_toffoliChain_matrix c0W csW ws hcsW_len hdist hws_nodup hnd_cW
      have hhkc : Sum.inl k ∉ c0W :: csW := by
        intro hkmem
        have : k ∈ other := by
          rw [hother_eq]
          rcases List.mem_cons.mp hkmem with he | he
          · exact Sum.inl.inj he ▸ List.mem_cons_self
          · obtain ⟨l, hl, hle⟩ := List.mem_map.mp he
            exact Sum.inl.inj hle ▸ List.mem_cons_of_mem _ hl
        exact (hother_mem k).mp this rfl
      have hhkw : Sum.inl k ∉ ws := by simp [ws]
      ext y x
      rw [Matrix.mul_apply, Finset.sum_eq_single (bohrCleanEmbed x)]
      · rw [bohrCleanPrepMatrix, if_pos rfl, mul_one]
        let F := bohrMixedMatrix (bohrFlipList flipWires)
        let Fwd := placedWordMatrix fwdPlaced
        let Mid := bohrMixedMatrix midWord
        let Rev := placedWordMatrix revPlaced
        have hfull : bohrMixedMatrix fullWord = F * Rev * Mid * Fwd * F := by
          simp only [fullWord, bohr_mixed_append, bohr_mixed_map_inl, F, Fwd, Mid, Rev,
            Matrix.mul_assoc]
        rw [hfull]
        let x1 : Basis (BohrWorkSpace q) := bohrApplyFlips flipWires (bohrCleanEmbed x)
        have h1 : (F * Rev * Mid * Fwd * F) y (bohrCleanEmbed x) = (F * Rev * Mid * Fwd) y x1 :=
          bohr_mul_perm_apply _ F (bohrApplyFlips flipWires) (bohr_flipList_matrix flipWires) y _
        let x2 : Basis (BohrWorkSpace q) := bohrToffoliChainMap c0W csW ws x1
        have h2 : (F * Rev * Mid * Fwd) y x1 = (F * Rev * Mid) y x2 :=
          bohr_mul_perm_apply _ Fwd (bohrToffoliChainMap c0W csW ws) hchain.1 y x1
        let y1 : Basis (BohrWorkSpace q) := bohrApplyFlips flipWires y
        have h3 : (F * Rev * Mid) y x2 = (Rev * Mid) y1 x2 := by
          rw [Matrix.mul_assoc]
          exact bohr_perm_mul_apply F (Rev * Mid) (bohrApplyFlips flipWires)
            (bohr_applyFlips_invol flipWires hflip_nodup) (bohr_flipList_matrix flipWires) y x2
        rw [h1, h2, h3]
        have hx1_zero : ∀ w ∈ ws, x1 w = 0 := by
          intro w hw
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw
          dsimp [x1]
          rw [bohr_applyFlips_nodup flipWires hflip_nodup, if_neg (hflip_mem_inr j)]
          rfl
        have hx2_eval := bohr_toffoliChainMap_eval c0W csW ws hcsW_len hdist hws_nodup hnd_cW x1 hx1_zero
        have hx1_other (l : Fin q) (hl : l ≠ k) :
            x1 (Sum.inl l) = if decide (x l = 1) = controls l then 1 else 0 := by
          dsimp [x1]
          rw [bohr_applyFlips_nodup flipWires hflip_nodup]
          by_cases hcl : controls l = false
          · rw [if_pos ((hflip_mem_inl l).mpr ⟨hl, hcl⟩)]
            change x l + 1 = _
            generalize hxl : x l = bxl
            fin_cases bxl <;> simp [hcl]
          · have hct : controls l = true := Bool.eq_true_of_not_eq_false hcl
            rw [if_neg (fun h => hcl ((hflip_mem_inl l).mp h).2)]
            change x l = _
            generalize hxl : x l = bxl
            fin_cases bxl <;> simp [hct]
        have hx1_k : x1 (Sum.inl k) = x k := by
          dsimp [x1]
          rw [bohr_applyFlips_nodup flipWires hflip_nodup,
            if_neg (fun h => ((hflip_mem_inl k).mp h).1 rfl)]
          rfl
        have hctrl_iff : x2 ctrlWire = 1 ↔ ∀ l : Fin q, l ≠ k → bohrBitEquiv x l = controls l := by
          change bohrToffoliChainMap c0W csW ws x1 (ws.getLastD c0W) = 1 ↔ _
          rw [hx2_eval.2]
          have hfold_one : ∀ (xs : List (BohrWorkSpace q)),
              xs.foldl (fun acc u => acc * x1 u) (1 : Qubit) = 1 ↔ ∀ u ∈ xs, x1 u = 1 := by
            intro xs
            have hgen : ∀ (a : Qubit),
                xs.foldl (fun acc u => acc * x1 u) a = 1 ↔ a = 1 ∧ ∀ u ∈ xs, x1 u = 1 := by
              induction xs with
              | nil => intro a; simp
              | cons u us ih =>
                intro a
                rw [List.foldl_cons, ih]
                have hmul : a * x1 u = 1 ↔ a = 1 ∧ x1 u = 1 := by
                  generalize hxu : x1 u = bxu
                  fin_cases a <;> fin_cases bxu <;> decide
                simp [hmul, and_assoc]
            simpa using hgen 1
          rw [hfold_one]
          constructor
          · intro hall l hl
            have hmem : Sum.inl l ∈ c0W :: csW := by
              have hl' : l ∈ other := (hother_mem l).mpr hl
              rw [hother_eq] at hl'
              rcases List.mem_cons.mp hl' with rfl | hcs'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hcs')
            have h1 := hall (Sum.inl l) hmem
            rw [hx1_other l hl] at h1
            by_contra hne
            simp [bohrBitEquiv] at hne
            simp [hne] at h1
          · intro hall u hu
            have : ∃ l : Fin q, l ≠ k ∧ u = Sum.inl l := by
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact ⟨c0, (hother_mem c0).mp (by rw [hother_eq]; exact List.mem_cons_self), rfl⟩
              · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hu'
                exact ⟨l, (hother_mem l).mp (by rw [hother_eq]; exact List.mem_cons_of_mem _ hl), rfl⟩
            obtain ⟨l, hl, rfl⟩ := this
            rw [hx1_other l hl]
            have := hall l hl
            simp [bohrBitEquiv] at this
            simp [this]
        let x2_0 : Basis (BohrWorkSpace q) := Function.update x2 (Sum.inl k) 0
        let x2_1 : Basis (BohrWorkSpace q) := Function.update x2 (Sum.inl k) 1
        have hx2_01 : x2_0 ≠ x2_1 := fun h => by
          have := congrFun h (Sum.inl k); simp [x2_0, x2_1] at this
        have hRev_eval (b : Qubit) (v : Basis (BohrWorkSpace q)) :
            Rev v (Function.update x2 (Sum.inl k) b) =
              if v = Function.update x1 (Sum.inl k) b then 1 else 0 := by
          have hupd : Function.update x2 (Sum.inl k) b =
              bohrToffoliChainMap c0W csW ws (Function.update x1 (Sum.inl k) b) :=
            (bohr_toffoliChainMap_update_other c0W csW ws (Sum.inl k) b hhkc hhkw x1).symm
          rw [hupd]
          have hmul : (Rev * Fwd) v (Function.update x1 (Sum.inl k) b) =
              (1 : CMatrix _ _) v (Function.update x1 (Sum.inl k) b) :=
            congrArg (fun M : CMatrix _ _ => M v (Function.update x1 (Sum.inl k) b)) hchain.2
          rw [bohr_mul_perm_apply Rev Fwd (bohrToffoliChainMap c0W csW ws) hchain.1] at hmul
          simpa [Matrix.one_apply] using hmul
        have hRM : (Rev * Mid) y1 x2 =
            Rev y1 x2_0 * Mid x2_0 x2 + Rev y1 x2_1 * Mid x2_1 x2 := by
          rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({x2_0, x2_1} : Finset _))]
          · rw [Finset.sum_pair hx2_01]
          · intro z _ hz
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
            have hnot : ¬(∀ w, w ≠ Sum.inl k → z w = x2 w) := by
              intro hzx
              generalize hzk : z (Sum.inl k) = bzk
              fin_cases bzk
              · exact hz.1 (funext fun w => by
                  by_cases hw : w = Sum.inl k <;> simp [x2_0, hw, hzk, hzx])
              · exact hz.2 (funext fun w => by
                  by_cases hw : w = Sum.inl k <;> simp [x2_1, hw, hzk, hzx])
            rw [show Mid z x2 = _ from hmid_mat z x2, if_neg hnot, mul_zero]
        rw [hRM, hRev_eval 0 y1, hRev_eval 1 y1]
        have hx2_k : x2 (Sum.inl k) = x k := by
          rw [show x2 (Sum.inl k) = x1 (Sum.inl k) from hx2_eval.1 (Sum.inl k) hhkw, hx1_k]
        have hMid0 : Mid x2_0 x2 = if x2 ctrlWire = 1 then Ueff.val 0 (x k) else if 0 = x k then 1 else 0 := by
          rw [show Mid x2_0 x2 = _ from hmid_mat x2_0 x2, if_pos (fun w hw => by simp [x2_0, hw])]
          simp [x2_0, hx2_k]
        have hMid1 : Mid x2_1 x2 = if x2 ctrlWire = 1 then Ueff.val 1 (x k) else if 1 = x k then 1 else 0 := by
          rw [show Mid x2_1 x2 = _ from hmid_mat x2_1 x2, if_pos (fun w hw => by simp [x2_1, hw])]
          simp [x2_1, hx2_k]
        rw [hMid0, hMid1]
        rw [Matrix.mul_apply]
        by_cases hy0 : ∀ j : Fin (q - 2), y (Sum.inr j) = 0
        · let yData : Basis (Fin q) := fun i => y (Sum.inl i)
          have hy_emb : y = bohrCleanEmbed yData := by
            funext w
            cases w with
            | inl i => rfl
            | inr j => exact hy0 j
          rw [Finset.sum_eq_single yData]
          · rw [bohrCleanPrepMatrix, if_pos hy_emb, one_mul, Matrix.submatrix_apply]
            have hy1_iff (b : Qubit) :
                y1 = Function.update x1 (Sum.inl k) b ↔
                  (∀ l, l ≠ k → yData l = x l) ∧ yData k = b := by
              constructor
              · intro he
                refine ⟨fun l hl => ?_, ?_⟩
                · have h1 := congrFun he (Sum.inl l)
                  simp only [Function.update_of_ne (fun h => hl (Sum.inl.inj h))] at h1
                  dsimp [y1, x1] at h1
                  rw [bohr_applyFlips_nodup flipWires hflip_nodup,
                    bohr_applyFlips_nodup flipWires hflip_nodup] at h1
                  simp only [bohrCleanEmbed, Sum.elim_inl] at h1
                  split_ifs at h1
                  · exact add_right_cancel h1
                  · exact h1
                · have h1 := congrFun he (Sum.inl k)
                  simp only [Function.update_self] at h1
                  dsimp [y1] at h1
                  rw [bohr_applyFlips_nodup flipWires hflip_nodup,
                    if_neg (fun h => ((hflip_mem_inl k).mp h).1 rfl)] at h1
                  exact h1
              · rintro ⟨hrest, hk⟩
                funext w
                cases w with
                | inl l =>
                  by_cases hlk : l = k
                  · subst hlk
                    simp only [Function.update_self]
                    dsimp [y1]
                    rw [bohr_applyFlips_nodup flipWires hflip_nodup,
                      if_neg (fun h => ((hflip_mem_inl l).mp h).1 rfl)]
                    exact hk
                  · simp only [Function.update_of_ne (fun h => hlk (Sum.inl.inj h))]
                    dsimp [y1, x1]
                    rw [bohr_applyFlips_nodup flipWires hflip_nodup,
                      bohr_applyFlips_nodup flipWires hflip_nodup]
                    simp only [bohrCleanEmbed, Sum.elim_inl]
                    have hyl : y (Sum.inl l) = x l := hrest l hlk
                    rw [hyl]
                | inr j =>
                  simp only [Function.update_of_ne Sum.inr_ne_inl]
                  dsimp [y1, x1]
                  simp only [bohr_applyFlips_nodup flipWires hflip_nodup, hflip_mem_inr j,
                    ↓reduceIte, bohrCleanEmbed, Sum.elim_inr]
                  exact hy0 j
            simp only [hy1_iff 0, hy1_iff 1]
            unfold bohrGrayFullyControlled
            by_cases hrest : ∀ l, l ≠ k → yData l = x l
            · by_cases hctrl : x2 ctrlWire = 1
              · have hcond_x : ∀ l, l ≠ k → bohrBitEquiv x l = controls l := hctrl_iff.mp hctrl
                have hcond_y : ∀ l, l ≠ k → bohrBitEquiv yData l = controls l := fun l hl => by
                  simpa [bohrBitEquiv, hrest l hl] using hcond_x l hl
                conv_rhs => rw [if_pos ⟨hcond_y, hcond_x⟩]
                rw [if_pos hctrl, if_pos hctrl]
                generalize hyk : yData k = byk
                fin_cases byk
                · simp only [Fin.zero_eta, Fin.isValue, Fin.zero_ne_one, eq_true hrest,
                    and_true, and_false, ↓reduceIte, one_mul, zero_mul, add_zero]
                  simpa only [Ueff, bohrBitEquiv, Equiv.coe_fn_mk, hyk] using
                    bohr_targetPolarizedU_apply (controls k) U 0 (x k)
                · simp only [Fin.mk_one, Fin.isValue, Ne.symm Fin.zero_ne_one, eq_true hrest,
                    and_true, and_false, ↓reduceIte, one_mul, zero_mul, zero_add]
                  simpa only [Ueff, bohrBitEquiv, Equiv.coe_fn_mk, hyk] using
                    bohr_targetPolarizedU_apply (controls k) U 1 (x k)
              · have hnot_x : ¬(∀ l, l ≠ k → bohrBitEquiv x l = controls l) := hctrl_iff.not.mp hctrl
                conv_rhs => rw [if_neg (fun h => hnot_x h.2)]
                rw [if_neg hctrl, if_neg hctrl]
                have heq_iff : bohrBitEquiv yData = bohrBitEquiv x ↔ yData k = x k := by
                  rw [bohrBitEquiv.apply_eq_iff_eq]
                  constructor
                  · intro h; exact congrFun h k
                  · intro hk; funext l; exact if hl : l = k then hl ▸ hk else hrest l hl
                simp only [heq_iff]
                generalize hyk : yData k = byk; generalize hxk : x k = bxk
                fin_cases byk <;> fin_cases bxk <;>
                  simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.zero_ne_one,
                    Ne.symm Fin.zero_ne_one, eq_true hrest, and_true, and_false,
                    ↓reduceIte, one_mul, zero_mul, mul_zero, add_zero, zero_add]
            · have hne_xy : bohrBitEquiv yData ≠ bohrBitEquiv x := fun h => hrest fun l _ =>
                congrFun (bohrBitEquiv.injective h) l
              have hnot_both : ¬((∀ l, l ≠ k → bohrBitEquiv yData l = controls l) ∧
                  (∀ l, l ≠ k → bohrBitEquiv x l = controls l)) := by
                rintro ⟨hyc, hxc⟩
                exact hrest fun l hl => by
                  have h1 := (hyc l hl).trans (hxc l hl).symm
                  simp only [bohrBitEquiv, Equiv.coe_fn_mk] at h1
                  generalize hyl : yData l = byl at h1
                  generalize hxl : x l = bxl at h1
                  fin_cases byl <;> fin_cases bxl <;> simp_all
              simp only [hrest, false_and, ↓reduceIte, zero_mul, add_zero, hne_xy, hnot_both]
          · intro x' _ hx'
            have hne : y ≠ bohrCleanEmbed x' := fun h => hx' (funext fun i => (congrFun h (Sum.inl i)).symm)
            simp [bohrCleanPrepMatrix, hne]
          · simp
        · push_neg at hy0
          obtain ⟨j₀, hj₀⟩ := hy0
          have hy1_ne (b : Qubit) : y1 ≠ Function.update x1 (Sum.inl k) b := by
            intro h
            have h1 := congrFun h (Sum.inr j₀)
            simp only [Function.update_of_ne Sum.inr_ne_inl] at h1
            dsimp [y1, x1] at h1
            simp only [bohr_applyFlips_nodup flipWires hflip_nodup, hflip_mem_inr j₀,
              ↓reduceIte, bohrCleanEmbed, Sum.elim_inr] at h1
            exact hj₀ h1
          rw [if_neg (hy1_ne 0), if_neg (hy1_ne 1), zero_mul, zero_mul, add_zero]
          symm
          refine Finset.sum_eq_zero fun x' _ => ?_
          have hne : y ≠ bohrCleanEmbed x' := fun h => hj₀ (by simpa [bohrCleanEmbed] using congrFun h (Sum.inr j₀))
          simp [bohrCleanPrepMatrix, hne]
      · intro z _ hz; simp [bohrCleanPrepMatrix, hz]
      · simp

private theorem bohr_streaming_unitary_control_word {q : ℕ} (hq : 0 < q)
    (A : Matrix (BohrBitWord q) (BohrBitWord q) ℂ) (hA : Aᴴ * A = 1) :
    ∃ word : List (BohrControlledInstruction q),
      word.length ≤ 4 ^ q * (2 * q - 1) ∧
      (∀ L ∈ word, L.2.2ᴴ * L.2.2 = 1) ∧
      bohrControlledProgram word 1 = A := by
  have hx_unit : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * !![0, 1; 1, 0] = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp bohr_flip_qubit.property
  have htwo_to_ctrl (x y : BohrBitWord q) (hxy : x ≠ y)
      (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : Uᴴ * U = 1) :
      ∃ word : List (BohrControlledInstruction q), word.length ≤ 2 * q - 1 ∧
        (∀ L ∈ word, L.2.2ᴴ * L.2.2 = 1) ∧
        ∀ X, bohrControlledProgram word X = bohrGrayTwoLevel x y U * X := by
    obtain ⟨path, hp, hadj, hblock, hcount⟩ := bohr_gray_two_level_reduction x y hxy U
    have hfwd (ps : List (BohrBitWord q × BohrBitWord q))
        (hps : ∀ p ∈ ps, (bohrGrayDifference p.1 p.2).card = 1) :
        ∃ w : List (BohrControlledInstruction q), w.length = ps.length ∧
          (∀ L ∈ w, L.2.2ᴴ * L.2.2 = 1) ∧
          ∀ X, bohrControlledProgram w X = ((bohrGrayPermutation ps).permMatrix ℂ)ᴴ * X := by
      induction ps with
      | nil => exact ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim, fun X => by simp [bohrControlledProgram, bohrGrayPermutation]⟩
      | cons p rest ih =>
        have hstep := hps p List.mem_cons_self
        have hne : p.1 ≠ p.2 := fun he => by rw [he] at hstep; simp [bohrGrayDifference] at hstep
        obtain ⟨k, hk⟩ := bohr_gray_adjacent_is_controlled p.1 p.2 hstep !![0, 1; 1, 0]
        obtain ⟨w, hwlen, hwu, hweval⟩ := ih (fun r hr => hps r (List.mem_cons_of_mem _ hr))
        let L : BohrControlledInstruction q := (k, p.1, !![0, 1; 1, 0])
        have hswap : bohrGrayTwoLevel p.1 p.2 (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
            (Equiv.swap p.1 p.2).permMatrix ℂ := by
          ext i j
          by_cases hi : i = p.1
          · subst hi
            by_cases hj : j = p.1
            · subst hj; simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
                Equiv.toPEquiv_apply, hne.symm]
            · simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
                Equiv.toPEquiv_apply, hj, eq_comm]
          · by_cases hi' : i = p.2
            · subst hi'
              by_cases hj : j = p.1
              · subst hj; simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
                  Equiv.toPEquiv_apply, hne.symm]
              · by_cases hj' : j = p.2
                · subst hj'; simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
                    Equiv.toPEquiv_apply, hne, hne.symm]
                · simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
                    Equiv.toPEquiv_apply, hne.symm, hj, hj', Ne.symm hj]
            · simp [bohrGrayTwoLevel, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
                Equiv.toPEquiv_apply, Equiv.swap_apply_of_ne_of_ne hi hi', hi, hi']
        refine ⟨L :: w, by simp [hwlen], fun M hM => ?_, fun X => ?_⟩
        · rcases List.mem_cons.mp hM with rfl | hM'; exact hx_unit; exact hwu M hM'
        · have hL : bohrControlledOperator L = (Equiv.swap p.1 p.2).permMatrix ℂ := hk.symm.trans hswap
          change bohrControlledProgram w (bohrControlledOperator L * X) = _
          rw [hweval, hL]
          have he : bohrGrayPermutation (p :: rest) = bohrGrayPermutation rest * Equiv.swap p.1 p.2 := rfl
          rw [he, Matrix.permMatrix_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_permMatrix]
          simp [Matrix.mul_assoc]
    obtain ⟨front, hf, hfu, hfront⟩ := hfwd path hp
    obtain ⟨back, hb, hbu, hback⟩ := hfwd path.reverse (fun p h => hp p (List.mem_reverse.mp h))
    obtain ⟨k, hk⟩ := bohr_gray_adjacent_is_controlled (bohrGrayPermutation path x) y hadj U
    let mid : BohrControlledInstruction q := (k, bohrGrayPermutation path x, U)
    have hperm_rev : bohrGrayPermutation path.reverse = (bohrGrayPermutation path).symm := by
      have happ (u v : List (BohrBitWord q × BohrBitWord q)) :
          bohrGrayPermutation (u ++ v) = (bohrGrayPermutation u).trans (bohrGrayPermutation v) := by
        induction u with
        | nil => simp [bohrGrayPermutation]
        | cons p u ih => simp [bohrGrayPermutation, ih, Equiv.trans_assoc]
      have hgen : ∀ ps : List (BohrBitWord q × BohrBitWord q),
          bohrGrayPermutation ps.reverse = (bohrGrayPermutation ps).symm := by
        intro ps
        induction ps with
        | nil => rfl
        | cons p ps ih =>
          simp only [List.reverse_cons, happ, ih, bohrGrayPermutation, Equiv.trans_refl]
          ext z; simp [Equiv.symm_trans_apply]
      exact hgen path
    refine ⟨front ++ mid :: back, ?_, ?_, ?_⟩
    · rw [List.length_append, List.length_cons, hf, hb, List.length_reverse]; omega
    · intro M hM
      rcases List.mem_append.mp hM with h1 | h2
      · exact hfu M h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact hU
        · exact hbu M h3
    · intro X
      rw [show bohrControlledProgram (front ++ mid :: back) X =
          bohrControlledProgram back (bohrControlledOperator mid * bohrControlledProgram front X) by
        simp only [bohrControlledProgram, List.foldl_append, List.foldl_cons]]
      rw [hback, hperm_rev, Matrix.conjTranspose_permMatrix, show bohrControlledOperator mid = _ from hk.symm,
        hfront, ← hblock]
      simp only [Matrix.mul_assoc]
      rfl
  obtain ⟨twoWord, hlen, htwo, hret⟩ := bohr_streaming_bit_word hq A hA
  have hlift : ∀ (ws : List (BohrTwoLevelInstruction (BohrBitWord q))),
      (∀ L ∈ ws, L.1 ≠ L.2.1 ∧ L.2.2ᴴ * L.2.2 = 1) →
      ∃ cs : List (BohrControlledInstruction q), cs.length ≤ ws.length * (2 * q - 1) ∧
        (∀ L ∈ cs, L.2.2ᴴ * L.2.2 = 1) ∧
        ∀ X, bohrControlledProgram cs X = bohrTwoLevelProgram ws X := by
    intro ws hws
    induction ws with
    | nil => exact ⟨[], by simp, fun _ h => (List.not_mem_nil h).elim, fun _ => rfl⟩
    | cons L rest ih =>
      have hL := hws L List.mem_cons_self
      obtain ⟨hd, hhl, hhu, hhe⟩ := htwo_to_ctrl L.1 L.2.1 hL.1 L.2.2 hL.2
      obtain ⟨tl, htl, htu, hte⟩ := ih (fun M hM => hws M (List.mem_cons_of_mem _ hM))
      refine ⟨hd ++ tl, ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_cons, Nat.add_mul, one_mul]; omega
      · intro M hM
        rcases List.mem_append.mp hM with h1 | h2
        · exact hhu M h1
        · exact htu M h2
      · intro X
        rw [show bohrControlledProgram (hd ++ tl) X = bohrControlledProgram tl (bohrControlledProgram hd X) by
          simp only [bohrControlledProgram, List.foldl_append], hte, hhe]
        rfl
  obtain ⟨cs, hcs_len, hcs_u, hcs_eval⟩ := hlift twoWord htwo
  exact ⟨cs, hcs_len.trans (Nat.mul_le_mul_right _ hlen), hcs_u, (hcs_eval 1).trans hret⟩

/-- Exact clean-workspace placed mixed-alphabet circuit realizing any q-qubit unitary
on `Fin q ⊕ Fin (q - 2)` within the manuscript bills `(92 q^2 4^q, 8 q 4^q, 28 q^2 4^q)`. -/
theorem bohr_streaming_workspace_mixed_word {q : ℕ} (hq : 0 < q)
    (A : Matrix (BohrBitWord q) (BohrBitWord q) ℂ) (hA : Aᴴ * A = 1) :
    ∃ word : List (BohrMixedGate (BohrWorkSpace q)),
      word.length ≤ 92 * q ^ 2 * 4 ^ q ∧
      bohrArbitrarySlots word ≤ 8 * q * 4 ^ q ∧
      bohrFixedTCount word ≤ 28 * q ^ 2 * 4 ^ q ∧
      bohrMixedMatrix word * bohrCleanPrepMatrix q =
        bohrCleanPrepMatrix q * A.submatrix bohrBitEquiv bohrBitEquiv := by
  obtain ⟨cs, hcs_len, hcs_u, hcs_eval⟩ := bohr_streaming_unitary_control_word hq A hA
  let slotCap := if q = 1 then 1 else 2 * (q - 2) * 19 + 2 * (q - 1) + 6
  let arbCap := if q = 1 then 1 else 4
  let tCap := 2 * (q - 2) * 7
  have hbuild : ∀ (ls : List (BohrControlledInstruction q)),
      (∀ L ∈ ls, L.2.2ᴴ * L.2.2 = 1) →
      ∃ word : List (BohrMixedGate (BohrWorkSpace q)),
        word.length ≤ ls.length * slotCap ∧
        bohrArbitrarySlots word ≤ ls.length * arbCap ∧
        bohrFixedTCount word ≤ ls.length * tCap ∧
        bohrMixedMatrix word * bohrCleanPrepMatrix q =
          bohrCleanPrepMatrix q * (bohrControlledProgram ls 1).submatrix bohrBitEquiv bohrBitEquiv := by
    intro ls hls
    induction ls with
    | nil =>
      refine ⟨[], by simp, by simp [bohrArbitrarySlots], by simp [bohrFixedTCount], ?_⟩
      simp [bohrMixedMatrix, bohrControlledProgram, Matrix.submatrix_one_equiv]
    | cons L rest ih =>
      have hLu : L.2.2ᴴ * L.2.2 = 1 := hls L List.mem_cons_self
      let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨L.2.2, Matrix.mem_unitaryGroup_iff'.mpr hLu⟩
      obtain ⟨w1, h1l, h1a, h1t, h1m⟩ := bohr_controlled_block_workspace hq L.1 L.2.1 U
      obtain ⟨w2, h2l, h2a, h2t, h2m⟩ := ih (fun M hM => hls M (List.mem_cons_of_mem _ hM))
      have hfold_mul (M : Matrix (BohrBitWord q) (BohrBitWord q) ℂ) :
          bohrControlledProgram rest M = bohrControlledProgram rest 1 * M := by
        have hgen : ∀ (X Y : Matrix (BohrBitWord q) (BohrBitWord q) ℂ),
            bohrControlledProgram rest (X * Y) = bohrControlledProgram rest X * Y := by
          clear h2l h2a h2t h2m ih hls
          induction rest with
          | nil => intro X Y; rfl
          | cons G gs ihg =>
            intro X Y
            change bohrControlledProgram gs (bohrControlledOperator G * (X * Y)) =
              bohrControlledProgram gs (bohrControlledOperator G * X) * Y
            rw [← Matrix.mul_assoc, ihg]
        simpa using hgen 1 M
      refine ⟨w1 ++ w2, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_cons, Nat.add_mul, one_mul]; omega
      · rw [bohr_arb_append, List.length_cons, Nat.add_mul, one_mul]; omega
      · rw [bohr_fixedT_append, List.length_cons, Nat.add_mul, one_mul]; omega
      · rw [bohr_mixed_append, Matrix.mul_assoc, h1m, ← Matrix.mul_assoc, h2m, Matrix.mul_assoc,
          Matrix.submatrix_mul_equiv (bohrControlledProgram rest 1)
            (bohrGrayFullyControlled L.1 L.2.1 U.val) bohrBitEquiv bohrBitEquiv bohrBitEquiv]
        congr 2
        change bohrControlledProgram rest 1 * bohrControlledOperator L =
          bohrControlledProgram rest (bohrControlledOperator L * 1)
        rw [Matrix.mul_one]
        exact (hfold_mul _).symm
  obtain ⟨word, hl, ha, ht, hmat⟩ := hbuild cs hcs_u
  have hbill := bohr_gray_mixed_alphabet_bill q (4 ^ q) hq le_rfl
  refine ⟨word, ?_, ?_, ?_, ?_⟩
  · exact hl.trans ((Nat.mul_le_mul_right _ hcs_len).trans hbill.1)
  · exact ha.trans ((Nat.mul_le_mul_right _ hcs_len).trans hbill.2.1)
  · exact ht.trans ((Nat.mul_le_mul_right _ hcs_len).trans hbill.2.2)
  · rwa [hcs_eval] at hmat

private theorem bohr_native_compile_mixed_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ {W : Type} [Fintype W] [DecidableEq W]
      (word : List (BohrMixedGate W)) (η : ℝ), 0 < η → η ≤ 1 →
      ∃ (out : List (PlacedGate W)) (z : ℂ), ‖z‖ = 1 ∧
        ‖placedWordMatrix out - z • bohrMixedMatrix word‖ ≤ bohrArbitrarySlots word * η ∧
        (out.length : ℝ) ≤ word.length + bohrArbitrarySlots word *
          (C * (1 + Real.log (1 / η)) ^ bohrNativeExponent) ∧
        (bohrPlacedTCount out : ℝ) ≤ bohrFixedTCount word + bohrArbitrarySlots word *
          (C * (1 + Real.log (1 / η)) ^ bohrNativeExponent) := by
  obtain ⟨C, hC, hcompiler⟩ := bohr_native_placed_one_qubit_cost
  refine ⟨C, hC, ?_⟩
  intro W _ _ word η hη hη₁
  have hsingle_u (q : W) (U : Matrix.unitaryGroup (Fin 2) ℂ) :
      (singleLift q U.val)ᴴ * singleLift q U.val = 1 := by
    apply relocate_isometry
    apply relocate_isometry
    exact local_product_isometry _ _ (relocate_isometry _ _ U.property.1) (by simp [IsEncoding])
  have hser (A B M N : CMatrix (Basis W) (Basis W)) (z w : ℂ) (hw : ‖w‖ = 1)
      (hA : Aᴴ * A = 1) (hN : Nᴴ * N = 1) :
      ‖A * B - (z * w) • (M * N)‖ ≤ ‖A - z • M‖ + ‖B - w • N‖ := by
    have hg (X : CMatrix (Basis W) (Basis W)) (hX : Xᴴ * X = 1) : ‖X‖ ≤ 1 :=
      matrix_unitary_norm_le_one ⟨X, Matrix.mem_unitaryGroup_iff'.mpr hX⟩
    rw [show A * B - (z * w) • (M * N) = A * (B - w • N) + (A - z • M) * (w • N) by
      rw [Matrix.mul_sub, sub_mul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul, mul_comm w z]
      abel]
    have h₁ : ‖A * (B - w • N)‖ ≤ ‖B - w • N‖ := (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (hg A hA))
    have h₂ : ‖(A - z • M) * (w • N)‖ ≤ ‖A - z • M‖ * ‖w‖ := by
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) (hg N hN)) (norm_nonneg _)
    have h₃ : ‖(A - z • M) * (w • N)‖ ≤ ‖A - z • M‖ := by simpa only [hw, mul_one] using h₂
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₃).trans_eq (add_comm _ _))
  let cost := C * (1 + Real.log (1 / η)) ^ bohrNativeExponent
  induction word with
  | nil => exact ⟨[], 1, norm_one, by simp [placedWordMatrix, bohrMixedMatrix, bohrArbitrarySlots],
      by simp [bohrArbitrarySlots], by simp [bohrPlacedTCount, bohrFixedTCount, bohrArbitrarySlots]⟩
  | cons g word ih =>
    obtain ⟨tail, z, hz, he, hl, ht⟩ := ih
    change (tail.length : ℝ) ≤ word.length + bohrArbitrarySlots word * cost at hl
    change (bohrPlacedTCount tail : ℝ) ≤ bohrFixedTCount word + bohrArbitrarySlots word * cost at ht
    cases g with
    | inl g =>
      refine ⟨g :: tail, z, hz, ?_, ?_, ?_⟩
      · have hb := hser (placedWordMatrix tail) g.matrix (bohrMixedMatrix word) g.matrix
          z 1 norm_one (placedWord_isometry tail) g.isometry
        simpa [placedWordMatrix, bohrMixedMatrix, bohrArbitrarySlots] using hb.trans (by simpa using he)
      · have hA : bohrArbitrarySlots (.inl g :: word) = bohrArbitrarySlots word := by simp [bohrArbitrarySlots]
        rw [List.length_cons, List.length_cons, Nat.cast_add, Nat.cast_add, hA]
        norm_num only [Nat.cast_one]
        change (tail.length : ℝ) + 1 ≤ word.length + 1 + bohrArbitrarySlots word * cost
        linarith
      · cases g with
        | single gate q =>
          by_cases h : gate == .t || gate == .tdg <;>
            simp [bohrPlacedTCount, bohrFixedTCount, bohrArbitrarySlots, h, Nat.cast_add, cost] at ht ⊢ <;>
            linarith
        | cx p => simpa [bohrPlacedTCount, bohrFixedTCount, bohrArbitrarySlots, cost] using ht
    | inr p =>
      obtain ⟨front, w, hw, hf, hflen⟩ := hcompiler p.1 p.2 η hη hη₁
      let raw := front.map NativeLetter.toPlaced
      have hraw : placedWordMatrix raw = nativeListMatrix front := rfl
      have hlen : (raw.length : ℝ) ≤ cost := by simpa [raw, cost] using hflen
      have hcount : (bohrPlacedTCount raw : ℝ) ≤ cost :=
        (by exact_mod_cast List.countP_le_length : (bohrPlacedTCount raw : ℝ) ≤ raw.length).trans hlen
      have hA : bohrArbitrarySlots (.inr p :: word) = bohrArbitrarySlots word + 1 := by simp [bohrArbitrarySlots]
      have hT : bohrFixedTCount (.inr p :: word) = bohrFixedTCount word := by simp [bohrFixedTCount]
      refine ⟨raw ++ tail, z * w, by rw [norm_mul, hz, hw, one_mul], ?_, ?_, ?_⟩
      · rw [placedWord_append, hraw, bohrMixedMatrix]
        refine (hser _ _ _ _ z w hw (placedWord_isometry tail) (hsingle_u p.1 p.2)).trans
          ((add_le_add he hf).trans ?_)
        simp [bohrArbitrarySlots, Nat.cast_add, add_mul, add_comm]
      · rw [List.length_append, List.length_cons, hA, Nat.cast_add, Nat.cast_add, Nat.cast_add]
        norm_num only [Nat.cast_one]
        change (raw.length : ℝ) + tail.length ≤ word.length + 1 + (bohrArbitrarySlots word + 1) * cost
        linarith
      · have hsum : bohrPlacedTCount (raw ++ tail) = bohrPlacedTCount raw + bohrPlacedTCount tail := by
          simp only [bohrPlacedTCount, List.countP_append]
        rw [hsum, hT, hA, Nat.cast_add, Nat.cast_add]
        norm_num only [Nat.cast_one]
        change (bohrPlacedTCount raw : ℝ) + bohrPlacedTCount tail ≤
          bohrFixedTCount word + (bohrArbitrarySlots word + 1) * cost
        linarith

set_option maxHeartbeats 400000 in
/-- End-to-end pure-native clean-workspace compilation of any q-qubit unitary with ONE
universal q-independent constant `C > 0`, exact gate/T/wire bills, and arbitrary-reference
trace-norm error `≤ (ε / 16) * traceNorm X` both on the full workspace and after discarding
the `q - 2` work wires. -/
theorem bohr_streaming_workspace_native_compile :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ}, 0 < q →
      ∀ (A : Matrix (BohrBitWord q) (BohrBitWord q) ℂ), Aᴴ * A = 1 →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        let B : ℕ := 92 * q ^ 2 * 4 ^ q
        let Aslots : ℕ := 8 * q * 4 ^ q
        let Tfixed : ℕ := 28 * q ^ 2 * 4 ^ q
        let ζ := ε / (32 * (max (Aslots : ℝ) 1))
        let L := C * (1 + Real.log (1 / ζ)) ^ bohrNativeExponent
        ∃ (out : List (PlacedGate (BohrWorkSpace q))),
          (out.length : ℝ) ≤ (B : ℝ) + (Aslots : ℝ) * L ∧
          (bohrPlacedTCount out : ℝ) ≤ (Tfixed : ℝ) + (Aslots : ℝ) * L ∧
          ∀ {R : Type} [Fintype R] [DecidableEq R]
            (X : Matrix (R × Basis (Fin q)) (R × Basis (Fin q)) ℂ),
            let P := (1 : Matrix R R ℂ) ⊗ₖ bohrCleanPrepMatrix q
            let N := (1 : Matrix R R ℂ) ⊗ₖ placedWordMatrix out
            let MA := (1 : Matrix R R ℂ) ⊗ₖ A.submatrix bohrBitEquiv bohrBitEquiv
            traceNorm (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ) ≤
              (ε / 16) * traceNorm X ∧
            traceNorm (krausMap ((bohrWorkDiscardKraus q).withReference R).op
              (N * (P * X * Pᴴ) * Nᴴ) - MA * X * MAᴴ) ≤
              (ε / 16) * traceNorm X := by
  obtain ⟨C, hC, hcompile⟩ := bohr_native_compile_mixed_uniform
  refine ⟨C, hC, ?_⟩
  intro q hq A hA ε hε hε₁ B Aslots Tfixed ζ L
  obtain ⟨word, hB, hAs, hT, hintertwine⟩ := bohr_streaming_workspace_mixed_word hq A hA
  have hAmax : (Aslots : ℝ) ≤ max (Aslots : ℝ) 1 := le_max_left _ _
  have hA1 : (1 : ℝ) ≤ max (Aslots : ℝ) 1 := le_max_right _ _
  have hζ : 0 < ζ := by change 0 < ε / (32 * max (Aslots : ℝ) 1); positivity
  have hζ₁ : ζ ≤ 1 := by
    change ε / (32 * max (Aslots : ℝ) 1) ≤ 1
    apply (div_le_iff₀ (by positivity)).2
    linarith
  obtain ⟨out, z, hz, herr, hlen, hcount⟩ := hcompile word ζ hζ hζ₁
  have hlog : 0 ≤ Real.log (1 / ζ) := Real.log_nonneg ((one_le_div hζ).2 hζ₁)
  have hL : 0 ≤ L := by change 0 ≤ C * (1 + Real.log (1 / ζ)) ^ bohrNativeExponent; positivity
  have hs : (bohrArbitrarySlots word : ℝ) ≤ (Aslots : ℝ) := by exact_mod_cast hAs
  have hB' : (word.length : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hT' : (bohrFixedTCount word : ℝ) ≤ (Tfixed : ℝ) := by exact_mod_cast hT
  refine ⟨out,
    hlen.trans (add_le_add hB' (mul_le_mul_of_nonneg_right hs hL)),
    hcount.trans (add_le_add hT' (mul_le_mul_of_nonneg_right hs hL)), ?_⟩
  intro R _ _ X P N MA
  let M := (1 : Matrix R R ℂ) ⊗ₖ bohrMixedMatrix word
  have hMP : M * P = P * MA := by
    dsimp [M, P, MA]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hintertwine]
  have hexact : M * (P * X * Pᴴ) * Mᴴ = P * (MA * X * MAᴴ) * Pᴴ := by
    calc
      M * (P * X * Pᴴ) * Mᴴ = (M * P) * X * (M * P)ᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = (P * MA) * X * (P * MA)ᴴ := by rw [hMP]
      _ = P * (MA * X * MAᴴ) * Pᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hP_iso : Pᴴ * P = 1 := by
    dsimp [P]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, bohr_cleanPrep_isometry q, Matrix.one_kronecker_one]
  have hXpad_norm : traceNorm (P * X * Pᴴ) ≤ traceNorm X := by
    let prepKraus : KrausFamily (R × Basis (Fin q)) (R × Basis (BohrWorkSpace q)) Unit :=
      ⟨fun _ => P, by simpa using hP_iso⟩
    have hGram : (∑ k : Unit, (prepKraus.op k)ᴴ * prepKraus.op k) ≤
        (1 : ℝ) • (1 : Matrix (R × Basis (Fin q)) (R × Basis (Fin q)) ℂ) := by
      rw [prepKraus.complete, one_smul]
    have h := bohr_rectangular_kraus_trace_norm_bound prepKraus.op (by norm_num : (0 : ℝ) ≤ 1) hGram X
    simpa [prepKraus, krausMap] using h
  have hfull_err : traceNorm (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ) ≤
      (ε / 16) * traceNorm X := by
    rw [← hexact]
    have h1 := bohr_native_compile_reference_error word out z hz ζ herr (P * X * Pᴴ)
    have hb : (bohrArbitrarySlots word : ℝ) * ζ ≤ ε / 32 := by
      change (bohrArbitrarySlots word : ℝ) * (ε / (32 * max (Aslots : ℝ) 1)) ≤ ε / 32
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).2
      have h := mul_le_mul_of_nonneg_right (hs.trans hAmax) hε.le
      nlinarith only [h]
    have h2 : 2 * ((bohrArbitrarySlots word : ℝ) * ζ) * traceNorm (P * X * Pᴴ) ≤
        (ε / 16) * traceNorm X := by
      calc
        2 * ((bohrArbitrarySlots word : ℝ) * ζ) * traceNorm (P * X * Pᴴ)
          ≤ (ε / 16) * traceNorm (P * X * Pᴴ) :=
            mul_le_mul_of_nonneg_right (by linarith) (traceNorm_nonneg_all _)
        _ ≤ (ε / 16) * traceNorm X := mul_le_mul_of_nonneg_left hXpad_norm (by positivity)
    exact h1.trans h2
  refine ⟨hfull_err, ?_⟩
  have hdisc_exact : krausMap ((bohrWorkDiscardKraus q).withReference R).op
      (P * (MA * X * MAᴴ) * Pᴴ) = MA * X * MAᴴ :=
    bohr_workDiscard_cleanPrep q (MA * X * MAᴴ)
  rw [← hdisc_exact]
  have hlin : krausMap ((bohrWorkDiscardKraus q).withReference R).op (N * (P * X * Pᴴ) * Nᴴ) -
      krausMap ((bohrWorkDiscardKraus q).withReference R).op (P * (MA * X * MAᴴ) * Pᴴ) =
      krausMap ((bohrWorkDiscardKraus q).withReference R).op
        (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ) := by
    unfold krausMap
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hlin]
  have hGram : (∑ k, (((bohrWorkDiscardKraus q).withReference R).op k)ᴴ *
      ((bohrWorkDiscardKraus q).withReference R).op k) ≤
      (1 : ℝ) • (1 : Matrix (R × Basis (BohrWorkSpace q)) (R × Basis (BohrWorkSpace q)) ℂ) := by
    rw [((bohrWorkDiscardKraus q).withReference R).complete, one_smul]
  have hcontr := bohr_rectangular_kraus_trace_norm_bound
    ((bohrWorkDiscardKraus q).withReference R).op (by norm_num : (0 : ℝ) ≤ 1) hGram
    (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ)
  have hcontr' :
      traceNorm (krausMap ((bohrWorkDiscardKraus q).withReference R).op
        (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ)) ≤
      traceNorm (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ) := by
    simpa only [one_mul] using hcontr
  exact hcontr'.trans hfull_err

end CleanWorkspace

section StrictHSTCX

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Exact expansion of every `PlacedGate` into the strict `{H, S, T, CX}` alphabet
(`NativeLetter W`), using `S† = S³`, `Z = S²`, `X = H S² H`, and `T† = S³ T`. -/
def bohrPlacedToNative : PlacedGate W → List (NativeLetter W)
  | .single .h w => [.single .h w]
  | .single .s w => [.single .s w]
  | .single .sdg w => [.single .s w, .single .s w, .single .s w]
  | .single .x w => [.single .h w, .single .s w, .single .s w, .single .h w]
  | .single .z w => [.single .s w, .single .s w]
  | .single .t w => [.single .t w]
  | .single .tdg w => [.single .s w, .single .s w, .single .s w, .single .t w]
  | .cx p => [.cx p]

/-- Expand a `PlacedGate` word into a strict `{H, S, T, CX}` word. -/
def bohrExpandToNative (w : List (PlacedGate W)) : List (NativeLetter W) :=
  w.flatMap bohrPlacedToNative

/-- Literal `T`-gate count of a strict `{H, S, T, CX}` word. -/
def bohrNativeTCount (w : List (NativeLetter W)) : ℕ :=
  w.countP (fun g => match g with | .single .t _ => true | _ => false)

private theorem bohr_oneGate_sdg_eq :
    OneGate.s.matrix * OneGate.s.matrix * OneGate.s.matrix = OneGate.sdg.matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [OneGate.matrix, SingleClifford.matrix, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem bohr_oneGate_z_eq :
    OneGate.s.matrix * OneGate.s.matrix = OneGate.z.matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [OneGate.matrix, SingleClifford.matrix, zMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem bohr_oneGate_x_eq :
    OneGate.h.matrix * OneGate.s.matrix * OneGate.s.matrix * OneGate.h.matrix =
      OneGate.x.matrix := by
  have hh : hadamardCoefficient * hadamardCoefficient = (1 / 2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  have hmul : OneGate.h.matrix * OneGate.z.matrix * OneGate.h.matrix = OneGate.x.matrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OneGate.matrix, SingleClifford.matrix, zMatrix, xMatrix, Matrix.mul_apply,
        Fin.sum_univ_succ] <;> (ring_nf; try linear_combination 2 * hh; try linear_combination -2 * hh)
  calc
    OneGate.h.matrix * OneGate.s.matrix * OneGate.s.matrix * OneGate.h.matrix
      = OneGate.h.matrix * (OneGate.s.matrix * OneGate.s.matrix) * OneGate.h.matrix := by
          simp only [Matrix.mul_assoc]
    _ = OneGate.h.matrix * OneGate.z.matrix * OneGate.h.matrix := by rw [bohr_oneGate_z_eq]
    _ = OneGate.x.matrix := hmul

private theorem bohr_oneGate_tdg_eq :
    OneGate.t.matrix * (OneGate.s.matrix * (OneGate.s.matrix * OneGate.s.matrix)) =
      OneGate.tdg.matrix := by
  calc
    OneGate.t.matrix * (OneGate.s.matrix * (OneGate.s.matrix * OneGate.s.matrix))
      = OneGate.t.matrix * ((OneGate.t.matrix ^ 2) *
          ((OneGate.t.matrix ^ 2) * (OneGate.t.matrix ^ 2))) := by rw [native_t_square]
    _ = OneGate.t.matrix ^ 7 := by
          simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
    _ = OneGate.tdg.matrix := native_t_inverse

private theorem bohr_placedToNative_matrix (g : PlacedGate W) :
    nativeListMatrix (bohrPlacedToNative g) = g.matrix := by
  cases g with
  | cx p =>
    simp [bohrPlacedToNative, nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced]
  | single og w =>
    cases og with
    | h =>
      simp [bohrPlacedToNative, nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced,
        NativeSingle.toOne]
    | s =>
      simp [bohrPlacedToNative, nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced,
        NativeSingle.toOne]
    | t =>
      simp [bohrPlacedToNative, nativeListMatrix, placedWordMatrix, NativeLetter.toPlaced,
        NativeSingle.toOne]
    | sdg =>
      simp only [bohrPlacedToNative, nativeListMatrix, List.map_cons, List.map_nil,
        placedWordMatrix, Matrix.one_mul, NativeLetter.toPlaced, NativeSingle.toOne,
        PlacedGate.matrix]
      change singleLift w OneGate.s.matrix * singleLift w OneGate.s.matrix *
        singleLift w OneGate.s.matrix = singleLift w OneGate.sdg.matrix
      rw [← map_mul, ← map_mul, bohr_oneGate_sdg_eq]
    | z =>
      simp only [bohrPlacedToNative, nativeListMatrix, List.map_cons, List.map_nil,
        placedWordMatrix, Matrix.one_mul, NativeLetter.toPlaced, NativeSingle.toOne,
        PlacedGate.matrix]
      change singleLift w OneGate.s.matrix * singleLift w OneGate.s.matrix =
        singleLift w OneGate.z.matrix
      rw [← map_mul, bohr_oneGate_z_eq]
    | x =>
      simp only [bohrPlacedToNative, nativeListMatrix, List.map_cons, List.map_nil,
        placedWordMatrix, Matrix.one_mul, NativeLetter.toPlaced, NativeSingle.toOne,
        PlacedGate.matrix]
      change singleLift w OneGate.h.matrix * singleLift w OneGate.s.matrix *
        singleLift w OneGate.s.matrix * singleLift w OneGate.h.matrix =
        singleLift w OneGate.x.matrix
      rw [← map_mul, ← map_mul, ← map_mul, bohr_oneGate_x_eq]
    | tdg =>
      simp only [bohrPlacedToNative, nativeListMatrix, List.map_cons, List.map_nil,
        placedWordMatrix, Matrix.one_mul, NativeLetter.toPlaced, NativeSingle.toOne,
        PlacedGate.matrix]
      change singleLift w OneGate.t.matrix * singleLift w OneGate.s.matrix *
        singleLift w OneGate.s.matrix * singleLift w OneGate.s.matrix =
        singleLift w OneGate.tdg.matrix
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, ← map_mul, ← map_mul,
        bohr_oneGate_tdg_eq]

private theorem bohr_expandToNative_matrix (w : List (PlacedGate W)) :
    nativeListMatrix (bohrExpandToNative w) = placedWordMatrix w := by
  induction w with
  | nil => simp [bohrExpandToNative, nativeListMatrix, placedWordMatrix]
  | cons g gs ih =>
    simp only [bohrExpandToNative, List.flatMap_cons, native_list_append, placedWordMatrix]
    change nativeListMatrix (bohrExpandToNative gs) * nativeListMatrix (bohrPlacedToNative g) =
      placedWordMatrix gs * g.matrix
    rw [ih, bohr_placedToNative_matrix]

omit [Fintype W] [DecidableEq W] in
private theorem bohr_expandToNative_length (w : List (PlacedGate W)) :
    (bohrExpandToNative w).length ≤ 4 * w.length := by
  induction w with
  | nil => simp [bohrExpandToNative]
  | cons g gs ih =>
    simp only [bohrExpandToNative, List.flatMap_cons, List.length_append, List.length_cons]
    change (bohrPlacedToNative g).length + (bohrExpandToNative gs).length ≤ 4 * (gs.length + 1)
    have hg : (bohrPlacedToNative g).length ≤ 4 := by
      cases g with
      | cx _ => simp [bohrPlacedToNative]
      | single og _ => cases og <;> simp [bohrPlacedToNative]
    omega

omit [Fintype W] [DecidableEq W] in
private theorem bohr_expandToNative_tcount (w : List (PlacedGate W)) :
    bohrNativeTCount (bohrExpandToNative w) = bohrPlacedTCount w := by
  induction w with
  | nil => simp [bohrExpandToNative, bohrNativeTCount, bohrPlacedTCount]
  | cons g gs ih =>
    simp only [bohrExpandToNative, List.flatMap_cons, bohrNativeTCount, List.countP_append,
      bohrPlacedTCount, List.countP_cons]
    change bohrNativeTCount (bohrPlacedToNative g) + bohrNativeTCount (bohrExpandToNative gs) =
      bohrPlacedTCount gs + _
    rw [ih]
    cases g with
    | cx _ => simp [bohrNativeTCount, bohrPlacedToNative]
    | single og _ => cases og <;> simp [bohrNativeTCount, bohrPlacedToNative, add_comm]

/-- Approximate compilation with exact alphabet expansion of any `q`-qubit unitary (`q ≥ 1`) into
the strict `{H, S, T, CX}` alphabet (`List (NativeLetter (BohrWorkSpace q))`) on `q` data wires +
`q - 2` clean work wires, with ONE universal `q`-independent constant `C > 0`, exact expanded
gate/T bills, and arbitrary-reference trace-norm error `≤ (ε / 16) * traceNorm X` before and after
discarding the `q - 2` work wires. -/
theorem bohr_streaming_workspace_hstcx_compile :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ}, 0 < q →
      ∀ (A : Matrix (BohrBitWord q) (BohrBitWord q) ℂ), Aᴴ * A = 1 →
      ∀ (ε : ℝ), 0 < ε → ε ≤ 1 →
        let B : ℕ := 92 * q ^ 2 * 4 ^ q
        let Aslots : ℕ := 8 * q * 4 ^ q
        let Tfixed : ℕ := 28 * q ^ 2 * 4 ^ q
        let ζ : ℝ := ε / (32 * max (Aslots : ℝ) 1)
        let Lcost : ℝ := C * (1 + Real.log (1 / ζ)) ^ bohrNativeExponent
        ∃ out : List (NativeLetter (BohrWorkSpace q)),
          (out.length : ℝ) ≤ 4 * ((B : ℝ) + (Aslots : ℝ) * Lcost) ∧
          (bohrNativeTCount out : ℝ) ≤ (Tfixed : ℝ) + (Aslots : ℝ) * Lcost ∧
          ∀ {R : Type} [Fintype R] [DecidableEq R]
            (X : Matrix (R × Basis (Fin q)) (R × Basis (Fin q)) ℂ),
            let P := (1 : Matrix R R ℂ) ⊗ₖ bohrCleanPrepMatrix q
            let MA := (1 : Matrix R R ℂ) ⊗ₖ (A.submatrix bohrBitEquiv bohrBitEquiv)
            let N := (1 : Matrix R R ℂ) ⊗ₖ nativeListMatrix out
            traceNorm (N * (P * X * Pᴴ) * Nᴴ - P * (MA * X * MAᴴ) * Pᴴ) ≤
              (ε / 16) * traceNorm X ∧
            traceNorm (krausMap ((bohrWorkDiscardKraus q).withReference R).op
                (N * (P * X * Pᴴ) * Nᴴ) - MA * X * MAᴴ) ≤
              (ε / 16) * traceNorm X := by
  obtain ⟨C, hC, hcomp⟩ := bohr_streaming_workspace_native_compile
  refine ⟨C, hC, ?_⟩
  intro q hq A hA ε hε hε1 B Aslots Tfixed ζ Lcost
  obtain ⟨pout, hlen, hT, herr⟩ := hcomp hq A hA ε hε hε1
  refine ⟨bohrExpandToNative pout, ?_, ?_, ?_⟩
  · have h4 : ((bohrExpandToNative pout).length : ℝ) ≤ 4 * (pout.length : ℝ) := by
      exact_mod_cast bohr_expandToNative_length pout
    change (pout.length : ℝ) ≤ (B : ℝ) + (Aslots : ℝ) * Lcost at hlen
    linarith
  · rw [bohr_expandToNative_tcount]
    exact hT
  · intro R _ _ X
    simpa only [bohr_expandToNative_matrix] using herr X

end StrictHSTCX

#print axioms bohr_toffoli_word_bills
#print axioms bohr_toffoli_word_matrix
#print axioms bohr_controlled_one_word
#print axioms bohr_cleanPrep_isometry
#print axioms bohr_workDiscard_cleanPrep
#print axioms bohr_controlled_block_workspace
#print axioms bohr_streaming_workspace_mixed_word
#print axioms bohr_streaming_workspace_native_compile
#print axioms bohr_streaming_workspace_hstcx_compile

end SixBirdsBH.Replica.Gravitational
