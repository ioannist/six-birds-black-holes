import SixBirdsBH.Replica.Gravitational.WallHaarTrace
import SixBirdsBH.Replica.Gravitational.RowLawCooling
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# M4B.1 Coarse Reference: Zero-Conjugation Complex Laboratory, Reciprocal Normalization, and Block Calibration

Constructs one deterministic supported complex-word laboratory projecting literally onto
`Quenched.Laboratory` (preserving dimensions `2^(N i)`, grades, and Gaussian support),
carries complex normalized word traces through clipping and diagonal deletion, forms the
reciprocal-kernel normalized reference `Q̃ = K(0,0)^{-1/2} bohrMehlerBaseMatrix(λ, 0, r, C_off)`,
proves fixed-word complex convergence via one-factor-at-a-time separated polynomial approximations
in normalized Hilbert–Schmidt norm, and establishes fixed-stage exact coarse-block calibration
(`CoarseBlockCalibrated`, `refAdmitted`, `‖Q₀ - Q̃‖ ≤ Q_* / J₀`, `‖Q₀‖ ≤ 2 Q_*`) with
calibrated complex coarse moments through all degrees.
-/

noncomputable section

open Matrix Filter MeasureTheory Set Real
open scoped ENNReal NNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsQGGR
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open SixBirdsBH.Evaporation
open SixBirdsBH.Replica
open SixBirdsBH.Replica.Gravitational
open SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Replica.Gravitational.Quenched
open SixBirdsBH.Replica.Gravitational.Pinch
open SixBirdsBH.Replica.Gravitational.SourceLimit
open SixBirdsBH.Replica.Gravitational.SoftClock
open SixBirdsBH.Replica.Gravitational.TwinRecord
open SixBirdsBH.Replica.Gravitational.HardRecord
open SixBirdsBH.Replica.Gravitational.MarkedLimit
open SixBirdsBH.Replica.Gravitational.WallFactory
open BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn

namespace SixBirdsBH.Replica.Gravitational.WallCoarse

set_option maxHeartbeats 650000

/-! ### Section 1: Zero-conjugation complex realization and supported complex laboratory -/

section ComplexRealization

/-- Every synchronized spin sign takes values in `{1, -1} ⊂ ℝ`, hence has zero imaginary part. -/
theorem synchronizedSpinSign_im_zero {n : ℕ} (s : Fin n → Fin n → Bool) (a b : Fin n) :
    (synchronizedSpinSign s a b).im = 0 := by
  unfold synchronizedSpinSign
  split_ifs <;> simp

theorem synchronizedSpinSign_conj {n : ℕ} (s : Fin n → Fin n → Bool) (a b : Fin n) :
    star (synchronizedSpinSign s a b) = synchronizedSpinSign s a b := by
  rw [Complex.star_def, Complex.conj_eq_iff_im]
  exact synchronizedSpinSign_im_zero s a b

private theorem list_prod_im_zero {l : List ℂ} (hl : ∀ z ∈ l, z.im = 0) : l.prod.im = 0 := by
  induction l with
  | nil => simp
  | cons z zs ih =>
    rw [List.prod_cons, Complex.mul_im]
    have hz : z.im = 0 := hl z List.mem_cons_self
    have hzs : zs.prod.im = 0 := ih fun w hw => hl w (List.mem_cons_of_mem z hw)
    rw [hz, hzs]; ring

/-- Every synchronized spin word has purely real normalized complex trace. -/
theorem synchronizedSpinWord_tr_im_zero {n : ℕ} (s : Fin n → Fin n → Bool) (w : List (Fin n)) :
    (Fermion.tr (synchronizedSpinWord s w)).im = 0 := by
  induction w using (measure (fun w : List (Fin n) => w.length)).wf.induction with
  | h w ih =>
    cases w with
    | nil =>
      simp only [synchronizedSpinWord, List.map_nil, List.prod_nil, Fermion.tr, Matrix.trace_one]
      rw [div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
      simp
    | cons a w =>
      by_cases ha : a ∈ w
      · obtain ⟨l, r, rfl⟩ := List.append_of_mem ha
        have hrec := ih (l ++ r) (by change (l ++ r).length < (a :: (l ++ a :: r)).length; simp)
        rw [synchronized_spin_remove_pair]
        have hsmul : Fermion.tr ((l.map (synchronizedSpinSign s a)).prod • synchronizedSpinWord s (l ++ r)) =
            (l.map (synchronizedSpinSign s a)).prod * Fermion.tr (synchronizedSpinWord s (l ++ r)) := by
          rw [Fermion.tr, Fermion.tr, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
        rw [hsmul, Complex.mul_im]
        have hprod : (l.map (synchronizedSpinSign s a)).prod.im = 0 := by
          apply list_prod_im_zero
          intro z hz
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hz
          exact synchronizedSpinSign_im_zero s a b
        rw [hprod, hrec]; ring
      · have hcnt : Odd ((a :: w).count a) := by
          rw [List.count_cons_self, List.count_eq_zero_of_not_mem ha]; decide
        simp [Fermion.tr, synchronized_spin_odd_trace_zero s _ a hcnt]

theorem synchronizedSpinWord_tr_eq_ofReal {n : ℕ} (s : Fin n → Fin n → Bool) (w : List (Fin n)) :
    Fermion.tr (synchronizedSpinWord s w) = ((τ (synchronizedSpinWord s w) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [real_trace, Complex.ofReal_re]
  · rw [Complex.ofReal_im]
    exact synchronizedSpinWord_tr_im_zero s w

/-- Real linear combinations of synchronized spin matrices have purely real complex word traces. -/
theorem applyField_synchronizedSpin_tr_eq_ofReal {m : ℕ} {α : Type*}
    (s : Fin m → Fin m → Bool) (c : α → Fin m → ℝ) (w : List α) :
    Fermion.tr (word (applyField (synchronizedSpinMatrix s) c) w) =
      ((Fermion.law (applyField (synchronizedSpinMatrix s) c) w : ℝ) : ℂ) := by
  have him : (Fermion.tr (word (applyField (synchronizedSpinMatrix s) c) w)).im = 0 := by
    rw [Fermion.distribute, Complex.im_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Complex.mul_im, Complex.ofReal_im, mul_zero, zero_add]
    have h0 : (Fermion.tr (word (synchronizedSpinMatrix s) (List.ofFn y))).im = 0 :=
      synchronizedSpinWord_tr_im_zero s (List.ofFn y)
    rw [h0, zero_mul]
  apply Complex.ext
  · rw [Fermion.law, real_trace, Complex.ofReal_re]
  · rw [Complex.ofReal_im]; exact him

/-- Odd-length words vanish in full complex trace `tr`. -/
def cParity {n : ℕ} {α : Type*} (L : α → Mat n) : Prop :=
  ∀ w : List α, ¬ Even w.length → Fermion.tr (word L w) = 0

/-- Strengthened realization predicate requiring exact complex normalized word traces `tr (word L w) = (u w : ℂ)`. -/
def cRealizes {n : ℕ} (D : Fin 2 → ℕ) (S : Finset (MajoranaLabel n)) (u : Fermion.Tests) : Prop :=
  ∃ L : Fin 2 → Mat n, (∀ i, L i ∈ grade S (D i)) ∧ cParity L ∧
    ∀ w, Fermion.tr (word L w) = (u w : ℂ)

/-- Eventual complex-trace realization for all sufficiently large even grades and label supply. -/
def cBank : Set Fermion.Tests :=
  {u | ∃ m : ℕ, ∀ {n : ℕ} (D : Fin 2 → ℕ) (S : Finset (MajoranaLabel n)),
    Room m D S → cRealizes D S u}

theorem cParity_to_parity {n : ℕ} {α : Type*} {L : α → Mat n} (h : cParity L) :
    Fermion.parity L := by
  intro w hw
  rw [Fermion.law, real_trace, h w hw, Complex.zero_re]

theorem cRealizes_to_realizes {n : ℕ} {D : Fin 2 → ℕ} {S : Finset (MajoranaLabel n)} {u : Fermion.Tests}
    (h : cRealizes D S u) : Realizes D S u := by
  obtain ⟨L, hg, hp, hl⟩ := h
  refine ⟨L, hg, cParity_to_parity hp, funext fun w => ?_⟩
  rw [Fermion.law, real_trace, hl w, Complex.ofReal_re]

/-- Exact complex linear-site realization preserving `tr` and `cParity` with zero conjugation. -/
theorem site_linear_complex {n m d : ℕ} {α : Type*}
    (e : Fin m × Fin d ↪ MajoranaLabel n) (s : Fin m → Fin m → Bool)
    (h : m ≤ d) {f : Fin m → ℕ} (hf : Fits m d f) (c : α → Fin m → ℝ) :
    cParity (applyField (site e s h f) c) ∧
    ∀ w, Fermion.tr (word (applyField (site e s h f) c) w) =
      ((Fermion.law (applyField (synchronizedSpinMatrix s) c) w : ℝ) : ℂ) := by
  constructor
  · intro w hw
    rw [Fermion.distribute]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [(exact_spin e s h hf (List.ofFn y)).2 (by simpa using hw), zero_mul]
  · intro w
    rw [← applyField_synchronizedSpin_tr_eq_ofReal s c w, Fermion.distribute, Fermion.distribute]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact congrArg (· * _) (exact_spin e s h hf (List.ofFn y)).1

/-- Complex half-sector trace formula (exact complex analogue of `Fermion.half`). -/
theorem cHalf {n : ℕ} {α : Type*} {P Q : Mat n} {L R : α → Mat n}
    (hp : P * P = 1) (hq : Q * Q = 1) (hc : Commute P Q)
    (hL : ∀ i, Commute (blade P Q) (L i)) (ht : clean P Q L) (ho : cParity L)
    (w : List α) :
    Fermion.tr (blade P Q * blade P Q * word (Fermion.join (blade P Q) (blade P (-Q)) L R) w) =
      Fermion.tr (word L w) / 2 := by
  obtain ⟨hl, hr, hz⟩ := ht w
  rw [compressed (apart hp hq hc) (cover hp hq hc) hL]
  split
  · rw [expand P Q hp hq hc, smul_mul_assoc, add_mul, one_mul, Fermion.tr, Matrix.trace_smul,
      Matrix.trace_add, hz, add_zero, Fermion.tr]
    simp only [Complex.real_smul]
    push_cast
    ring
  · rename_i hodd
    rw [ho w hodd, blade, smul_mul_assoc, add_mul, Fermion.tr, Matrix.trace_smul,
      Matrix.trace_add, hl, hr]
    simp

/-- Complex marker averaging (exact complex analogue of `Fermion.average`, zero extra markers). -/
theorem cAverage {n : ℕ} {α : Type*} {P Q : Mat n} {L R : α → Mat n}
    (hp : P * P = 1) (hq : Q * Q = 1) (hc : Commute P Q)
    (hL : ∀ i, Commute (blade P Q) (L i)) (ht : clean P Q L) (ho : cParity L)
    (hR : ∀ i, Commute (blade P (-Q)) (R i)) (hu : clean P Q R) (hv : cParity R)
    (w : List α) :
    Fermion.tr (word (Fermion.join (blade P Q) (blade P (-Q)) L R) w) =
      (Fermion.tr (word L w) + Fermion.tr (word R w)) / 2 := by
  let Z := Fermion.join (blade P Q) (blade P (-Q)) L R
  have he : Fermion.join (blade P (-Q)) (blade P (-(-Q))) R L = Z := by
    funext x; simp [Z, Fermion.join, add_comm]
  have hn : clean P (-Q) R := by
    intro w'
    obtain ⟨hl, hr, hz⟩ := hu w'
    simp [hl, hr, hz]
  have h1 := cHalf (R := R) hp hq hc hL ht ho w
  have h2 := cHalf (R := L) hp (Q := -Q) (by simpa using hq) hc.neg_right hR hn hv w
  rw [he] at h2
  have ha (X Y : Mat n) : Fermion.tr (X + Y) = Fermion.tr X + Fermion.tr Y := by
    simp [Fermion.tr, Matrix.trace_add, add_div]
  change Fermion.tr (word Z w) = _
  rw [add_div, ← h1, ← h2, ← ha, ← add_mul, cover hp hq hc, one_mul]

/-- Midpoint closure of `cBank` with the exact same `max i j + 4` marker budget. -/
theorem cBalance {u v : Fermion.Tests} (hu : u ∈ cBank) (hv : v ∈ cBank) :
    (fun w => (u w + v w) / 2) ∈ cBank := by
  obtain ⟨i, hi⟩ := hu
  obtain ⟨j, hj⟩ := hv
  refine ⟨max i j + 4, ?_⟩
  intro n D S h
  obtain ⟨U, V, W, hU, hV, hW, hp, hq, hd, hs, ht, hr⟩ := strips h
  obtain ⟨L, hl, hlo, hlu⟩ := hi _ W (smaller hr (le_max_left _ _))
  obtain ⟨R, hr', hro, hrv⟩ := hj _ W (smaller hr (le_max_right _ _))
  have he (c) := (hr.1 c).1
  have hpu : Even U.card := by rw [hp]; decide
  have hqv : Even V.card := by rw [hq]; decide
  have heq (w) : Fermion.tr (word (blend (atom U) (atom V) L R) w) =
      (((u w + v w) / 2 : ℝ) : ℂ) := by
    have havg := cAverage (square hpu) (square hqv) (separate hqv hd)
      (fun c => compatible (untouched (he c) hs (hl c)) (untouched (he c) ht (hl c)))
      (marker hp hq hd hs ht he hl) hlo
      (fun c => compatible (untouched (he c) hs (hr' c)) (untouched (he c) ht (hr' c)).neg_left)
      (marker hp hq hd hs ht he hr') hro w
    rw [blend, havg, hlu w, hrv w]
    push_cast; rfl
  refine ⟨blend (atom U) (atom V) L R, fun c => ?_, ?_, heq⟩
  · have hb := blend_grade hp hq hU hV hW hs ht (he c) (hl c) (hr' c)
    have hlen : 2 + (D c - 2) = D c := by have := (h.1 c).2; omega
    rwa [hlen] at hb
  · intro w hw
    have hu0 : (u w : ℂ) = 0 := (hlu w).symm.trans (hlo w hw)
    have hv0 : (v w : ℂ) = 0 := (hrv w).symm.trans (hro w hw)
    rw [heq w]
    push_cast
    rw [hu0, hv0]; simp

theorem cFinite_spin {m : ℕ} (b : Fin m → Fin 2) (s : Fin m → Fin m → Bool) (g : Fin m → ℝ) :
    Fermion.law (applyField (synchronizedSpinMatrix s) (Fermion.choose b g)) ∈ cBank := by
  refine ⟨m, ?_⟩
  intro n D S hr
  let d := D 0 + D 1 + 1
  let f (i) := D (b i)
  have he (x : Fin 2) : D x ≤ d := by
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> unfold d <;> omega
  have hh : m ≤ d := (hr.1 0).2.trans (he 0)
  have hf : Fits m d f := fun i => ⟨(hr.1 _).2, he _, (hr.1 _).1⟩
  obtain ⟨E⟩ : Nonempty (Fin m × Fin d ↪ ↥S) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hr.2)
  let e := E.trans (Function.Embedding.subtype (· ∈ S))
  obtain ⟨ho, hl⟩ := site_linear_complex e s hh hf (Fermion.choose b g)
  refine ⟨_, fun i => ?_, ho, hl⟩
  apply Submodule.sum_mem
  intro j _
  unfold Fermion.choose
  split
  · rename_i hbj
    apply Submodule.smul_mem
    refine generator ?_ ((row_size (hf j).2.1).trans (congrArg D hbj))
    intro a ha
    obtain ⟨u, _, rfl⟩ := in_row.mp ha
    exact (E _).property
  · simp

theorem cSample {m : ℕ} (s : Fin (2 * m) × Fin (2 * m) → Bool) (g : Fin (2 * m) → ℝ) :
    Fermion.law (synchronizedSpinField (c := 2) (n := m) s g) ∈ cBank := by
  let b := fun i : Fin (2 * m) => (finProdFinEquiv.symm i : Fin 2 × Fin m).1
  have he : synchronizedSpinField (c := 2) (n := m) s g =
      applyField (synchronizedSpinMatrix (fun i j => s (i, j))) (Fermion.choose b g) := by
    funext a
    refine Finset.sum_congr rfl fun i _ => ?_
    change g i • (if b i = a then synchronizedSpinMatrix _ i else 0) = _
    rw [Fermion.choose]
    split <;> simp
  rw [he]
  exact cFinite_spin _ _ _

def cValues {ι : Type} (W : ι → List (Fin 2)) : Set (ι → ℝ) :=
  (fun z : Fermion.Tests => z ∘ W) '' cBank

theorem cHalf_closed {ι : Type} [Fintype ι] (W : ι → List (Fin 2)) {x y : ι → ℝ}
    (hx : x ∈ closure (cValues W)) (hy : y ∈ closure (cValues W)) :
    (fun j => (x j + y j) / 2) ∈ closure (cValues W) := by
  obtain ⟨u, hu, hu'⟩ := mem_closure_iff_seq_limit.mp hx
  obtain ⟨v, hv, hv'⟩ := mem_closure_iff_seq_limit.mp hy
  have hh : Tendsto (fun n j => (u n j + v n j) / 2) atTop (𝓝 (fun j => (x j + y j) / 2)) :=
    tendsto_pi_nhds.mpr fun j =>
      ((tendsto_pi_nhds.mp hu' j).add (tendsto_pi_nhds.mp hv' j)).div_const _
  refine isClosed_closure.mem_of_tendsto hh (.of_forall fun n => ?_)
  obtain ⟨a, ha, ha'⟩ := hu n
  obtain ⟨b, hb, hb'⟩ := hv n
  rw [← ha', ← hb']
  exact subset_closure ⟨_, cBalance ha hb, rfl⟩

theorem cConvex {ι : Type} [Fintype ι] (W : ι → List (Fin 2)) :
    Convex ℝ (closure (cValues W)) := by
  intro x hx y hy a b ha hb he
  let z (t : ℝ) := t • x + (1 - t) • y
  let U := z ⁻¹' closure (cValues W)
  have hc : IsClosed U := isClosed_closure.preimage (show Continuous z by unfold z; fun_prop)
  have h0 : (0 : ℝ) ∈ U := by simpa [U, z] using hy
  have h1 : (1 : ℝ) ∈ U := by simpa [U, z] using hx
  have hle : a ≤ 1 := by linarith
  obtain ⟨l, hl⟩ := (isCompact_Icc.inter_right hc).exists_isGreatest
    (show (Icc 0 a ∩ U).Nonempty from ⟨0, ⟨le_rfl, ha⟩, h0⟩)
  obtain ⟨r, hr⟩ := (isCompact_Icc.inter_right hc).exists_isLeast
    (show (Icc a 1 ∩ U).Nonempty from ⟨1, ⟨hle, le_rfl⟩, h1⟩)
  obtain ⟨⟨hl0, hla⟩, hu⟩ := hl.1
  obtain ⟨⟨har, hr1⟩, hv⟩ := hr.1
  have hm : (l + r) / 2 ∈ U := by
    have hm : z ((l + r) / 2) = fun j => (z l j + z r j) / 2 := by
      ext j; simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    exact show z _ ∈ _ from hm.symm ▸ cHalf_closed W hu hv
  have heq : a = l := by
    rcases le_total ((l + r) / 2) a with h | h
    · linarith [hl.2 (show (l + r) / 2 ∈ Icc 0 a ∩ U from ⟨⟨by linarith, h⟩, hm⟩)]
    · linarith [hr.2 (show (l + r) / 2 ∈ Icc a 1 ∩ U from ⟨⟨h, by linarith⟩, hm⟩)]
  rw [show b = 1 - a by linarith, heq]
  exact hu

theorem cConditional_mem {ι : Type} [Fintype ι] (W : ι → List (Fin 2)) {m : ℕ}
    (s : Signs m) : (Fermion.conditional s ∘ W) ∈ closure (cValues W) := by
  haveI : IsProbabilityMeasure (Fermion.μ m) := by unfold Fermion.μ synchronizedSpinGaussian; infer_instance
  let z := fun g j => Fermion.law (Fermion.batch s g) (W j)
  have he (j) : Integrable (fun g => z g j) (Fermion.μ m) :=
    ((word_integrable s (W j)).re).div_const _
  have hv : (∫ g, z g ∂Fermion.μ m) = Fermion.conditional s ∘ W := by
    funext j
    rw [eval_integral (f := z) he]
    dsimp only [z, Fermion.law, τ, Fermion.conditional, Function.comp_apply]
    rw [integral_div]
    exact congrArg (· / _) (integral_re (𝕜 := ℂ) (word_integrable s (W j)))
  rw [← hv]
  exact (cConvex W).integral_mem isClosed_closure
    (.of_forall fun g => subset_closure ⟨_, cSample s g, rfl⟩) (Integrable.of_eval he)

theorem cFinite_mem {ι : Type} [Fintype ι] (W : ι → List (Fin 2))
    (Q : Fin 2 → Fin 2 → ℝ) (hQ : ∀ i j, Q i j ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    (fun j => synchronizedSpinGaussianMoment (n := m) Q (W j).get) ∈ closure (cValues W) := by
  let weight (s : Signs m) := synchronizedSpinWeights (c := 2) (n := m) Q s
  have hw (s) : 0 ≤ weight s := by
    refine Finset.prod_nonneg fun p _ => synchronized_sign_weight_nonneg _ ?_ _
    exact ⟨le_trans (by norm_num : (-1 : ℝ) ≤ 0) (hQ _ _).1, (hQ _ _).2⟩
  have h := (cConvex W).sum_mem (w := weight) (fun s _ => hw s)
    (synchronized_spin_weights_sum Q) (fun s _ => cConditional_mem W s)
  have he : (∑ s : Signs m, weight s • (Fermion.conditional s ∘ W)) =
      (fun j => synchronizedSpinGaussianMoment (n := m) Q (W j).get) := by
    funext j
    rw [Finset.sum_apply, synchronizedSpinGaussianMoment]
    refine Finset.sum_congr rfl fun s _ => ?_
    have ht (g) : word (Fermion.batch s g) (W j) =
        orderedFactors (fun i => Fermion.batch s g ((W j).get i)) := by
      simp [orderedFactors, word]
    simp only [Pi.smul_apply, Function.comp_apply, Fermion.conditional, smul_eq_mul, ht,
      ← mul_div_assoc]
    rfl
  rw [← he]
  exact h

theorem cTarget_mem {ι : Type} [Fintype ι] (W : ι → List (Fin 2))
    (Q : Fin 2 → Fin 2 → ℝ) (hQ : ∀ i j, Q i j ∈ Icc (0 : ℝ) 1) (hs : ∀ i j, Q i j = Q j i) :
    (Fermion.target Q ∘ W) ∈ closure (cValues W) :=
  isClosed_closure.mem_of_tendsto
    (tendsto_pi_nhds.mpr fun j => synchronized_spin_word_tendsto Q hQ hs (W j).get)
    (.of_forall fun m => cFinite_mem W Q hQ m)

theorem cDense (Q : Fin 2 → Fin 2 → ℝ) (hQ : ∀ i j, Q i j ∈ Icc (0 : ℝ) 1)
    (hs : ∀ i j, Q i j = Q j i) :
    ∃ H : ℕ → Fermion.Tests, (∀ j, H j ∈ cBank) ∧ Tendsto H atTop (𝓝 (Fermion.target Q)) := by
  obtain ⟨w, hw⟩ := exists_surjective_nat (List (Fin 2))
  have ha (j : ℕ) : ∃ u ∈ cBank, ∀ i ≤ j, dist (Fermion.target Q (w i)) (u (w i)) < 1 / (j + 1 : ℝ) := by
    let W (i : Fin (j + 1)) := w i.val
    obtain ⟨v, ⟨u, hu, rfl⟩, he⟩ := Metric.mem_closure_iff.mp
      (cTarget_mem W Q hQ hs) (1 / (j + 1 : ℝ)) (by positivity)
    exact ⟨u, hu, fun i hi =>
      (dist_le_pi_dist _ _ (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (j + 1))).trans_lt he⟩
  choose H hH h using ha
  refine ⟨H, hH, tendsto_pi_nhds.mpr fun x => ?_⟩
  obtain ⟨i, rfl⟩ := hw x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop i,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with j hj hε'
  rw [dist_comm]
  exact (h j i hj).trans hε'

/-- Strengthened deterministic Majorana quench carrying full complex normalized word traces. -/
structure ComplexFrozen (N p : ℕ → ℕ) (Q : Fin 2 → Fin 2 → ℝ) (X : ∀ i, Fin 2 → Mat (N i)) : Prop where
  legal : Available N p X
  adj : ∀ i c, (X i c)ᴴ = X i c
  cMoments : ∀ w, Tendsto (fun i => Fermion.tr (word (X i) w)) atTop (𝓝 ((Fermion.target Q w : ℝ) : ℂ))

/-- Projection from `ComplexFrozen` onto the existing real `Frozen` interface. -/
theorem ComplexFrozen.toFrozen {N p : ℕ → ℕ} {Q : Fin 2 → Fin 2 → ℝ} {X : ∀ i, Fin 2 → Mat (N i)}
    (h : ComplexFrozen N p Q X) : Frozen N p Q X where
  legal := h.legal
  adj := h.adj
  moments w := by
    have ht := (Complex.reCLM.continuous.tendsto ((Fermion.target Q w : ℝ) : ℂ)).comp (h.cMoments w)
    refine ht.congr fun i => ?_
    simp only [Function.comp_apply, Complex.reCLM_apply, Fermion.law, real_trace]

theorem cFreeze {N p : ℕ → ℕ} {l : ℝ} (Q : Fin 2 → Fin 2 → ℝ)
    (hQ : ∀ i j, Q i j ∈ Icc (0 : ℝ) 1) (hs : ∀ i j, Q i j = Q j i) (s : Sizes N p l) :
    ∃ X, ComplexFrozen N p Q X := by
  classical
  obtain ⟨H, hH, ht⟩ := cDense Q hQ hs
  have hd (j) : ∀ᶠ i in atTop,
      cRealizes (degree (p i)) (Finset.univ : Finset (MajoranaLabel (N i))) (H j) := by
    obtain ⟨m, hm⟩ := hH j
    filter_upwards [enough s m] with i hi
    exact hm _ _ hi
  obtain ⟨r, hr, hg⟩ := slow _ hd
  have hx (i) : ∃ L : Fin 2 → Mat (N i),
      (∀ c, L c ∈ grade Finset.univ (degree (p i) c)) ∧
      (cRealizes (degree (p i)) (Finset.univ : Finset (MajoranaLabel (N i))) (H (r i)) →
        ∀ w, Fermion.tr (word L w) = ((H (r i) w : ℝ) : ℂ)) := by
    by_cases h : cRealizes (degree (p i)) (Finset.univ : Finset (MajoranaLabel (N i))) (H (r i))
    · obtain ⟨L, hl, _, he⟩ := h
      exact ⟨L, hl, fun _ => he⟩
    · exact ⟨fun _ => 0, fun c => (grade _ _).zero_mem, fun hh => (h hh).elim⟩
  choose X hx he using hx
  refine ⟨X, ?_, ?_, ?_⟩
  · have hh (i c) : ∃ g, Fermion.raw (N i) (degree (p i) c) g = X i c :=
      normalized (by have := s.space i; unfold degree; split <;> omega) (hx i c)
    choose g h using hh
    exact ⟨g, fun i c => (h i c).symm⟩
  · intro i c
    refine selfAdjoint ?_ (hx i c)
    unfold degree; split
    · exact s.even _
    · exact even_two_mul _
  · intro w
    have htw : Tendsto (fun i => H (r i) w) atTop (𝓝 (Fermion.target Q w)) :=
      (tendsto_pi_nhds.mp (ht.comp hr)) w
    have htc : Tendsto (fun i => ((H (r i) w : ℝ) : ℂ)) atTop (𝓝 ((Fermion.target Q w : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp htw
    exact htc.congr' (hg.mono fun i hi => (he i hi w).symm)

theorem cFixed_raw {N p : ℕ → ℕ} {l : ℝ} (hl : 0 < l) (s : Sizes N p l) :
    ∃ G : ∀ i, Amplitudes (N i) (p i),
      (∀ i U, IsOpen U → G i ∈ U → 0 < gaussian (N i) (p i) U) ∧
      ComplexFrozen N p (mixed l) (fun i c => Fermion.raw (N i) (degree (p i) c) (G i c)) := by
  obtain ⟨X, hX⟩ := cFreeze (mixed l) (mixed_ok hl) (mixed_symm l) s
  obtain ⟨G, hG⟩ := hX.legal
  refine ⟨G, fun i => supported (p i) (G i), ?_⟩
  have hh : X = fun i c => Fermion.raw (N i) (degree (p i) c) (G i c) :=
    funext fun i => funext (hG i)
  rwa [← hh]

/-- One strengthened deterministic laboratory carrying the original `Quenched.Laboratory` data
together with full complex word-moment convergence for the very same amplitudes `G`. -/
structure ComplexLaboratory (l : ℝ) where
  N : ℕ → ℕ
  p : ℕ → ℕ
  size : Sizes N p l
  G : ∀ i, Amplitudes (N i) (p i)
  support : ∀ i U, IsOpen U → G i ∈ U → 0 < gaussian (N i) (p i) U
  cfrozen : ComplexFrozen N p (mixed l) (fun i c => Fermion.raw (N i) (degree (p i) c) (G i c))

/-- Projection onto the existing `Quenched.Laboratory` interface, reusing `assign`, `actual`,
`grid`, `ordered_law`, and `RowLawCooling.actual_rows`. -/
def ComplexLaboratory.toLaboratory {l : ℝ} (L : ComplexLaboratory l) : Quenched.Laboratory l where
  N := L.N
  p := L.p
  size := L.size
  G := L.G
  support := L.support
  frozen := L.cfrozen.toFrozen

/-- Deterministic complex laboratory on the prescribed `Quenched.sizes hl`, preserving
dimensions `2^(N i)`, grades, and Gaussian open-set support. -/
def cSelect {l : ℝ} (hl : 0 < l) {N p : ℕ → ℕ} (s : Sizes N p l) : ComplexLaboratory l :=
  ⟨N, p, s, (cFixed_raw hl s).choose, (cFixed_raw hl s).choose_spec.1,
    (cFixed_raw hl s).choose_spec.2⟩

def cOriginal {l : ℝ} (hl : 0 < l) : ComplexLaboratory l :=
  cSelect hl (Fermion.sizes hl)

theorem cOriginal_dimensions {l : ℝ} (hl : 0 < l) (s : Setup) (hs : s.l = l) (i : ℕ) :
    (Quenched.assign s (hs ▸ (cOriginal hl).toLaboratory)).n i = 2 ^ ((cOriginal hl).N i) := by
  subst hs
  exact Quenched.dimensions s (cOriginal hl).toLaboratory i

end ComplexRealization

/-! ### Section 2: Complex normalized trace, clipping telescope, and diagonal deletion -/

section ComplexClipping

/-- Full complex normalized trace `D⁻¹ Tr(X)` on `Coupling D`. -/
def cavg {D : ℕ} (X : Coupling D) : ℂ := X.trace / (D : ℂ)

theorem cavg_re {D : ℕ} (X : Coupling D) : (cavg X).re = Quenched.avg X := by
  rw [cavg, Quenched.avg, ← Complex.ofReal_natCast, Complex.div_ofReal_re]

theorem cavg_add {D : ℕ} (X Y : Coupling D) : cavg (X + Y) = cavg X + cavg Y := by
  simp [cavg, Matrix.trace_add, add_div]

theorem cavg_sub {D : ℕ} (X Y : Coupling D) : cavg (X - Y) = cavg X - cavg Y := by
  simp [cavg, Matrix.trace_sub, sub_div]

theorem cavg_smul {D : ℕ} (c : ℂ) (X : Coupling D) : cavg (c • X) = c * cavg X := by
  simp [cavg, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

theorem cavg_zero {D : ℕ} : cavg (0 : Coupling D) = 0 := by
  simp [cavg]

theorem cavg_mul_comm {D : ℕ} (X Y : Coupling D) : cavg (X * Y) = cavg (Y * X) := by
  rw [cavg, cavg, Matrix.trace_mul_comm]

theorem cavg_shift {n : ℕ} (X : Mat n) : cavg (Quenched.shift X) = Fermion.tr X := by
  have he : (Quenched.shift X).trace = X.trace := (Quenched.index n).sum_comp (fun i => X i i)
  rw [cavg, he, Fermion.tr]

theorem cavg_conj_unitary {D : ℕ} (U : Matrix.unitaryGroup (Fin D) ℂ) (X : Coupling D) :
    cavg (U.valᴴ * X * U.val) = cavg X := by
  rw [cavg, cavg, Matrix.trace_mul_cycle, show U.val * U.valᴴ = 1 from U.property.2, Matrix.one_mul]

/-- Complex Cauchy–Schwarz for normalized traces: `‖cavg (X * Y)‖² ≤ squaredHS X * squaredHS Y`. -/
theorem cCauchy {D : ℕ} (X Y : Coupling D) :
    ‖cavg (X * Y)‖ ^ 2 ≤ squaredHS X * squaredHS Y := by
  have hh : ‖(X * Y).trace‖ ≤ ∑ i, ∑ j, ‖X i j‖ * ‖Y j i‖ := by
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun j => X i j * Y j i)
  have ht := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin D × Fin D))
    (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.2 p.1‖)
  simp only [Fintype.sum_prod_type] at ht
  rw [Finset.sum_comm (f := fun i j => ‖Y j i‖ ^ 2)] at ht
  have hz := pow_le_pow_left₀ (norm_nonneg _) (hh.trans ht) 2
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hz
  rw [cavg, norm_div, Complex.norm_natCast, div_eq_inv_mul, mul_pow,
    squaredHS, squaredHS, mul_mul_mul_comm, ← sq]
  exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)

/-- Complex trilinear Cauchy–Schwarz bound for word factor replacement. -/
theorem cDiscrepancy {D : ℕ} (X Y Z : Coupling D) {b : ℝ} (hb : ‖Z‖ ≤ b) :
    ‖cavg (X * (Y * Z))‖ ≤ Real.sqrt (b ^ 2 * squaredHS X * squaredHS Y) := by
  have he : cavg (X * (Y * Z)) = cavg (Z * X * Y) := by
    rw [cavg, cavg, Matrix.trace_mul_cycle', Matrix.mul_assoc]
  rw [he]
  refine Real.le_sqrt_of_sq_le ((cCauchy _ _).trans (mul_le_mul_of_nonneg_right
    ((Quenched.cost_prod Z X).trans ?_) (Quenched.cost_nn _)))
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb _) (Quenched.cost_nn _)

theorem squaredHS_le_opNorm_sq {D : ℕ} (X : Coupling D) : squaredHS X ≤ ‖X‖ ^ 2 := by
  by_cases hD : D = 0
  · subst hD; simp [squaredHS]
  · have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hD)
    have hsum : ∑ i : Fin D, ∑ j : Fin D, ‖X i j‖ ^ 2 ≤ (D : ℝ) * ‖X‖ ^ 2 := by
      calc ∑ i : Fin D, ∑ j : Fin D, ‖X i j‖ ^ 2
          = ∑ j : Fin D, ∑ i : Fin D, ‖X i j‖ ^ 2 := Finset.sum_comm
        _ ≤ ∑ _j : Fin D, ‖X‖ ^ 2 := Finset.sum_le_sum fun j _ => SourceLimit.col_sum X j
        _ = (D : ℝ) * ‖X‖ ^ 2 := by simp
    unfold squaredHS
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hDpos.le)).trans_eq
      (by field_simp [hDpos.ne'])

theorem cDiscrepancy_opNorm {D : ℕ} (L E R : Coupling D) {bL bR : ℝ}
    (hL : ‖L‖ ≤ bL) (hR : ‖R‖ ≤ bR) (hbL : 0 ≤ bL) (hbR : 0 ≤ bR) :
    ‖cavg (L * E * R)‖ ≤ bL * bR * Real.sqrt (squaredHS E) := by
  have he : L * E * R = L * (E * R) := Matrix.mul_assoc L E R
  rw [he]
  have h1 := cDiscrepancy L E R hR
  have hLsq : squaredHS L ≤ bL ^ 2 :=
    (squaredHS_le_opNorm_sq L).trans (pow_le_pow_left₀ (norm_nonneg _) hL 2)
  have h2 : bR ^ 2 * squaredHS L * squaredHS E ≤ (bL * bR) ^ 2 * squaredHS E := by
    have hmul : bR ^ 2 * squaredHS L ≤ (bL * bR) ^ 2 := by
      calc bR ^ 2 * squaredHS L ≤ bR ^ 2 * bL ^ 2 :=
            mul_le_mul_of_nonneg_left hLsq (sq_nonneg bR)
        _ = (bL * bR) ^ 2 := by ring
    exact mul_le_mul_of_nonneg_right hmul (Quenched.cost_nn E)
  calc ‖cavg (L * (E * R))‖
      ≤ Real.sqrt (bR ^ 2 * squaredHS L * squaredHS E) := h1
    _ ≤ Real.sqrt ((bL * bR) ^ 2 * squaredHS E) := Real.sqrt_le_sqrt h2
    _ = bL * bR * Real.sqrt (squaredHS E) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hbL hbR)]

/-- Complex raw-word trace limit for `ComplexFrozen`. -/
theorem cavg_raw_limit {N p : ℕ → ℕ} {l : ℝ} {F : ∀ i, Fin 2 → Mat (N i)}
    (H : ComplexFrozen N p (mixed l) F) (w : List (Fin 2)) :
    Tendsto (fun j => cavg (Quenched.prod (rawPair (slot H.toFrozen j)) w)) atTop
      (𝓝 ((Fermion.target (mixed l) w : ℝ) : ℂ)) := by
  refine (H.cMoments w).congr fun j => ?_
  rw [Quenched.slot, Quenched.raw_prod, Quenched.rot, cavg_conj_unitary, cavg_shift]

def cSampleWord (l : ℝ) {D : ℕ} (R : Reference D) (w z : List (Fin 2)) : ℂ :=
  cavg (Quenched.prod (rawPair R) w * Quenched.prod (clipped l R) z)

theorem cOne_change {D : ℕ} (R : Reference D) (w z : List (Fin 2)) {l : ℝ} (hl : 0 < l)
    (i : Fin 2) :
    ‖cSampleWord l R (w ++ [i]) z - cSampleWord l R w (i :: z)‖ ≤
      Real.sqrt (Quenched.bound l z ^ 2 * squaredHS (Quenched.prod (rawPair R) w) *
        squaredHS (rawPair R i - clipped l R i)) := by
  have he : cSampleWord l R (w ++ [i]) z - cSampleWord l R w (i :: z) =
      cavg (Quenched.prod (rawPair R) w * ((rawPair R i - clipped l R i) *
        Quenched.prod (clipped l R) z)) := by
    rw [cSampleWord, cSampleWord, Quenched.append]
    simp only [Quenched.prod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      sub_mul, mul_sub, mul_assoc, cavg, Matrix.trace_sub, sub_div]
  rw [he]
  exact cDiscrepancy _ _ _ (Quenched.word_norm R z hl)

/-- Direct complex Cauchy–Schwarz clipping telescope (no real-to-complex inference). -/
theorem cMixed_limit {N p : ℕ → ℕ} {l : ℝ} {F : ∀ i, Fin 2 → Mat (N i)}
    (w z : List (Fin 2)) (hl : 0 < l) (H : ComplexFrozen N p (mixed l) F) :
    Tendsto (fun j => cSampleWord l (slot H.toFrozen j) w z) atTop
      (𝓝 ((Fermion.target (mixed l) (w ++ z) : ℝ) : ℂ)) := by
  induction z generalizing w with
  | nil =>
    simpa [cSampleWord, Quenched.prod] using cavg_raw_limit H w
  | cons i z ih =>
    have hh := ((((Quenched.word_cost w H.toFrozen).const_mul ((Quenched.bound l z) ^ 2)).mul
      (Quenched.clip_cost hl H.toFrozen i)).sqrt)
    rw [mul_zero, Real.sqrt_zero] at hh
    have hc : Tendsto (fun j => cSampleWord l (slot H.toFrozen j) (w ++ [i]) z -
        cSampleWord l (slot H.toFrozen j) w (i :: z)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => cOne_change (slot H.toFrozen j) w z hl i) hh
    have he := (ih (w ++ [i])).sub hc
    simpa only [List.append_assoc, List.singleton_append, sub_sub_cancel, sub_zero] using he

theorem cClip_limit {N p : ℕ → ℕ} {l : ℝ} {F : ∀ i, Fin 2 → Mat (N i)}
    (w : List (Fin 2)) (hl : 0 < l) (H : ComplexFrozen N p (mixed l) F) :
    Tendsto (fun j => cavg (Quenched.prod (clipped l (slot H.toFrozen j)) w)) atTop
      (𝓝 ((Fermion.target (mixed l) w : ℝ) : ℂ)) := by
  simpa [cSampleWord, Quenched.prod] using cMixed_limit [] w hl H

/-- Full complex normalized trace limit on the two-field algebra `plain Cc`. -/
theorem cFinite_trace {N P : ℕ → ℕ} {l : ℝ} {F : ∀ i, Fin 2 → Mat (N i)}
    (h : 0 < l) (H : ComplexFrozen N P (mixed l) F) {x : Alg} (hx : x ∈ plain Cc) :
    Tendsto (fun j => cavg (Pinch.realize l (slot H.toFrozen j) x)) atTop
      (𝓝 ((Pinch.state (canonicalHeatQ l) x : ℝ) : ℂ)) := by
  refine outside (P := fun z => Tendsto (fun j => cavg (Pinch.realize l (slot H.toFrozen j) z))
    atTop (𝓝 ((Pinch.state (canonicalHeatQ l) z : ℝ) : ℂ))) hx ?_ ?_ ?_ ?_
  · intro w hw
    simp only [Pinch.realize_letters, Pinch.match_word l w hw]
    exact cClip_limit (w.map dropCopy) h H
  · simp [cavg]
  · intro x y hx hy
    simp only [map_add, cavg_add, Complex.ofReal_add]
    exact hx.add hy
  · intro c x hx
    have hsmul (j : ℕ) : cavg (Pinch.realize l (slot H.toFrozen j) (c • x)) =
        (c : ℂ) * cavg (Pinch.realize l (slot H.toFrozen j) x) := by
      have hm : c • Pinch.realize l (slot H.toFrozen j) x =
          (c : ℂ) • Pinch.realize l (slot H.toFrozen j) x := by
        ext p q; simp [Complex.real_smul]
      rw [map_smul, hm, cavg_smul]
    simp_rw [hsmul, map_smul, smul_eq_mul, Complex.ofReal_mul]
    exact hx.const_mul (c : ℂ)

/-- Generic telescoping inequality for replacing factors in a list product under `cavg`. -/
theorem cavg_list_prod_sub_le {D : ℕ} (As Bs : List (Coupling D)) (hlen : As.length = Bs.length)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ X ∈ As, ‖X‖ ≤ M) (hB : ∀ Y ∈ Bs, ‖Y‖ ≤ M) :
    ‖cavg As.prod - cavg Bs.prod‖ ≤
      M ^ (As.length - 1) * ∑ k : Fin As.length,
        Real.sqrt (squaredHS (As.get k - Bs.get (k.cast hlen))) := by
  have hprod_norm : ∀ (L : List (Coupling D)), (∀ X ∈ L, ‖X‖ ≤ M) → ‖L.prod‖ ≤ M ^ L.length := by
    intro L hL
    induction L with
    | nil =>
      simp only [List.prod_nil, List.length_nil, pow_zero]
      exact SixBirdsBH.Replica.Scrambling.matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup (Fin D) ℂ)
    | cons X rest ih =>
      simp only [List.prod_cons, List.length_cons, pow_succ']
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul (hL X List.mem_cons_self)
          (ih fun Y hY => hL Y (List.mem_cons_of_mem X hY))
          (norm_nonneg _) hM)
  -- Express `As.prod - Bs.prod` as a telescoping sum over `k : Fin As.length`
  have htele : As.prod - Bs.prod =
      ∑ k : Fin As.length,
        (Bs.take k.val).prod * (As.get k - Bs.get (k.cast hlen)) * (As.drop (k.val + 1)).prod := by
    induction As generalizing Bs with
    | nil =>
      cases Bs with
      | nil => simp
      | cons _ _ => simp at hlen
    | cons A As' ih =>
      cases Bs with
      | nil => simp at hlen
      | cons B Bs' =>
        have hlen' : As'.length = Bs'.length := Nat.succ.inj hlen
        simp only [List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.take_zero, List.prod_nil, Matrix.one_mul,
          List.get_eq_getElem, List.getElem_cons_zero, Fin.cast_zero, List.drop_succ_cons,
          List.drop_zero, Fin.val_succ, List.take_succ_cons, List.prod_cons, List.getElem_cons_succ]
        have hih := ih Bs' hlen' (fun X hX => hA X (List.mem_cons_of_mem _ hX))
          (fun Y hY => hB Y (List.mem_cons_of_mem _ hY))
        have hsum_mul : ∑ x : Fin As'.length,
            B * (Bs'.take x.val).prod *
              (As'[x.val] - (B :: Bs')[(Fin.cast hlen x.succ).val]) * (As'.drop (x.val + 1)).prod =
            B * (As'.prod - Bs'.prod) := by
          rw [hih, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hget : (B :: Bs')[(Fin.cast hlen x.succ).val] = Bs'[x.val] := by
            simp
          rw [hget]
          simp only [List.get_eq_getElem, Fin.val_cast, Matrix.mul_assoc]
        rw [hsum_mul, Matrix.sub_mul, Matrix.mul_sub]
        abel
  rw [← cavg_sub, htele]
  have hlin : cavg (∑ k : Fin As.length,
      (Bs.take k.val).prod * (As.get k - Bs.get (k.cast hlen)) * (As.drop (k.val + 1)).prod) =
      ∑ k : Fin As.length,
        cavg ((Bs.take k.val).prod * (As.get k - Bs.get (k.cast hlen)) * (As.drop (k.val + 1)).prod) := by
    simp only [cavg, Matrix.trace_sum, Finset.sum_div]
  rw [hlin]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hL : ‖(Bs.take k.val).prod‖ ≤ M ^ k.val := by
    have h1 := hprod_norm (Bs.take k.val) fun Y hY => hB Y (List.mem_of_mem_take hY)
    have hl : (Bs.take k.val).length = k.val := by
      rw [List.length_take]; omega
    rwa [hl] at h1
  have hR : ‖(As.drop (k.val + 1)).prod‖ ≤ M ^ (As.length - (k.val + 1)) := by
    have h1 := hprod_norm (As.drop (k.val + 1)) fun X hX => hA X (List.mem_of_mem_drop hX)
    rwa [List.length_drop] at h1
  have hdisc := cDiscrepancy_opNorm (Bs.take k.val).prod (As.get k - Bs.get (k.cast hlen))
    (As.drop (k.val + 1)).prod hL hR (pow_nonneg hM _) (pow_nonneg hM _)
  refine hdisc.trans_eq ?_
  rw [← pow_add]
  congr 2
  omega

/-- Product of `diag(f_r(Sslot)) * B` along a list of scalar probes `fs`. -/
def fieldWord {l : ℝ} (h : 0 < l) {D : ℕ} (R : Reference D)
    (B : Coupling D) (fs : List (SingleTest l)) : Coupling D :=
  (fs.map fun f => Matrix.diagonal (fun i => (f (Sslot h R i) : ℂ)) * B).prod

/-- Corresponding polynomial word in the free algebra `plain Cc`. -/
def polyFieldWord (ps : List (Polynomial ℝ)) : Alg :=
  (ps.map fun p => onA p * Sym B).prod

theorem polyFieldWord_mem_plain (ps : List (Polynomial ℝ)) : polyFieldWord ps ∈ plain Cc := by
  induction ps with
  | nil => exact one_mem _
  | cons p ps ih =>
    simp only [polyFieldWord, List.map_cons, List.prod_cons]
    exact mul_mem (mul_mem (allowed' p) (present (by decide : B ≠ Cc))) ih

theorem realize_polyFieldWord {l : ℝ} (h : 0 < l) {D : ℕ} (R : Reference D)
    (ps : List (Polynomial ℝ)) :
    Pinch.realize l R (polyFieldWord ps) = fieldWord h R (bare l R) (ps.map (probe l)) := by
  induction ps with
  | nil => simp [polyFieldWord, fieldWord]
  | cons p ps ih =>
    simp only [polyFieldWord, fieldWord, List.map_cons, List.prod_cons, map_mul,
      Pinch.evaluated_probe h R p, Pinch.matter_image]
    change (Matrix.diagonal fun i => (probe l p (Sslot h R i) : ℂ)) * bare l R *
        Pinch.realize l R (polyFieldWord ps) = _
    rw [ih]
    rfl

/-- Deleting the diagonal of `bare l R` leaves every polynomial word's complex trace limit unchanged. -/
theorem cavg_off_polyFieldWord_limit {N P : ℕ → ℕ} {l : ℝ} {F : ∀ i, Fin 2 → Mat (N i)}
    (h : 0 < l) (H : ComplexFrozen N P (mixed l) F) (ps : List (Polynomial ℝ)) :
    Tendsto (fun j => cavg (fieldWord h (slot H.toFrozen j)
        (removed l (slot H.toFrozen j)) (ps.map (probe l)))) atTop
      (𝓝 ((Pinch.state (canonicalHeatQ l) (polyFieldWord ps) : ℝ) : ℂ)) := by
  have hbare : Tendsto (fun j => cavg (fieldWord h (slot H.toFrozen j)
      (bare l (slot H.toFrozen j)) (ps.map (probe l)))) atTop
      (𝓝 ((Pinch.state (canonicalHeatQ l) (polyFieldWord ps) : ℝ) : ℂ)) := by
    simpa only [realize_polyFieldWord h] using
      cFinite_trace h H (polyFieldWord_mem_plain ps)
  let Mf : ℝ := ps.foldr (fun p acc => max ‖probe l p‖ acc) 1
  have hMf_pos : 0 < Mf := by
    change 0 < ps.foldr (fun p acc => max ‖probe l p‖ acc) 1
    clear hbare
    induction ps with
    | nil => simp
    | cons p rest ih => exact lt_of_lt_of_le ih (le_max_right _ _)
  have hMf_bound : ∀ p ∈ ps, ‖probe l p‖ ≤ Mf := by
    change ∀ p ∈ ps, ‖probe l p‖ ≤ ps.foldr (fun p acc => max ‖probe l p‖ acc) 1
    clear hbare hMf_pos
    induction ps with
    | nil => intro p hp; simp at hp
    | cons q rest ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact le_max_left _ _
      · exact (ih p hmem).trans (le_max_right _ _)
  let M : ℝ := Mf * offPrice l
  have hM_nn : 0 ≤ M := by
    have : 0 ≤ offPrice l := by unfold offPrice nativeB; positivity
    exact mul_nonneg hMf_pos.le this
  have hdiff_zero : Tendsto (fun j =>
      cavg (fieldWord h (slot H.toFrozen j) (removed l (slot H.toFrozen j)) (ps.map (probe l))) -
      cavg (fieldWord h (slot H.toFrozen j) (bare l (slot H.toFrozen j)) (ps.map (probe l))))
      atTop (𝓝 0) := by
    have hdiag_lim := Pinch.field_mass h H.toFrozen
    have hmaj : Tendsto (fun j =>
        M ^ (ps.length - 1) * ((ps.length : ℝ) * (Mf * Real.sqrt (diagonalMass (bare l (slot H.toFrozen j))))))
        atTop (𝓝 0) := by
      have h1 := ((hdiag_lim.sqrt.const_mul Mf).const_mul (ps.length : ℝ)).const_mul (M ^ (ps.length - 1))
      simpa using h1
    refine squeeze_zero_norm (fun j => ?_) hmaj
    let R := slot H.toFrozen j
    let As := (ps.map (probe l)).map fun f => Matrix.diagonal (fun i => (f (Sslot h R i) : ℂ)) * removed l R
    let Bs := (ps.map (probe l)).map fun f => Matrix.diagonal (fun i => (f (Sslot h R i) : ℂ)) * bare l R
    have hlen : As.length = Bs.length := by simp [As, Bs]
    have hdiag_norm (f : SingleTest l) :
        ‖Matrix.diagonal (fun i : Fin (Quenched.dim (N j)) => (f (Sslot h R i) : ℂ))‖ ≤ ‖f‖ := by
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg f)]
      intro i
      rw [Complex.norm_real]
      exact f.norm_coe_le_norm _
    have hA : ∀ X ∈ As, ‖X‖ ≤ M := by
      intro X hX
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hX
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      exact mul_le_mul ((hdiag_norm _).trans (hMf_bound p hp)) (off_le l R.e R.W)
        (norm_nonneg _) hMf_pos.le
    have hB : ∀ Y ∈ Bs, ‖Y‖ ≤ M := by
      intro Y hY
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hY
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
      have hbl : ‖bare l R‖ ≤ offPrice l := by
        refine (matter_le l R.e R.W).trans ?_
        unfold offPrice nativeB
        have hnn : 0 ≤ 2 / Real.sqrt (1 - canonicalHeatQ l ^ 4) := by positivity
        linarith
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      exact mul_le_mul ((hdiag_norm _).trans (hMf_bound p hp)) hbl
        (norm_nonneg _) hMf_pos.le
    have htele := cavg_list_prod_sub_le As Bs hlen hM_nn hA hB
    have hlenA : As.length = ps.length := by simp [As]
    refine htele.trans ?_
    rw [← hlenA]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM_nn _)
    have hterm (k : Fin As.length) :
        Real.sqrt (squaredHS (As.get k - Bs.get (k.cast hlen))) ≤
          Mf * Real.sqrt (diagonalMass (bare l R)) := by
      have hk : k.val < ps.length := by omega
      let p := ps[k.val]'hk
      have hAs_k : As.get k = Matrix.diagonal (fun i => (probe l p (Sslot h R i) : ℂ)) * removed l R := by
        simp [As, p]
      have hBs_k : Bs.get (k.cast hlen) =
          Matrix.diagonal (fun i => (probe l p (Sslot h R i) : ℂ)) * bare l R := by
        simp [Bs, p]
      rw [hAs_k, hBs_k, ← Matrix.mul_sub]
      have hcost : squaredHS (Matrix.diagonal (fun i => (probe l p (Sslot h R i) : ℂ)) *
          (removed l R - bare l R)) ≤ Mf ^ 2 * diagonalMass (bare l R) := by
        have h1 := Quenched.cost_prod (Matrix.diagonal (fun i => (probe l p (Sslot h R i) : ℂ)))
          (removed l R - bare l R)
        have h2 : ‖Matrix.diagonal (fun i => (probe l p (Sslot h R i) : ℂ))‖ ^ 2 ≤ Mf ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((hdiag_norm _).trans (hMf_bound p (List.getElem_mem hk))) 2
        have h3 : squaredHS (removed l R - bare l R) = diagonalMass (bare l R) := by
          have hsub : removed l R - bare l R = -Matrix.diagonal (fun i => bare l R i i) := by
            unfold removed off bare; abel
          rw [hsub]
          unfold squaredHS diagonalMass
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
        rw [h3] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (by unfold diagonalMass; positivity))
      calc Real.sqrt (squaredHS _)
          ≤ Real.sqrt (Mf ^ 2 * diagonalMass (bare l R)) := Real.sqrt_le_sqrt hcost
        _ = Mf * Real.sqrt (diagonalMass (bare l R)) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hMf_pos.le]
    calc ∑ k : Fin As.length, Real.sqrt (squaredHS (As.get k - Bs.get (k.cast hlen)))
        ≤ ∑ _k : Fin As.length, Mf * Real.sqrt (diagonalMass (bare l R)) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = (As.length : ℝ) * (Mf * Real.sqrt (diagonalMass (bare l R))) := by
          simp
  have hsum := hbare.add hdiff_zero
  simpa using hsum

end ComplexClipping

/-! ### Section 3: Reciprocal-kernel normalization and one-factor-at-a-time HS convergence -/

section ReciprocalNormalization

theorem bohrMehlerKernel_symm (lam x y : ℝ) :
    bohrMehlerKernel lam x y = bohrMehlerKernel lam y x := by
  unfold bohrMehlerKernel
  dsimp only
  congr 1
  apply tprod_congr
  intro j
  unfold bohrMehlerDenomFactor
  ring

/-- Reciprocal square-root kernel `H(x, y) = K(x, y)^{-1/2}`. -/
def recKernel (lam x y : ℝ) : ℝ :=
  (Real.sqrt (bohrMehlerKernel lam x y))⁻¹

theorem recKernel_pos {lam x y : ℝ} (h : 0 < lam)
    (hx : |x / bohrRawRadius lam| ≤ 1) (hy : |y / bohrRawRadius lam| ≤ 1) :
    0 < recKernel lam x y :=
  inv_pos.mpr (Real.sqrt_pos.mpr (bohr_mehler_kernel_pos h hx hy))

theorem recKernel_symm (lam x y : ℝ) : recKernel lam x y = recKernel lam y x := by
  unfold recKernel
  rw [bohrMehlerKernel_symm]

theorem cell_unit {lam : ℝ} (h : 0 < lam) (x : Cell lam) : |x.val / bohrRawRadius lam| ≤ 1 := by
  have hr : 0 < bohrRawRadius lam := (bohr_raw_radius_lt_wall h).1
  rw [abs_div, abs_of_pos hr, div_le_one hr]
  exact abs_le.mpr x.2

theorem recKernel_continuous {lam : ℝ} (h : 0 < lam) :
    Continuous (fun p : Cell lam × Cell lam => recKernel lam p.1.val p.2.val) := by
  unfold recKernel
  refine (Real.continuous_sqrt.comp (SourceLimit.K_continuous h)).inv₀ fun p => ?_
  exact (Real.sqrt_pos.mpr (bohr_mehler_kernel_pos h (cell_unit h p.1) (cell_unit h p.2))).ne'

def recKernelTest {lam : ℝ} (h : 0 < lam) : SquareTest lam :=
  ⟨fun p => recKernel lam p.1.val p.2.val, recKernel_continuous h⟩

/-- Reciprocal-kernel normalized reference `Q̃ = K(0,0)^{-1/2} bohrMehlerBaseMatrix(λ, 0, r, C_off)`. -/
def recRef (lam : ℝ) {D : ℕ} (R : Reference D) : Coupling D :=
  ((recKernel lam 0 0 : ℝ) : ℂ) •
    bohrMehlerBaseMatrix lam (fun _ => 0) (oldLevel lam R.r) (removed lam R)

/-- Uniform dimension-independent operator norm ceiling `Q_*` for `recRef`. -/
def recRefCeiling (lam : ℝ) : ℝ :=
  recKernel lam 0 0 * Real.exp (2 * bohrMehlerLogPrice lam) * offPrice lam

theorem recRefCeiling_pos {lam : ℝ} (h : 0 < lam) : 0 < recRefCeiling lam := by
  unfold recRefCeiling
  have hz : |(0 : ℝ) / bohrRawRadius lam| ≤ 1 := by simp
  have h1 : 0 < recKernel lam 0 0 := recKernel_pos h hz hz
  have h2 : 0 < Real.exp (2 * bohrMehlerLogPrice lam) := Real.exp_pos _
  have h3 : 0 < offPrice lam := by
    unfold offPrice nativeB
    have hq : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
    have hq4 : canonicalHeatQ lam ^ 4 < 1 := pow_lt_one₀ (Real.exp_pos _).le hq (by norm_num)
    have hsub : 0 < 1 - canonicalHeatQ lam ^ 4 := sub_pos.mpr hq4
    positivity
  positivity

theorem recRef_entry {lam : ℝ} (h : 0 < lam) {D : ℕ} (R : Reference D) (i j : Fin D) :
    recRef lam R i j =
      (recKernel lam (oldLevel lam R.r i) (oldLevel lam R.r j) : ℂ) * removed lam R i j := by
  have hz : |(0 : ℝ) / bohrRawRadius lam| ≤ 1 := by simp
  have h0 : 0 < bohrMehlerKernel lam 0 0 := bohr_mehler_kernel_pos h hz hz
  have hij : 0 < bohrMehlerKernel lam (oldLevel lam R.r i) (oldLevel lam R.r j) :=
    bohr_mehler_kernel_pos h (reference_unit h R.r i) (reference_unit h R.r j)
  simp only [recRef, Matrix.smul_apply, smul_eq_mul, bohrMehlerBaseMatrix, bohrWindingSchur,
    bohrMehlerRatio]
  rw [← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  unfold recKernel
  rw [Real.sqrt_div h0.le]
  field_simp [(Real.sqrt_pos.mpr h0).ne', (Real.sqrt_pos.mpr hij).ne']

theorem removed_isHermitian (lam : ℝ) {D : ℕ} (R : Reference D) :
    (removed lam R).IsHermitian := by
  have hm : (bare lam R).IsHermitian := clipped_star R (l := lam) 1
  ext i j
  simp only [removed, off, Matrix.conjTranspose_apply, Matrix.sub_apply, star_sub]
  have h1 : star (matter lam R.e R.W j i) = matter lam R.e R.W i j :=
    congrArg (fun M : Coupling D => M i j) hm
  rw [h1]
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    have hdiag : star (matter lam R.e R.W i i) = matter lam R.e R.W i i :=
      congrArg (fun M : Coupling D => M i i) hm
    rw [hdiag]
  · simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]

theorem recRef_isHermitian {lam : ℝ} (h : 0 < lam) {D : ℕ} (R : Reference D) :
    (recRef lam R).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, recRef_entry h R j i, recRef_entry h R i j,
    star_mul', Complex.star_def, Complex.conj_ofReal, recKernel_symm]
  have hrem := congrArg (fun M : Coupling D => M i j) (removed_isHermitian lam R)
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at hrem
  rw [hrem, mul_comm]

theorem recRef_diag_zero {lam : ℝ} (h : 0 < lam) {D : ℕ} (R : Reference D) (i : Fin D) :
    recRef lam R i i = 0 := by
  rw [recRef_entry h R i i]
  simp [removed, off]

theorem recRef_opNorm_le {lam : ℝ} (h : 0 < lam) {D : ℕ} (R : Reference D) :
    ‖recRef lam R‖ ≤ recRefCeiling lam := by
  have hz : ∀ i : Fin D, |(0 : ℝ) / bohrRawRadius lam| ≤ 1 := fun _ => by simp
  have h0 : 0 < recKernel lam 0 0 := recKernel_pos h (by simp) (by simp)
  unfold recRef recRefCeiling
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h0.le]
  have hb := bohr_mehler_base_schur_bound h (fun _ : Fin D => (0 : ℝ)) (oldLevel lam R.r)
    hz (reference_unit h R.r) (removed lam R)
  have ho := off_le lam R.e R.W
  calc recKernel lam 0 0 * ‖bohrMehlerBaseMatrix lam (fun _ => 0) (oldLevel lam R.r) (removed lam R)‖
      ≤ recKernel lam 0 0 * (Real.exp (2 * bohrMehlerLogPrice lam) * ‖removed lam R‖) :=
        mul_le_mul_of_nonneg_left hb h0.le
    _ ≤ recKernel lam 0 0 * (Real.exp (2 * bohrMehlerLogPrice lam) * offPrice lam) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ho (Real.exp_pos _).le) h0.le
    _ = recKernel lam 0 0 * Real.exp (2 * bohrMehlerLogPrice lam) * offPrice lam := by ring

/-- Finite separated polynomial kernel `P(x, y) = ∑ (p, q) ∈ P, p(x) q(y)`. -/
abbrev SepKernel := List (Polynomial ℝ × Polynomial ℝ)

def evalSepKernel (l : ℝ) (P : SepKernel) (p : Cell l × Cell l) : ℝ :=
  (P.map fun pq => pq.1.eval p.1.val * pq.2.eval p.2.val).sum

def sepKernelTest (l : ℝ) (P : SepKernel) : SquareTest l where
  toFun := evalSepKernel l P
  continuous_toFun := by
    unfold evalSepKernel
    induction P with
    | nil => simpa using continuous_const
    | cons pq rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (((pq.1.continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
        (pq.2.continuous.comp (continuous_subtype_val.comp continuous_snd))).add ih)

private def sepKernelMul (P Q : SepKernel) : SepKernel :=
  P.flatMap fun pq => Q.map fun rs => (pq.1 * rs.1, pq.2 * rs.2)

private theorem sepKernelTest_append (l : ℝ) (P Q : SepKernel) :
    sepKernelTest l (P ++ Q) = sepKernelTest l P + sepKernelTest l Q := by
  ext p
  simp [sepKernelTest, evalSepKernel]

private theorem sepKernelTest_mul (l : ℝ) (P Q : SepKernel) :
    sepKernelTest l (sepKernelMul P Q) = sepKernelTest l P * sepKernelTest l Q := by
  ext p
  induction P with
  | nil => simp [sepKernelMul, sepKernelTest, evalSepKernel]
  | cons pq rest ih =>
    dsimp only [sepKernelTest, ContinuousMap.coe_mk, ContinuousMap.mul_apply, evalSepKernel] at ih ⊢
    simp only [sepKernelMul, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons]
    change (List.map (fun pq => pq.1.eval p.1.val * pq.2.eval p.2.val)
        (List.map (fun rs => (pq.1 * rs.1, pq.2 * rs.2)) Q)).sum +
        (List.map (fun pq => pq.1.eval p.1.val * pq.2.eval p.2.val) (sepKernelMul rest Q)).sum = _
    rw [ih]
    have hterm : (List.map (fun pq => pq.1.eval p.1.val * pq.2.eval p.2.val)
        (List.map (fun rs => (pq.1 * rs.1, pq.2 * rs.2)) Q)).sum =
        pq.1.eval p.1.val * pq.2.eval p.2.val *
          (List.map (fun pq => pq.1.eval p.1.val * pq.2.eval p.2.val) Q).sum := by
      clear ih
      induction Q with
      | nil => simp
      | cons rs Q' ihQ =>
        simp only [List.map_cons, List.sum_cons, Polynomial.eval_mul] at ihQ ⊢
        rw [ihQ]; ring
    rw [hterm]; ring

private def sepPolySubalgebra (l : ℝ) : Subalgebra ℝ (SquareTest l) where
  carrier := {u | ∃ P : SepKernel, u = sepKernelTest l P}
  mul_mem' := by
    rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
    exact ⟨sepKernelMul P Q, (sepKernelTest_mul l P Q).symm⟩
  add_mem' := by
    rintro _ _ ⟨P, rfl⟩ ⟨Q, rfl⟩
    exact ⟨P ++ Q, (sepKernelTest_append l P Q).symm⟩
  algebraMap_mem' r := by
    refine ⟨[(Polynomial.C r, 1)], ?_⟩
    ext p
    simp [sepKernelTest, evalSepKernel]

/-- 2D Stone–Weierstrass density of finite separated polynomials on `Cell l × Cell l`. -/
theorem exists_sepKernel_approx {l : ℝ} (u : SquareTest l) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : SepKernel, ‖u - sepKernelTest l P‖ < ε := by
  have hsep : (sepPolySubalgebra l).SeparatesPoints := by
    intro p q hpq
    by_cases h1 : p.1 ≠ q.1
    · refine ⟨sepKernelTest l [(Polynomial.X, 1)], ⟨_, ⟨[(Polynomial.X, 1)], rfl⟩, rfl⟩, ?_⟩
      simp only [sepKernelTest, evalSepKernel, ContinuousMap.coe_mk, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Polynomial.eval_X, Polynomial.eval_one, mul_one, add_zero]
      exact fun h => h1 (Subtype.ext h)
    · push_neg at h1
      have h2 : p.2 ≠ q.2 := fun h => hpq (Prod.ext h1 h)
      refine ⟨sepKernelTest l [(1, Polynomial.X)], ⟨_, ⟨[(1, Polynomial.X)], rfl⟩, rfl⟩, ?_⟩
      simp only [sepKernelTest, evalSepKernel, ContinuousMap.coe_mk, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Polynomial.eval_X, Polynomial.eval_one, one_mul, add_zero]
      exact fun h => h2 (Subtype.ext h)
  have htop : (sepPolySubalgebra l).topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ hsep
  have hmem : u ∈ closure ((sepPolySubalgebra l : Set (SquareTest l))) := by
    have : u ∈ (sepPolySubalgebra l).topologicalClosure := htop.symm ▸ trivial
    exact this
  obtain ⟨v, ⟨P, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp hmem ε hε
  exact ⟨P, by rwa [dist_eq_norm] at hv⟩

/-- Separated polynomial Schur multiplier applied to `C_off = removed l R`. -/
def sepSchur {l : ℝ} (h : 0 < l) {D : ℕ} (R : Reference D) (P : SepKernel) : Coupling D :=
  (P.map fun pq =>
    Matrix.diagonal (fun i => (probe l pq.1 (Sslot h R i) : ℂ)) *
      removed l R *
    Matrix.diagonal (fun i => (probe l pq.2 (Sslot h R i) : ℂ))).sum

theorem sepSchur_entry {l : ℝ} (h : 0 < l) {D : ℕ} (R : Reference D) (P : SepKernel) (i j : Fin D) :
    sepSchur h R P i j =
      (sepKernelTest l P (Sslot h R i, Sslot h R j) : ℂ) * removed l R i j := by
  induction P with
  | nil => simp [sepSchur, sepKernelTest, evalSepKernel]
  | cons pq rest ih =>
    simp only [sepSchur, List.map_cons, List.sum_cons, Matrix.add_apply]
    change _ + sepSchur h R rest i j = _
    rw [ih]
    simp only [sepKernelTest, evalSepKernel, ContinuousMap.coe_mk, List.map_cons, List.sum_cons,
      Complex.ofReal_add, add_mul]
    congr 1
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, probe, ContinuousMap.coe_mk,
      Complex.ofReal_mul]
    ring

/-- Dimension-independent operator norm ceiling for `sepSchur h R P`. -/
def sepSchurCeiling (l : ℝ) (P : SepKernel) : ℝ :=
  (P.map fun pq => ‖probe l pq.1‖ * ‖probe l pq.2‖).sum * offPrice l

theorem sepSchurCeiling_nonneg (l : ℝ) (P : SepKernel) : 0 ≤ sepSchurCeiling l P := by
  unfold sepSchurCeiling
  have h1 : 0 ≤ (P.map fun pq => ‖probe l pq.1‖ * ‖probe l pq.2‖).sum := by
    induction P with
    | nil => simp
    | cons pq rest ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ih
  have h2 : 0 ≤ offPrice l := by unfold offPrice nativeB; positivity
  exact mul_nonneg h1 h2

theorem sepSchur_opNorm_le {l : ℝ} (h : 0 < l) {D : ℕ} (R : Reference D) (P : SepKernel) :
    ‖sepSchur h R P‖ ≤ sepSchurCeiling l P := by
  have hdiag (f : SingleTest l) :
      ‖Matrix.diagonal (fun i : Fin D => (f (Sslot h R i) : ℂ))‖ ≤ ‖f‖ := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg f)]
    intro i; rw [Complex.norm_real]; exact f.norm_coe_le_norm _
  unfold sepSchur sepSchurCeiling
  induction P with
  | nil => simp
  | cons pq rest ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    have h1 := Matrix.l2_opNorm_mul
      (Matrix.diagonal (fun i => (probe l pq.1 (Sslot h R i) : ℂ)) * removed l R)
      (Matrix.diagonal (fun i => (probe l pq.2 (Sslot h R i) : ℂ)))
    have h2 := Matrix.l2_opNorm_mul
      (Matrix.diagonal (fun i => (probe l pq.1 (Sslot h R i) : ℂ)))
      (removed l R)
    have h3 : ‖Matrix.diagonal (fun i => (probe l pq.1 (Sslot h R i) : ℂ)) * removed l R‖ ≤
        ‖probe l pq.1‖ * offPrice l :=
      h2.trans (mul_le_mul (hdiag _) (off_le l R.e R.W) (norm_nonneg _) (norm_nonneg _))
    calc ‖Matrix.diagonal (fun i => (probe l pq.1 (Sslot h R i) : ℂ)) * removed l R *
          Matrix.diagonal (fun i => (probe l pq.2 (Sslot h R i) : ℂ))‖
        ≤ (‖probe l pq.1‖ * offPrice l) * ‖probe l pq.2‖ :=
          h1.trans (mul_le_mul h3 (hdiag _) (norm_nonneg _) (by unfold offPrice nativeB; positivity))
      _ = ‖probe l pq.1‖ * ‖probe l pq.2‖ * offPrice l := by ring

/-- Normalized HS approximation error `‖(H - P) # C_off‖_{2,D} ≤ ‖H - P‖_∞ * offPrice l`. -/
theorem squaredHS_recRef_sub_sepSchur_le {l : ℝ} (h : 0 < l) {D : ℕ} (R : Reference D)
    (P : SepKernel) :
    squaredHS (recRef l R - sepSchur h R P) ≤
      ‖recKernelTest h - sepKernelTest l P‖ ^ 2 * offPrice l ^ 2 := by
  have hslot_val (i : Fin D) : (Sslot h R i).val = oldLevel l R.r i := by
    rw [Sslot, point_eq h (reference_unit h R.r)]
  have hentry (i j : Fin D) :
      ‖(recRef l R - sepSchur h R P) i j‖ ^ 2 ≤
        ‖recKernelTest h - sepKernelTest l P‖ ^ 2 * ‖removed l R i j‖ ^ 2 := by
    rw [Matrix.sub_apply, recRef_entry h R i j, sepSchur_entry h R P i j, ← sub_mul, norm_mul,
      mul_pow, ← Complex.ofReal_sub, Complex.norm_real]
    have hcoeff : |(recKernelTest h - sepKernelTest l P) (Sslot h R i, Sslot h R j)| ≤
        ‖recKernelTest h - sepKernelTest l P‖ :=
      (recKernelTest h - sepKernelTest l P).norm_coe_le_norm _
    have heq : recKernel l (oldLevel l R.r i) (oldLevel l R.r j) -
        sepKernelTest l P (Sslot h R i, Sslot h R j) =
        (recKernelTest h - sepKernelTest l P) (Sslot h R i, Sslot h R j) := by
      simp [recKernelTest, hslot_val]
    rw [heq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hcoeff 2) (sq_nonneg _)
  have h1 : squaredHS (recRef l R - sepSchur h R P) ≤
      ‖recKernelTest h - sepKernelTest l P‖ ^ 2 * squaredHS (removed l R) := by
    unfold squaredHS
    rw [← mul_assoc, mul_comm (‖recKernelTest h - sepKernelTest l P‖ ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) D))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hentry i j
  have h2 : squaredHS (removed l R) ≤ offPrice l ^ 2 :=
    (squaredHS_le_opNorm_sq (removed l R)).trans (pow_le_pow_left₀ (norm_nonneg _) (off_le l R.e R.W) 2)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))

/-- Word built from polynomial scalar factors and separated polynomial Schur multipliers. -/
def sepFieldWord {l : ℝ} (h : 0 < l) {D : ℕ} (R : Reference D)
    (items : List (Polynomial ℝ × SepKernel)) : Coupling D :=
  (items.map fun it =>
    Matrix.diagonal (fun i => (probe l it.1 (Sslot h R i) : ℂ)) * sepSchur h R it.2).prod

/-- Purely native algebraic expansion of `sepFieldWord`: each choice of separated terms produces
a cyclic polynomial word in `Pinch.state (canonicalHeatQ l)`. -/
def expandSepTerms :
    List (Polynomial ℝ × SepKernel) → List (List (Polynomial ℝ × Polynomial ℝ))
  | [] => [[]]
  | (u, P) :: rest =>
      P.flatMap fun pq =>
        (expandSepTerms rest).map fun tail => (u * pq.1, pq.2) :: tail

/-- Cycle the right-side diagonal polynomials forward to form an ordinary `polyFieldWord`. -/
def cycleSepChoice : List (Polynomial ℝ × Polynomial ℝ) → List (Polynomial ℝ)
  | [] => []
  | (a₀, b₀) :: rest =>
      let rec go (prevB : Polynomial ℝ) :
          List (Polynomial ℝ × Polynomial ℝ) → List (Polynomial ℝ) × Polynomial ℝ
        | [] => ([], prevB)
        | (a, b) :: xs =>
            let res := go b xs
            ((prevB * a) :: res.1, res.2)
      let res := go b₀ rest
      (res.2 * a₀) :: res.1

/-- Purely native complex trace value of a separated-polynomial word (independent of `H` and `D`). -/
def sepWordNativeVal (l : ℝ) (items : List (Polynomial ℝ × SepKernel)) : ℂ :=
  ((expandSepTerms items).map fun ch =>
    ((Pinch.state (canonicalHeatQ l) (polyFieldWord (cycleSepChoice ch)) : ℝ) : ℂ)).sum

private def sepChoiceProd {l : ℝ} (h : 0 < l) {D : ℕ} (R : Reference D)
    (ch : List (Polynomial ℝ × Polynomial ℝ)) : Coupling D :=
  (ch.map fun ab =>
    Matrix.diagonal (fun i => (probe l ab.1 (Sslot h R i) : ℂ)) *
      removed l R *
    Matrix.diagonal (fun i => (probe l ab.2 (Sslot h R i) : ℂ))).prod

private theorem sepFieldWord_eq_sum_choices {l : ℝ} (h : 0 < l) {D : ℕ} (R : Reference D)
    (items : List (Polynomial ℝ × SepKernel)) :
    sepFieldWord h R items = ((expandSepTerms items).map (sepChoiceProd h R)).sum := by
  induction items with
  | nil => simp [sepFieldWord, expandSepTerms, sepChoiceProd]
  | cons it rest ih =>
    rcases it with ⟨u, P⟩
    simp only [sepFieldWord, List.map_cons, List.prod_cons]
    change Matrix.diagonal (fun i => (probe l u (Sslot h R i) : ℂ)) * sepSchur h R P *
        sepFieldWord h R rest = _
    rw [ih]
    have hmul_sum : ∀ (A : Coupling D) (L : List (Coupling D)),
        A * L.sum = (L.map (A * ·)).sum := by
      intro A L; induction L with
      | nil => simp
      | cons X xs ihL => simp [Matrix.mul_add, ihL]
    have hsum_mul : ∀ (L : List (Coupling D)) (B : Coupling D),
        L.sum * B = (L.map (· * B)).sum := by
      intro L B; induction L with
      | nil => simp
      | cons X xs ihL => simp [Matrix.add_mul, ihL]
    have hdiag_mul (p q : Polynomial ℝ) :
        Matrix.diagonal (fun i : Fin D => (probe l p (Sslot h R i) : ℂ)) *
        Matrix.diagonal (fun i : Fin D => (probe l q (Sslot h R i) : ℂ)) =
        Matrix.diagonal (fun i : Fin D => (probe l (p * q) (Sslot h R i) : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i; simp [probe, Polynomial.eval_mul]
    have hstep : Matrix.diagonal (fun i => (probe l u (Sslot h R i) : ℂ)) * sepSchur h R P *
        ((expandSepTerms rest).map (sepChoiceProd h R)).sum =
        ((P.map fun pq =>
            (Matrix.diagonal (fun i => (probe l (u * pq.1) (Sslot h R i) : ℂ)) * removed l R *
              Matrix.diagonal (fun i => (probe l pq.2 (Sslot h R i) : ℂ))) *
            ((expandSepTerms rest).map (sepChoiceProd h R)).sum)).sum := by
      unfold sepSchur
      rw [hmul_sum (Matrix.diagonal fun i => (probe l u (Sslot h R i) : ℂ)), hsum_mul,
        List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun pq _ => ?_
      simp only [Function.comp_apply, ← Matrix.mul_assoc, hdiag_mul]
    rw [hstep]
    change _ = ((P.flatMap fun pq => (expandSepTerms rest).map fun tail => (u * pq.1, pq.2) :: tail).map
      (sepChoiceProd h R)).sum
    clear ih hstep
    induction P with
    | nil => simp
    | cons pq P' ihP =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
        List.sum_append] at ihP ⊢
      rw [ihP]
      congr 1
      rw [hmul_sum, List.map_map, List.map_map]
      rfl

private theorem cavg_sepChoiceProd_eq_cycle {l : ℝ} (h : 0 < l) {D : ℕ} (R : Reference D)
    (ch : List (Polynomial ℝ × Polynomial ℝ)) :
    cavg (sepChoiceProd h R ch) =
      cavg (fieldWord h R (removed l R) ((cycleSepChoice ch).map (probe l))) := by
  have hdiag_mul (p q : Polynomial ℝ) :
      Matrix.diagonal (fun i : Fin D => (probe l p (Sslot h R i) : ℂ)) *
      Matrix.diagonal (fun i : Fin D => (probe l q (Sslot h R i) : ℂ)) =
      Matrix.diagonal (fun i : Fin D => (probe l (p * q) (Sslot h R i) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; simp [probe, Polynomial.eval_mul]
  cases ch with
  | nil => simp [sepChoiceProd, cycleSepChoice, fieldWord]
  | cons ab₀ rest =>
    rcases ab₀ with ⟨a₀, b₀⟩
    -- Prove the helper identity for `go`
    have hgo : ∀ (prevB : Polynomial ℝ) (xs : List (Polynomial ℝ × Polynomial ℝ)),
        Matrix.diagonal (fun i => (probe l prevB (Sslot h R i) : ℂ)) * sepChoiceProd h R xs =
          fieldWord h R (removed l R) ((cycleSepChoice.go prevB xs).1.map (probe l)) *
            Matrix.diagonal (fun i => (probe l (cycleSepChoice.go prevB xs).2 (Sslot h R i) : ℂ)) := by
      intro prevB xs
      induction xs generalizing prevB with
      | nil =>
        simp [sepChoiceProd, cycleSepChoice.go, fieldWord]
      | cons ab xs ih =>
        rcases ab with ⟨a, b⟩
        simp only [sepChoiceProd, List.map_cons, List.prod_cons, cycleSepChoice.go, fieldWord]
        change Matrix.diagonal (fun i => (probe l prevB (Sslot h R i) : ℂ)) *
            (Matrix.diagonal (fun i => (probe l a (Sslot h R i) : ℂ)) * removed l R *
              Matrix.diagonal (fun i => (probe l b (Sslot h R i) : ℂ)) * sepChoiceProd h R xs) = _
        have hstep : Matrix.diagonal (fun i => (probe l prevB (Sslot h R i) : ℂ)) *
            (Matrix.diagonal (fun i => (probe l a (Sslot h R i) : ℂ)) * removed l R *
              Matrix.diagonal (fun i => (probe l b (Sslot h R i) : ℂ)) * sepChoiceProd h R xs) =
            (Matrix.diagonal (fun i => (probe l (prevB * a) (Sslot h R i) : ℂ)) * removed l R) *
              (Matrix.diagonal (fun i => (probe l b (Sslot h R i) : ℂ)) * sepChoiceProd h R xs) := by
          rw [← hdiag_mul prevB a]; simp only [Matrix.mul_assoc]
        rw [hstep, ih b]
        simp only [fieldWord, Matrix.mul_assoc]
    simp only [sepChoiceProd, List.map_cons, List.prod_cons, cycleSepChoice, fieldWord]
    change cavg (Matrix.diagonal (fun i => (probe l a₀ (Sslot h R i) : ℂ)) * removed l R *
        Matrix.diagonal (fun i => (probe l b₀ (Sslot h R i) : ℂ)) * sepChoiceProd h R rest) = _
    have h1 : Matrix.diagonal (fun i => (probe l a₀ (Sslot h R i) : ℂ)) * removed l R *
        Matrix.diagonal (fun i => (probe l b₀ (Sslot h R i) : ℂ)) * sepChoiceProd h R rest =
        (Matrix.diagonal (fun i => (probe l a₀ (Sslot h R i) : ℂ)) * removed l R) *
          (Matrix.diagonal (fun i => (probe l b₀ (Sslot h R i) : ℂ)) * sepChoiceProd h R rest) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hgo b₀ rest, ← Matrix.mul_assoc, cavg_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hdiag_mul]
    simp only [fieldWord, Matrix.mul_assoc]

/-- Every separated-polynomial word converges in complex trace to its purely native `Pinch.state` value. -/
theorem cavg_sepFieldWord_limit {N P : ℕ → ℕ} {l : ℝ} {F : ∀ i, Fin 2 → Mat (N i)}
    (h : 0 < l) (H : ComplexFrozen N P (mixed l) F)
    (items : List (Polynomial ℝ × SepKernel)) :
    Tendsto (fun j => cavg (sepFieldWord h (slot H.toFrozen j) items)) atTop
      (𝓝 (sepWordNativeVal l items)) := by
  have hsum_cavg : ∀ (D : ℕ) (L : List (Coupling D)), cavg L.sum = (L.map cavg).sum := by
    intro D L; induction L with
    | nil => simp [cavg_zero]
    | cons X xs ih => simp [cavg_add, ih]
  have heq (j : ℕ) : cavg (sepFieldWord h (slot H.toFrozen j) items) =
      ((expandSepTerms items).map fun ch =>
        cavg (fieldWord h (slot H.toFrozen j) (removed l (slot H.toFrozen j))
          ((cycleSepChoice ch).map (probe l)))).sum := by
    rw [sepFieldWord_eq_sum_choices, hsum_cavg, List.map_map]
    congr 1
    refine List.map_congr_left fun ch _ => ?_
    exact cavg_sepChoiceProd_eq_cycle h (slot H.toFrozen j) ch
  simp_rw [heq]
  unfold sepWordNativeVal
  induction (expandSepTerms items) with
  | nil => simp
  | cons ch rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (cavg_off_polyFieldWord_limit h H (cycleSepChoice ch)).add ih

/-- Successive one-factor-at-a-time approximation: for any continuous word `fs` and any `ε > 0`,
there exists a finite separated-polynomial word `items` whose complex normalized trace stays
within `ε` of `fieldWord h R (recRef l R) fs` uniformly over ALL dimensions `D` and ALL `R`. -/
theorem exists_sep_approx_for_word {l : ℝ} (h : 0 < l) (fs : List (SingleTest l))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ items : List (Polynomial ℝ × SepKernel),
      ∀ {D : ℕ} (R : Reference D),
        ‖cavg (fieldWord h R (recRef l R) fs) - cavg (sepFieldWord h R items)‖ < ε := by
  have hdiag (D : ℕ) (R : Reference D) (f : SingleTest l) :
      ‖Matrix.diagonal (fun i : Fin D => (f (Sslot h R i) : ℂ))‖ ≤ ‖f‖ := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg f)]
    intro i; rw [Complex.norm_real]; exact f.norm_coe_le_norm _
  have hQ_pos : 0 < recRefCeiling l := recRefCeiling_pos h
  have hoff_pos : 0 < offPrice l := by
    unfold offPrice nativeB
    have hq : canonicalHeatQ l < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
    have hq4 : canonicalHeatQ l ^ 4 < 1 := pow_lt_one₀ (Real.exp_pos _).le hq (by norm_num)
    have hsub : 0 < 1 - canonicalHeatQ l ^ 4 := sub_pos.mpr hq4
    positivity
  -- Generalized left-to-right induction carrying a fixed prefix `pref` with dimension-independent
  -- norm bound `bL ≥ 1`!
  have haux : ∀ (rem : List (SingleTest l)) (pref : List (Polynomial ℝ × SepKernel))
      (bL : ℝ), 1 ≤ bL →
      (∀ {D : ℕ} (R : Reference D), ‖sepFieldWord h R pref‖ ≤ bL) →
      ∀ δ > 0, ∃ suf : List (Polynomial ℝ × SepKernel),
        ∀ {D : ℕ} (R : Reference D),
          ‖cavg (sepFieldWord h R pref * fieldWord h R (recRef l R) rem) -
           cavg (sepFieldWord h R (pref ++ suf))‖ < δ := by
    intro rem
    induction rem with
    | nil =>
      intro pref bL _ _ δ hδ
      refine ⟨[], fun R => ?_⟩
      simp [fieldWord, hδ]
    | cons f rest ih =>
      intro pref bL hbL hpref δ hδ
      let bR : ℝ := (rest.map fun g => (‖g‖ + 1) * recRefCeiling l).prod
      have hbR_pos : 0 < bR := by
        dsimp [bR]
        clear ih hpref hbL
        induction rest with
        | nil => simp
        | cons g gs ihg =>
          simp only [List.map_cons, List.prod_cons]
          exact mul_pos (mul_pos (by linarith [norm_nonneg g]) hQ_pos) ihg
      have hrest_norm : ∀ {D : ℕ} (R : Reference D),
          ‖fieldWord h R (recRef l R) rest‖ ≤ bR := by
        intro D R
        dsimp [bR]
        clear ih hpref hbL hbR_pos
        induction rest with
        | nil =>
          simp only [fieldWord, List.map_nil, List.prod_nil]
          exact SixBirdsBH.Replica.Scrambling.matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup (Fin D) ℂ)
        | cons g gs ihg =>
          simp only [fieldWord, List.map_cons, List.prod_cons]
          have h1 : ‖Matrix.diagonal (fun i => (g (Sslot h R i) : ℂ)) * recRef l R‖ ≤
              (‖g‖ + 1) * recRefCeiling l :=
            (Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul ((hdiag D R g).trans (by linarith)) (recRef_opNorm_le h R)
                (norm_nonneg _) (by linarith [norm_nonneg g]))
          exact (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul h1 ihg (norm_nonneg _) (by positivity))
      -- Step 1: approximate `f` by polynomial `u` with tolerance `η₁`
      let η₁ : ℝ := δ / (4 * bL * bR * recRefCeiling l)
      have hη₁ : 0 < η₁ := by dsimp [η₁]; positivity
      obtain ⟨u, hu⟩ := Pinch.approx f hη₁
      -- Step 2: approximate `recKernelTest h` by `P : SepKernel` with tolerance `η₂`
      let η₂ : ℝ := δ / (4 * bL * bR * (‖probe l u‖ + 1) * offPrice l)
      have hη₂ : 0 < η₂ := by dsimp [η₂]; positivity
      obtain ⟨P, hP⟩ := exists_sepKernel_approx (recKernelTest h) hη₂
      -- New prefix `pref ++ [(u, P)]` has dimension-independent norm ceiling `bL'`
      let bL' : ℝ := max 1 (bL * (‖probe l u‖ * sepSchurCeiling l P))
      have hbL' : 1 ≤ bL' := le_max_left _ _
      have hpref' : ∀ {D : ℕ} (R : Reference D), ‖sepFieldWord h R (pref ++ [(u, P)])‖ ≤ bL' := by
        intro D R
        have hsplit : sepFieldWord h R (pref ++ [(u, P)]) =
            sepFieldWord h R pref *
              (Matrix.diagonal (fun i => (probe l u (Sslot h R i) : ℂ)) * sepSchur h R P) := by
          simp [sepFieldWord]
        rw [hsplit]
        have hstep : ‖Matrix.diagonal (fun i => (probe l u (Sslot h R i) : ℂ)) * sepSchur h R P‖ ≤
            ‖probe l u‖ * sepSchurCeiling l P :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul (hdiag D R (probe l u)) (sepSchur_opNorm_le h R P)
              (norm_nonneg _) (norm_nonneg _))
        exact ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul (hpref R) hstep (norm_nonneg _) (by linarith))).trans (le_max_right _ _)
      obtain ⟨suf, hsuf⟩ := ih (pref ++ [(u, P)]) bL' hbL' hpref' (δ / 2) (half_pos hδ)
      refine ⟨(u, P) :: suf, fun {D} R => ?_⟩
      have hcat : pref ++ (u, P) :: suf = (pref ++ [(u, P)]) ++ suf := by simp
      rw [hcat]
      let X₁ := sepFieldWord h R pref * fieldWord h R (recRef l R) (f :: rest)
      let X₂ := sepFieldWord h R (pref ++ [(u, P)]) * fieldWord h R (recRef l R) rest
      let X₃ := sepFieldWord h R ((pref ++ [(u, P)]) ++ suf)
      have hsplit_head : X₁ - X₂ =
          sepFieldWord h R pref *
            ((Matrix.diagonal (fun i => ((f (Sslot h R i) - probe l u (Sslot h R i)) : ℂ)) * recRef l R +
              Matrix.diagonal (fun i => (probe l u (Sslot h R i) : ℂ)) * (recRef l R - sepSchur h R P)) *
              fieldWord h R (recRef l R) rest) := by
        have hpref_split : sepFieldWord h R (pref ++ [(u, P)]) =
            sepFieldWord h R pref *
              (Matrix.diagonal (fun i => (probe l u (Sslot h R i) : ℂ)) * sepSchur h R P) := by
          simp [sepFieldWord]
        have hdiag_sub : Matrix.diagonal (fun i : Fin D => ((f (Sslot h R i) - probe l u (Sslot h R i)) : ℂ)) =
            Matrix.diagonal (fun i => (f (Sslot h R i) : ℂ)) -
            Matrix.diagonal (fun i => (probe l u (Sslot h R i) : ℂ)) := by
          ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
        dsimp [X₁, X₂]
        rw [hpref_split]
        simp only [fieldWord, List.map_cons, List.prod_cons, hdiag_sub,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        abel
      have hE1 : ‖cavg (sepFieldWord h R pref *
            (Matrix.diagonal (fun i => ((f (Sslot h R i) - probe l u (Sslot h R i)) : ℂ)) * recRef l R) *
            fieldWord h R (recRef l R) rest)‖ < δ / 4 := by
        have hdisc := cDiscrepancy_opNorm (sepFieldWord h R pref)
          (Matrix.diagonal (fun i => ((f (Sslot h R i) - probe l u (Sslot h R i)) : ℂ)) * recRef l R)
          (fieldWord h R (recRef l R) rest)
          (hpref R) (hrest_norm R) (by linarith) hbR_pos.le
        -- Use strictness from `hu : ‖f - probe l u‖ < η₁`
        have hstrict : ‖f - probe l u‖ * recRefCeiling l < η₁ * recRefCeiling l :=
          mul_lt_mul_of_pos_right hu hQ_pos
        have hhs' : squaredHS (Matrix.diagonal (fun i => ((f (Sslot h R i) - probe l u (Sslot h R i)) : ℂ)) *
            recRef l R) ≤ (‖f - probe l u‖ * recRefCeiling l) ^ 2 := by
          have hdn : ‖Matrix.diagonal (fun i : Fin D => ((f (Sslot h R i) - probe l u (Sslot h R i)) : ℂ))‖ ≤
              ‖f - probe l u‖ := by
            rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
            intro i; rw [← Complex.ofReal_sub, Complex.norm_real]
            exact (f - probe l u).norm_coe_le_norm _
          calc squaredHS _
              ≤ ‖Matrix.diagonal (fun i => ((f (Sslot h R i) - probe l u (Sslot h R i)) : ℂ))‖ ^ 2 *
                  squaredHS (recRef l R) := Quenched.cost_prod _ _
            _ ≤ ‖f - probe l u‖ ^ 2 * recRefCeiling l ^ 2 :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hdn 2)
                  ((squaredHS_le_opNorm_sq _).trans (pow_le_pow_left₀ (norm_nonneg _) (recRef_opNorm_le h R) 2))
                  (Quenched.cost_nn _) (sq_nonneg _)
            _ = (‖f - probe l u‖ * recRefCeiling l) ^ 2 := by ring
        have hsq' : Real.sqrt (squaredHS (Matrix.diagonal (fun i => ((f (Sslot h R i) - probe l u (Sslot h R i)) : ℂ)) *
            recRef l R)) ≤ ‖f - probe l u‖ * recRefCeiling l :=
          (Real.sqrt_le_sqrt hhs').trans_eq (Real.sqrt_sq (mul_nonneg (norm_nonneg _) hQ_pos.le))
        calc ‖cavg _‖
            ≤ bL * bR * Real.sqrt (squaredHS _) := hdisc
          _ ≤ bL * bR * (‖f - probe l u‖ * recRefCeiling l) :=
              mul_le_mul_of_nonneg_left hsq' (by positivity)
          _ < bL * bR * (η₁ * recRefCeiling l) :=
              mul_lt_mul_of_pos_left hstrict (by positivity)
          _ = δ / 4 := by dsimp [η₁]; field_simp [hbR_pos.ne', hQ_pos.ne', (show bL ≠ 0 by linarith)]
      have hE2 : ‖cavg (sepFieldWord h R pref *
            (Matrix.diagonal (fun i => (probe l u (Sslot h R i) : ℂ)) * (recRef l R - sepSchur h R P)) *
            fieldWord h R (recRef l R) rest)‖ < δ / 4 := by
        have hdisc := cDiscrepancy_opNorm (sepFieldWord h R pref)
          (Matrix.diagonal (fun i => (probe l u (Sslot h R i) : ℂ)) * (recRef l R - sepSchur h R P))
          (fieldWord h R (recRef l R) rest)
          (hpref R) (hrest_norm R) (by linarith) hbR_pos.le
        have hhs : squaredHS (Matrix.diagonal (fun i => (probe l u (Sslot h R i) : ℂ)) *
            (recRef l R - sepSchur h R P)) ≤
            ((‖probe l u‖ + 1) * ‖recKernelTest h - sepKernelTest l P‖ * offPrice l) ^ 2 := by
          have h1 := Quenched.cost_prod (Matrix.diagonal (fun i => (probe l u (Sslot h R i) : ℂ)))
            (recRef l R - sepSchur h R P)
          have h2 : ‖Matrix.diagonal (fun i => (probe l u (Sslot h R i) : ℂ))‖ ^ 2 ≤
              (‖probe l u‖ + 1) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) ((hdiag D R (probe l u)).trans (by linarith)) 2
          have h3 := squaredHS_recRef_sub_sepSchur_le h R P
          calc squaredHS _
              ≤ ‖Matrix.diagonal (fun i => (probe l u (Sslot h R i) : ℂ))‖ ^ 2 *
                  squaredHS (recRef l R - sepSchur h R P) := h1
            _ ≤ (‖probe l u‖ + 1) ^ 2 *
                  (‖recKernelTest h - sepKernelTest l P‖ ^ 2 * offPrice l ^ 2) :=
                mul_le_mul h2 h3 (Quenched.cost_nn _) (sq_nonneg _)
            _ = ((‖probe l u‖ + 1) * ‖recKernelTest h - sepKernelTest l P‖ * offPrice l) ^ 2 := by ring
        have hsq : Real.sqrt (squaredHS _) ≤
            (‖probe l u‖ + 1) * ‖recKernelTest h - sepKernelTest l P‖ * offPrice l :=
          (Real.sqrt_le_sqrt hhs).trans_eq (Real.sqrt_sq (by positivity))
        have hstrict : (‖probe l u‖ + 1) * ‖recKernelTest h - sepKernelTest l P‖ * offPrice l <
            (‖probe l u‖ + 1) * η₂ * offPrice l := by
          have h1 := mul_lt_mul_of_pos_left hP (by linarith [norm_nonneg (probe l u)] : 0 < ‖probe l u‖ + 1)
          exact mul_lt_mul_of_pos_right h1 hoff_pos
        calc ‖cavg _‖
            ≤ bL * bR * Real.sqrt (squaredHS _) := hdisc
          _ ≤ bL * bR * ((‖probe l u‖ + 1) * ‖recKernelTest h - sepKernelTest l P‖ * offPrice l) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ < bL * bR * ((‖probe l u‖ + 1) * η₂ * offPrice l) :=
              mul_lt_mul_of_pos_left hstrict (by positivity)
          _ = δ / 4 := by
              dsimp [η₂]
              have hu1 : ‖probe l u‖ + 1 ≠ 0 := by linarith [norm_nonneg (probe l u)]
              field_simp [hbR_pos.ne', hoff_pos.ne', hu1, (show bL ≠ 0 by linarith)]
      have hhead : ‖cavg X₁ - cavg X₂‖ < δ / 2 := by
        have hsum_eq : X₁ - X₂ =
            sepFieldWord h R pref *
              (Matrix.diagonal (fun i => ((f (Sslot h R i) - probe l u (Sslot h R i)) : ℂ)) * recRef l R) *
              fieldWord h R (recRef l R) rest +
            sepFieldWord h R pref *
              (Matrix.diagonal (fun i => (probe l u (Sslot h R i) : ℂ)) * (recRef l R - sepSchur h R P)) *
              fieldWord h R (recRef l R) rest := by
          rw [hsplit_head, Matrix.add_mul, Matrix.mul_add]
          simp only [Matrix.mul_assoc]
        rw [← cavg_sub, hsum_eq, cavg_add]
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ < δ / 4 + δ / 4 := add_lt_add hE1 hE2
          _ = δ / 2 := by ring
      have htail := hsuf R
      calc ‖cavg X₁ - cavg X₃‖
          = ‖(cavg X₁ - cavg X₂) + (cavg X₂ - cavg X₃)‖ := by ring_nf
        _ ≤ ‖cavg X₁ - cavg X₂‖ + ‖cavg X₂ - cavg X₃‖ := norm_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hhead htail
        _ = δ := by ring
  obtain ⟨items, hitems⟩ := haux fs [] 1 le_rfl (fun {D} _ => by
    simp only [sepFieldWord, List.map_nil, List.prod_nil]
    exact SixBirdsBH.Replica.Scrambling.matrix_unitary_norm_le_one (1 : Matrix.unitaryGroup (Fin D) ℂ)) ε hε
  refine ⟨items, fun {D} R => ?_⟩
  simpa [sepFieldWord] using hitems R

/-- Canonical approximating sequence of separated-polynomial words for `fs` (depends ONLY on `l, fs`). -/
private def canonicalSepApprox {l : ℝ} (h : 0 < l) (fs : List (SingleTest l)) (n : ℕ) :
    List (Polynomial ℝ × SepKernel) :=
  (exists_sep_approx_for_word h fs (show 0 < (1 : ℝ) / (n + 1 : ℝ) by positivity)).choose

private theorem canonicalSepApprox_spec {l : ℝ} (h : 0 < l) (fs : List (SingleTest l)) (n : ℕ)
    {D : ℕ} (R : Reference D) :
    ‖cavg (fieldWord h R (recRef l R) fs) - cavg (sepFieldWord h R (canonicalSepApprox h fs n))‖ <
      1 / (n + 1 : ℝ) :=
  (exists_sep_approx_for_word h fs (show 0 < (1 : ℝ) / (n + 1 : ℝ) by positivity)).choose_spec R

theorem sepWordNativeVal_cauchy {l : ℝ} (h : 0 < l) (fs : List (SingleTest l)) :
    CauchySeq (fun n => sepWordNativeVal l (canonicalSepApprox h fs n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε)
  refine ⟨N₀, fun m hm n hn => ?_⟩
  let H₀ := (cOriginal h).cfrozen
  have htm := cavg_sepFieldWord_limit h H₀ (canonicalSepApprox h fs m)
  have htn := cavg_sepFieldWord_limit h H₀ (canonicalSepApprox h fs n)
  have hdiff := htm.sub htn
  have hbound : ∀ j, ‖cavg (sepFieldWord h (slot H₀.toFrozen j) (canonicalSepApprox h fs m)) -
      cavg (sepFieldWord h (slot H₀.toFrozen j) (canonicalSepApprox h fs n))‖ ≤
      1 / (m + 1 : ℝ) + 1 / (n + 1 : ℝ) := by
    intro j
    let R := slot H₀.toFrozen j
    have h1 := canonicalSepApprox_spec h fs m R
    have h2 := canonicalSepApprox_spec h fs n R
    calc ‖cavg (sepFieldWord h R (canonicalSepApprox h fs m)) -
          cavg (sepFieldWord h R (canonicalSepApprox h fs n))‖
        = ‖(cavg (sepFieldWord h R (canonicalSepApprox h fs m)) - cavg (fieldWord h R (recRef l R) fs)) +
            (cavg (fieldWord h R (recRef l R) fs) - cavg (sepFieldWord h R (canonicalSepApprox h fs n)))‖ := by
            ring_nf
      _ ≤ ‖cavg (sepFieldWord h R (canonicalSepApprox h fs m)) - cavg (fieldWord h R (recRef l R) fs)‖ +
          ‖cavg (fieldWord h R (recRef l R) fs) - cavg (sepFieldWord h R (canonicalSepApprox h fs n))‖ :=
          norm_add_le _ _
      _ = ‖cavg (fieldWord h R (recRef l R) fs) - cavg (sepFieldWord h R (canonicalSepApprox h fs m))‖ +
          ‖cavg (fieldWord h R (recRef l R) fs) - cavg (sepFieldWord h R (canonicalSepApprox h fs n))‖ := by
          rw [norm_sub_rev]
      _ ≤ 1 / (m + 1 : ℝ) + 1 / (n + 1 : ℝ) := add_le_add h1.le h2.le
  have hlim_le : ‖sepWordNativeVal l (canonicalSepApprox h fs m) -
      sepWordNativeVal l (canonicalSepApprox h fs n)‖ ≤ 1 / (m + 1 : ℝ) + 1 / (n + 1 : ℝ) :=
    le_of_tendsto (hdiff.norm) (.of_forall hbound)
  have hm_lt : 1 / (m + 1 : ℝ) < ε / 2 := by
    have h1 : (2 : ℝ) / ε < (m : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m + 1)]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  have hn_lt : 1 / (n + 1 : ℝ) < ε / 2 := by
    have h1 : (2 : ℝ) / ε < (n : ℝ) + 1 := by
      have : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  rw [dist_eq_norm]
  linarith

/-- Purely native complex word functional on continuous probes `fs : List (SingleTest l)`,
defined as the Cauchy limit of `Pinch.state (canonicalHeatQ l)` on separated polynomial approximants. -/
def nativeContinuousWordMean {l : ℝ} (h : 0 < l) (fs : List (SingleTest l)) : ℂ :=
  (cauchySeq_tendsto_of_complete (sepWordNativeVal_cauchy h fs)).choose

theorem sepWordNativeVal_tendsto_nativeContinuousWordMean {l : ℝ} (h : 0 < l)
    (fs : List (SingleTest l)) :
    Tendsto (fun n => sepWordNativeVal l (canonicalSepApprox h fs n)) atTop
      (𝓝 (nativeContinuousWordMean h fs)) :=
  (cauchySeq_tendsto_of_complete (sepWordNativeVal_cauchy h fs)).choose_spec

/-- Fixed-word complex trace convergence of the reciprocal-kernel reference `recRef` for ANY
`ComplexFrozen` laboratory `H` and ANY list of continuous scalar probes `fs`. -/
theorem cavg_recRef_continuous_limit {N P : ℕ → ℕ} {l : ℝ} {F : ∀ i, Fin 2 → Mat (N i)}
    (h : 0 < l) (H : ComplexFrozen N P (mixed l) F) (fs : List (SingleTest l)) :
    Tendsto (fun j => cavg (fieldWord h (slot H.toFrozen j) (recRef l (slot H.toFrozen j)) fs))
      atTop (𝓝 (nativeContinuousWordMean h fs)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hlim := sepWordNativeVal_tendsto_nativeContinuousWordMean h fs
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, 1 / (n + 1 : ℝ) < ε / 3 ∧
      dist (sepWordNativeVal l (canonicalSepApprox h fs n)) (nativeContinuousWordMean h fs) < ε / 3 := by
    have h1 : ∀ᶠ n : ℕ in atTop, 1 / (n + 1 : ℝ) < ε / 3 :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const (by positivity)
    have h2 : ∀ᶠ n : ℕ in atTop,
        dist (sepWordNativeVal l (canonicalSepApprox h fs n)) (nativeContinuousWordMean h fs) < ε / 3 :=
      Metric.tendsto_nhds.mp hlim (ε / 3) (by positivity)
    exact (h1.and h2).exists
  have hsep := Metric.tendsto_nhds.mp
    (cavg_sepFieldWord_limit h H (canonicalSepApprox h fs n)) (ε / 3) (by positivity)
  filter_upwards [hsep] with j hj
  let R := slot H.toFrozen j
  have happrox := canonicalSepApprox_spec h fs n R
  rw [← dist_eq_norm] at happrox
  have ht1 := dist_triangle (cavg (fieldWord h R (recRef l R) fs))
    (cavg (sepFieldWord h R (canonicalSepApprox h fs n))) (nativeContinuousWordMean h fs)
  have ht2 := dist_triangle (cavg (sepFieldWord h R (canonicalSepApprox h fs n)))
    (sepWordNativeVal l (canonicalSepApprox h fs n)) (nativeContinuousWordMean h fs)
  linarith

/-- Exact degree-2 native value: `nativeContinuousWordMean h [f, g] = (∫ f dμ) * (∫ g dμ)`. -/
theorem nativeContinuousWordMean_pair {l : ℝ} (h : 0 < l) (f g : SingleTest l) :
    nativeContinuousWordMean h [f, g] =
      (((∫ x, f x ∂bohrRawQProbabilityMeasure l) *
        (∫ y, g y ∂bohrRawQProbabilityMeasure l) : ℝ) : ℂ) := by
  let H₀ := (cOriginal h).cfrozen
  have h1 := cavg_recRef_continuous_limit h H₀ [f, g]
  -- Define `u(x, y) = f(x) * g(y) / bohrMehlerKernel l x y`
  have hu_cont : Continuous (fun p : Cell l × Cell l =>
      f p.1 * g p.2 * (bohrMehlerKernel l p.1.val p.2.val)⁻¹) := by
    refine ((f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)).mul ?_
    exact (SourceLimit.K_continuous h).inv₀ fun p =>
      (bohr_mehler_kernel_pos h (cell_unit h p.1) (cell_unit h p.2)).ne'
  let u : SquareTest l := ⟨fun p => f p.1 * g p.2 * (bohrMehlerKernel l p.1.val p.2.val)⁻¹, hu_cont⟩
  have havgK (x : Cell l) : averageK h u x = f x * ∫ y, g y ∂bohrRawQProbabilityMeasure l := by
    unfold averageK
    dsimp only [ContinuousMap.coe_mk, u]
    have heq (y : Cell l) : bohrMehlerKernel l x.val y.val *
        (f x * g y * (bohrMehlerKernel l x.val y.val)⁻¹) = f x * g y := by
      have hk := (bohr_mehler_kernel_pos h (cell_unit h x) (cell_unit h y)).ne'
      field_simp [hk]
    simp_rw [heq, integral_const_mul]
  -- Compute `cavg (fieldWord h R (recRef l R) [f, g])` explicitly in terms of `offResidual h R u`!
  have hword_eq (j : ℕ) :
      cavg (fieldWord h (slot H₀.toFrozen j) (recRef l (slot H₀.toFrozen j)) [f, g]) =
        (((Pinch.empirical h (slot H₀.toFrozen j) (averageK h u) +
          ((Quenched.dim ((cOriginal h).N j) : ℝ)⁻¹ *
            ∑ i, offResidual h (slot H₀.toFrozen j) u i)) : ℝ) : ℂ) := by
    let R := slot H₀.toFrozen j
    let D := Quenched.dim ((cOriginal h).N j)
    have hD_pos : 0 < D := by simp [D]
    have hword : fieldWord h R (recRef l R) [f, g] =
        (Matrix.diagonal (fun i => (f (Sslot h R i) : ℂ)) * recRef l R) *
        (Matrix.diagonal (fun i => (g (Sslot h R i) : ℂ)) * recRef l R) := by
      simp [fieldWord]
    have htr : (fieldWord h R (recRef l R) [f, g]).trace =
        ((∑ i : Fin D, SourceLimit.weighted (removed l R) (fun k => squareGrid h u (oldLevel l R.r) (i, k)) i : ℝ) : ℂ) := by
      rw [hword, Matrix.trace, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, SourceLimit.weighted, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hd1 : (Matrix.diagonal (fun a => (f (Sslot h R a) : ℂ)) * recRef l R) i k =
          (f (Sslot h R i) : ℂ) * recRef l R i k := by
        rw [Matrix.diagonal_mul]
      have hd2 : (Matrix.diagonal (fun a => (g (Sslot h R a) : ℂ)) * recRef l R) k i =
          (g (Sslot h R k) : ℂ) * recRef l R k i := by
        rw [Matrix.diagonal_mul]
      have hherm := congrArg (fun M : Coupling D => M k i) (recRef_isHermitian h R)
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at hherm
      have hprod : recRef l R i k * recRef l R k i = ((‖recRef l R k i‖ ^ 2 : ℝ) : ℂ) := by
        have hc : recRef l R k i * starRingEnd ℂ (recRef l R k i) =
            ((‖recRef l R k i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hsym : starRingEnd ℂ (recRef l R k i) = recRef l R i k := by
          have := congrArg (starRingEnd ℂ) hherm
          simpa using this.symm
        rw [mul_comm, ← hsym, hc]
      have hnorm : ‖recRef l R k i‖ ^ 2 =
          ‖removed l R k i‖ ^ 2 * (bohrMehlerKernel l (oldLevel l R.r i) (oldLevel l R.r k))⁻¹ := by
        rw [recRef_entry h R k i, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          recKernel, inv_pow, Real.sq_sqrt (bohr_mehler_kernel_pos h (reference_unit h R.r k)
            (reference_unit h R.r i)).le, bohrMehlerKernel_symm, mul_comm]
      have hsq : squareGrid h u (oldLevel l R.r) (i, k) =
          f (Sslot h R i) * g (Sslot h R k) *
            (bohrMehlerKernel l (oldLevel l R.r i) (oldLevel l R.r k))⁻¹ := by
        simp only [squareGrid, u, ContinuousMap.coe_mk, Sslot]
        rw [point_eq h (reference_unit h R.r), point_eq h (reference_unit h R.r)]
      calc (Matrix.diagonal (fun a => (f (Sslot h R a) : ℂ)) * recRef l R) i k *
            (Matrix.diagonal (fun a => (g (Sslot h R a) : ℂ)) * recRef l R) k i
          = (f (Sslot h R i) : ℂ) * recRef l R i k * ((g (Sslot h R k) : ℂ) * recRef l R k i) := by
            rw [hd1, hd2]
        _ = (f (Sslot h R i) : ℂ) * (g (Sslot h R k) : ℂ) * (recRef l R i k * recRef l R k i) := by ring
        _ = (f (Sslot h R i) : ℂ) * (g (Sslot h R k) : ℂ) * ((‖recRef l R k i‖ ^ 2 : ℝ) : ℂ) := by rw [hprod]
        _ = ((‖removed l R k i‖ ^ 2 * squareGrid h u (oldLevel l R.r) (i, k) : ℝ) : ℂ) := by
            rw [hnorm, hsq]; push_cast; ring
    rw [cavg, htr, div_eq_inv_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    unfold Pinch.empirical offResidual SourceLimit.residual
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change SourceLimit.weighted (removed l R) (fun k => squareGrid h u (oldLevel l R.r) (i, k)) i =
      averageK h u (Sslot h R i) +
        (SourceLimit.weighted (removed l R) (fun k => squareGrid h u (oldLevel l R.r) (i, k)) i -
          averageK h u (Sslot h R i))
    ring
  have h2_emp : Tendsto (fun j => Pinch.empirical h (slot H₀.toFrozen j) (averageK h u)) atTop
      (𝓝 ((∫ x, f x ∂bohrRawQProbabilityMeasure l) * (∫ y, g y ∂bohrRawQProbabilityMeasure l))) := by
    have hlaw := Pinch.old_law h H₀.toFrozen (averageK h u)
    have hval : (∫ x, averageK h u x ∂bohrRawQProbabilityMeasure l) =
        (∫ x, f x ∂bohrRawQProbabilityMeasure l) * (∫ y, g y ∂bohrRawQProbabilityMeasure l) := by
      simp_rw [havgK, integral_mul_const]
    simpa only [hval] using hlaw
  have h2_res : Tendsto (fun j =>
      (Quenched.dim ((cOriginal h).N j) : ℝ)⁻¹ * ∑ i, offResidual h (slot H₀.toFrozen j) u i)
      atTop (𝓝 0) := by
    have hdel := Pinch.deleted h H₀.toFrozen u
    have hsq := hdel.sqrt
    rw [Real.sqrt_zero] at hsq
    refine squeeze_zero_norm (fun j => ?_) hsq
    let D := Quenched.dim ((cOriginal h).N j)
    let v := offResidual h (slot H₀.toFrozen j) u
    have hD_pos : (0 : ℝ) < D := by simp [D]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hD_pos.le)]
    have hcs : |∑ i : Fin D, v i| ^ 2 ≤ (D : ℝ) * ∑ i : Fin D, v i ^ 2 := by
      have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin D)) (fun _ => (1 : ℝ)) (fun i => |v i|)
      have h2 : |∑ i : Fin D, v i| ≤ ∑ i : Fin D, 1 * |v i| := by
        simpa using Finset.abs_sum_le_sum_abs v Finset.univ
      have h3 := pow_le_pow_left₀ (abs_nonneg _) (h2.trans h1) 2
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h3
      simpa using h3
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, inv_pow]
    unfold squaredAverage
    calc ((D : ℝ) ^ 2)⁻¹ * |∑ i : Fin D, v i| ^ 2
        ≤ ((D : ℝ) ^ 2)⁻¹ * ((D : ℝ) * ∑ i : Fin D, v i ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = (D : ℝ)⁻¹ * ∑ i : Fin D, v i ^ 2 := by field_simp [hD_pos.ne']
  have h2 : Tendsto (fun j =>
      cavg (fieldWord h (slot H₀.toFrozen j) (recRef l (slot H₀.toFrozen j)) [f, g])) atTop
      (𝓝 (((∫ x, f x ∂bohrRawQProbabilityMeasure l) *
        (∫ y, g y ∂bohrRawQProbabilityMeasure l) : ℝ) : ℂ)) := by
    have hadd := h2_emp.add h2_res
    rw [add_zero] at hadd
    have hc := (Complex.continuous_ofReal.tendsto _).comp hadd
    exact hc.congr fun j => (hword_eq j).symm
  exact tendsto_nhds_unique h1 h2

end ReciprocalNormalization

/-! ### Section 4: Coarse quantile cells, native coarse moments, and exact block calibration -/

section CoarseCalibration

/-- Equal-mass coarse quantile endpoints `q_m = quantile h (m / J₀)` for `0 ≤ m ≤ J₀`. -/
def coarseEndpoint {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : ℕ) (hm : m ≤ J₀) : ℝ :=
  quantile h (p := (m : ℝ) / (J₀ : ℝ)) (by
    have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
    exact ⟨by positivity, (div_le_one hJ₀p).mpr (by exact_mod_cast hm)⟩)

theorem coarseEndpoint_mem {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : ℕ) (hm : m ≤ J₀) :
    coarseEndpoint h hJ₀ m hm ∈ Icc (-bohrRawRadius l) (bohrRawRadius l) :=
  abs_le.mp (quantile_spec h (p := (m : ℝ) / (J₀ : ℝ)) _).1

theorem coarseEndpoint_cumulative {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (m : ℕ) (hm : m ≤ J₀) :
    cumulative l (coarseEndpoint h hJ₀ m hm) = (m : ℝ) / (J₀ : ℝ) :=
  (quantile_spec h (p := (m : ℝ) / (J₀ : ℝ)) _).2

theorem coarseEndpoint_zero {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) :
    coarseEndpoint h hJ₀ 0 (Nat.zero_le J₀) = -bohrRawRadius l := by
  obtain ⟨_, hmono, hlo, _⟩ := cumulative_geometry h
  have ha : 0 < bohrRawRadius l := (bohr_raw_radius_lt_wall h).1
  have h1 : cumulative l (coarseEndpoint h hJ₀ 0 (Nat.zero_le J₀)) = cumulative l (-bohrRawRadius l) := by
    rw [coarseEndpoint_cumulative, hlo]; simp
  exact hmono.injOn (coarseEndpoint_mem h hJ₀ 0 (Nat.zero_le J₀)) ⟨le_rfl, by linarith⟩ h1

theorem coarseEndpoint_top {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) :
    coarseEndpoint h hJ₀ J₀ le_rfl = bohrRawRadius l := by
  obtain ⟨_, hmono, _, hhi⟩ := cumulative_geometry h
  have ha : 0 < bohrRawRadius l := (bohr_raw_radius_lt_wall h).1
  have hJ₀p : (J₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hJ₀).ne'
  have h1 : cumulative l (coarseEndpoint h hJ₀ J₀ le_rfl) = cumulative l (bohrRawRadius l) := by
    rw [coarseEndpoint_cumulative, hhi, div_self hJ₀p]
  exact hmono.injOn (coarseEndpoint_mem h hJ₀ J₀ le_rfl) ⟨by linarith, le_rfl⟩ h1

theorem coarseEndpoint_strictMono {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ J₀) (hm₂ : m₂ ≤ J₀) (hlt : m₁ < m₂) :
    coarseEndpoint h hJ₀ m₁ hm₁ < coarseEndpoint h hJ₀ m₂ hm₂ := by
  obtain ⟨_, hmono, _, _⟩ := cumulative_geometry h
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  by_contra hge
  push_neg at hge
  have hcum := hmono.monotoneOn (coarseEndpoint_mem h hJ₀ m₂ hm₂) (coarseEndpoint_mem h hJ₀ m₁ hm₁) hge
  rw [coarseEndpoint_cumulative, coarseEndpoint_cumulative] at hcum
  have hltR : (m₁ : ℝ) / (J₀ : ℝ) < (m₂ : ℝ) / (J₀ : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hlt) hJ₀p
  linarith

/-- Monotonicity of `cumulative l` on all of `ℝ` (since `bohrRawQDensity l ≥ 0`). -/
theorem cumulative_monotone {l : ℝ} (h : 0 < l) : Monotone (cumulative l) := by
  intro x y hxy
  unfold cumulative
  have hcont : Continuous (bohrRawQDensity l) := by
    unfold bohrRawQDensity
    exact ((bohr_raw_q_profile_smooth h).continuous.mul
      (Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2)))).div_const _
  have hi := hcont.intervalIntegrable (μ := volume)
  rw [← sub_nonneg, intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
  exact intervalIntegral.integral_nonneg hxy fun z _ => by
    by_cases hz : |z| < bohrRawRadius l
    · exact ((bohr_raw_q_density_support h).1.mpr hz).le
    · rw [(bohr_raw_q_density_support h).2 (le_of_not_gt hz)]

/-- Exact equivalence between old-cell membership and classical quantile interval `(q_α, q_{α+1}]`. -/
theorem oldCell_iff_quant {l : ℝ} (h : 0 < l) {D J₀ : ℕ} (hJ₀ : 0 < J₀) (hJ₀D : J₀ ∣ D)
    (α : Fin J₀) (p : Fin D) :
    ((coarseEquiv hJ₀D).symm p).1 = α ↔
      coarseEndpoint h hJ₀ α.val α.isLt.le < quant h D p ∧
      quant h D p ≤ coarseEndpoint h hJ₀ (α.val + 1) α.isLt := by
  have hDpos : 0 < D := Nat.zero_lt_of_lt p.isLt
  have hn₀ : 0 < D / J₀ := Nat.div_pos (Nat.le_of_dvd hDpos hJ₀D) hJ₀
  have hD_eq : J₀ * (D / J₀) = D := Nat.mul_div_cancel' hJ₀D
  have hcoord : ((coarseEquiv hJ₀D).symm p).1.val = p.val / (D / J₀) := by
    have hmul := Nat.div_add_mod p.val (D / J₀)
    have hq_lt : p.val / (D / J₀) < J₀ := by
      rw [Nat.div_lt_iff_lt_mul hn₀, hD_eq]; exact p.isLt
    let pair : Fin J₀ × Fin (D / J₀) :=
      (⟨p.val / (D / J₀), hq_lt⟩, ⟨p.val % (D / J₀), Nat.mod_lt _ hn₀⟩)
    have hp_eq : coarseEquiv hJ₀D pair = p := by
      apply Fin.ext
      simp only [coarseEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv,
        Equiv.coe_fn_mk, pair]
      rw [add_comm]
      exact hmul
    have hsymm : (coarseEquiv hJ₀D).symm p = pair := (coarseEquiv hJ₀D).symm_apply_eq.mpr hp_eq.symm
    rw [hsymm]
  have hdiv_iff : p.val / (D / J₀) = α.val ↔
      α.val * (D / J₀) ≤ p.val ∧ p.val < (α.val + 1) * (D / J₀) := by
    constructor
    · intro heq
      have h1 := Nat.div_add_mod p.val (D / J₀)
      have h2 := Nat.mod_lt p.val hn₀
      rw [heq, mul_comm (D / J₀)] at h1
      exact ⟨by rw [← h1]; exact Nat.le_add_right _ _,
        by rw [← h1, Nat.add_mul, one_mul]; exact Nat.add_lt_add_left h2 _⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hn₀).mpr (by
          simpa [Nat.succ_eq_add_one, mul_comm] using h2)))
        ((Nat.le_div_iff_mul_le hn₀).mpr h1)
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hJ₀posR : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hDR : (D : ℝ) = (J₀ : ℝ) * ((D / J₀ : ℕ) : ℝ) := by exact_mod_cast hD_eq.symm
  obtain ⟨_, hmono, _, _⟩ := cumulative_geometry h
  have hqp_mem : quant h D p ∈ Icc (-bohrRawRadius l) (bohrRawRadius l) :=
    abs_le.mp (raw_locations h p).1
  have hqp_cum : cumulative l (quant h D p) = ((p.val : ℝ) + 1) / (D : ℝ) := (raw_locations h p).2.1
  have hlt_iff : coarseEndpoint h hJ₀ α.val α.isLt.le < quant h D p ↔ α.val * (D / J₀) ≤ p.val := by
    have hc1 := coarseEndpoint_cumulative h hJ₀ α.val α.isLt.le
    have hcm1 := coarseEndpoint_mem h hJ₀ α.val α.isLt.le
    constructor
    · intro hlt
      have hcum := hmono hcm1 hqp_mem hlt
      rw [hc1, hqp_cum, hDR] at hcum
      have h1 : (α.val : ℝ) * ((D / J₀ : ℕ) : ℝ) < (p.val : ℝ) + 1 := by
        rw [div_lt_div_iff₀ hJ₀posR (by positivity)] at hcum
        nlinarith
      have h2 : α.val * (D / J₀) < p.val + 1 := by exact_mod_cast h1
      omega
    · intro hle
      by_contra hge
      push_neg at hge
      have hcum := hmono.monotoneOn hqp_mem hcm1 hge
      rw [hc1, hqp_cum, hDR] at hcum
      rw [div_le_div_iff₀ (by positivity) hJ₀posR] at hcum
      have h1 : ((α.val * (D / J₀) : ℕ) : ℝ) ≤ (p.val : ℝ) := by exact_mod_cast hle
      push_cast at h1
      nlinarith
  have hle_iff : quant h D p ≤ coarseEndpoint h hJ₀ (α.val + 1) α.isLt ↔ p.val < (α.val + 1) * (D / J₀) := by
    have hc2 := coarseEndpoint_cumulative h hJ₀ (α.val + 1) α.isLt
    have hcm2 := coarseEndpoint_mem h hJ₀ (α.val + 1) α.isLt
    constructor
    · intro hle
      have hcum := hmono.monotoneOn hqp_mem hcm2 hle
      rw [hc2, hqp_cum, hDR] at hcum
      rw [div_le_div_iff₀ (by positivity) hJ₀posR] at hcum
      push_cast at hcum
      have h1 : (p.val : ℝ) + 1 ≤ ((α.val : ℝ) + 1) * ((D / J₀ : ℕ) : ℝ) := by nlinarith
      have h2 : p.val + 1 ≤ (α.val + 1) * (D / J₀) := by exact_mod_cast h1
      omega
    · intro hlt
      by_contra hgt
      push_neg at hgt
      have hcum := hmono hcm2 hqp_mem hgt
      rw [hc2, hqp_cum, hDR] at hcum
      rw [div_lt_div_iff₀ hJ₀posR (by positivity)] at hcum
      push_cast at hcum
      have h1 : (p.val : ℝ) + 1 ≤ (((α.val + 1) * (D / J₀) : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at h1
      nlinarith
  rw [Fin.ext_iff, hcoord, hdiv_iff, hlt_iff, hle_iff]

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem clamp01_continuous : Continuous clamp01 := by
  unfold clamp01; fun_prop

private theorem clamp01_mem (t : ℝ) : 0 ≤ clamp01 t ∧ clamp01 t ≤ 1 := by
  unfold clamp01
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- Continuous trapezoidal bump approximating the coarse cell indicator `1_{(q_α, q_{α+1}]}`
with transition half-width `δ > 0`. -/
def coarseBump {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) (δ : ℝ) : SingleTest l where
  toFun x :=
    let a := coarseEndpoint h hJ₀ α.val α.isLt.le
    let b := coarseEndpoint h hJ₀ (α.val + 1) α.isLt
    let leftRamp := if α.val = 0 then (1 : ℝ) else clamp01 ((x.val - (a - δ)) / (2 * δ))
    let rightRamp := if α.val + 1 = J₀ then (1 : ℝ) else clamp01 (((b + δ) - x.val) / (2 * δ))
    min leftRamp rightRamp
  continuous_toFun := by
    dsimp only
    apply Continuous.min
    · split_ifs
      · exact continuous_const
      · exact clamp01_continuous.comp (((continuous_subtype_val.sub continuous_const).div_const _))
    · split_ifs
      · exact continuous_const
      · exact clamp01_continuous.comp (((continuous_const.sub continuous_subtype_val).div_const _))

theorem coarseBump_bounds {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) (δ : ℝ)
    (x : Cell l) : 0 ≤ coarseBump h hJ₀ α δ x ∧ coarseBump h hJ₀ α δ x ≤ 1 := by
  unfold coarseBump
  dsimp only [ContinuousMap.coe_mk]
  constructor
  · apply le_min
    · split_ifs; exact zero_le_one; exact (clamp01_mem _).1
    · split_ifs; exact zero_le_one; exact (clamp01_mem _).1
  · refine (min_le_left _ _).trans ?_
    split_ifs; exact le_rfl; exact (clamp01_mem _).2

theorem coarseBump_norm_le_one {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) (δ : ℝ) :
    ‖coarseBump h hJ₀ α δ‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (coarseBump_bounds h hJ₀ α δ x).1]
  exact (coarseBump_bounds h hJ₀ α δ x).2

theorem coarseBump_eq_one_inside {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀)
    {δ : ℝ} (hδ : 0 < δ) {x : Cell l}
    (hleft : α.val = 0 ∨ coarseEndpoint h hJ₀ α.val α.isLt.le + δ ≤ x.val)
    (hright : α.val + 1 = J₀ ∨ x.val ≤ coarseEndpoint h hJ₀ (α.val + 1) α.isLt - δ) :
    coarseBump h hJ₀ α δ x = 1 := by
  unfold coarseBump
  dsimp only [ContinuousMap.coe_mk]
  have hl : (if α.val = 0 then (1 : ℝ) else
      clamp01 ((x.val - (coarseEndpoint h hJ₀ α.val α.isLt.le - δ)) / (2 * δ))) = 1 := by
    split_ifs with h0
    · rfl
    · have hge : coarseEndpoint h hJ₀ α.val α.isLt.le + δ ≤ x.val := hleft.resolve_left h0
      have h1 : 1 ≤ (x.val - (coarseEndpoint h hJ₀ α.val α.isLt.le - δ)) / (2 * δ) := by
        rw [one_le_div (by positivity)]; linarith
      unfold clamp01
      rw [min_eq_left h1, max_eq_right zero_le_one]
  have hr : (if α.val + 1 = J₀ then (1 : ℝ) else
      clamp01 (((coarseEndpoint h hJ₀ (α.val + 1) α.isLt + δ) - x.val) / (2 * δ))) = 1 := by
    split_ifs with h1
    · rfl
    · have hle : x.val ≤ coarseEndpoint h hJ₀ (α.val + 1) α.isLt - δ := hright.resolve_left h1
      have h2 : 1 ≤ ((coarseEndpoint h hJ₀ (α.val + 1) α.isLt + δ) - x.val) / (2 * δ) := by
        rw [one_le_div (by positivity)]; linarith
      unfold clamp01
      rw [min_eq_left h2, max_eq_right zero_le_one]
  rw [hl, hr, min_self]

theorem coarseBump_eq_zero_left {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀)
    {δ : ℝ} (hδ : 0 < δ) {x : Cell l} (h0 : α.val ≠ 0)
    (hx : x.val ≤ coarseEndpoint h hJ₀ α.val α.isLt.le - δ) :
    coarseBump h hJ₀ α δ x = 0 := by
  unfold coarseBump
  dsimp only [ContinuousMap.coe_mk]
  have hl : (if α.val = 0 then (1 : ℝ) else
      clamp01 ((x.val - (coarseEndpoint h hJ₀ α.val α.isLt.le - δ)) / (2 * δ))) = 0 := by
    rw [if_neg h0]
    have hle : (x.val - (coarseEndpoint h hJ₀ α.val α.isLt.le - δ)) / (2 * δ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    unfold clamp01
    rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  rw [hl, min_eq_left]
  split_ifs; exact zero_le_one; exact (clamp01_mem _).1

theorem coarseBump_eq_zero_right {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀)
    {δ : ℝ} (hδ : 0 < δ) {x : Cell l} (h1 : α.val + 1 ≠ J₀)
    (hx : coarseEndpoint h hJ₀ (α.val + 1) α.isLt + δ ≤ x.val) :
    coarseBump h hJ₀ α δ x = 0 := by
  unfold coarseBump
  dsimp only [ContinuousMap.coe_mk]
  have hr : (if α.val + 1 = J₀ then (1 : ℝ) else
      clamp01 (((coarseEndpoint h hJ₀ (α.val + 1) α.isLt + δ) - x.val) / (2 * δ))) = 0 := by
    rw [if_neg h1]
    have hle : ((coarseEndpoint h hJ₀ (α.val + 1) α.isLt + δ) - x.val) / (2 * δ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    unfold clamp01
    rw [min_eq_right (hle.trans zero_le_one), max_eq_left hle]
  rw [hr, min_eq_right]
  split_ifs; exact zero_le_one; exact (clamp01_mem _).1

/-- Counting bound for classical quantiles lying in a narrow band `[c - r, c + r]`. -/
theorem card_quant_in_band_le {l : ℝ} (h : 0 < l) {D : ℕ} (hD : 0 < D) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ((Finset.univ.filter fun p : Fin D => |quant h D p - c| ≤ r).card : ℝ) ≤
      (D : ℝ) * (cumulative l (c + r) - cumulative l (c - r)) + 1 := by
  let S := Finset.univ.filter fun p : Fin D => |quant h D p - c| ≤ r
  by_cases hne : S.Nonempty
  · let pmin := S.min' hne
    let pmax := S.max' hne
    have hmin_mem : pmin ∈ S := Finset.min'_mem S hne
    have hmax_mem : pmax ∈ S := Finset.max'_mem S hne
    have hcard_le : S.card ≤ pmax.val - pmin.val + 1 := by
      have hsub : S ⊆ Finset.univ.filter fun p : Fin D => pmin.val ≤ p.val ∧ p.val ≤ pmax.val := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Finset.min'_le S p hp, Finset.le_max' S p hp⟩
      have hle := Finset.card_le_card hsub
      have hbij : (Finset.univ.filter fun p : Fin D => pmin.val ≤ p.val ∧ p.val ≤ pmax.val).card ≤
          pmax.val - pmin.val + 1 := by
        have himg : (Finset.univ.filter fun p : Fin D => pmin.val ≤ p.val ∧ p.val ≤ pmax.val) ⊆
            (Finset.Icc pmin.val pmax.val).attach.image fun k =>
              ⟨k.1, lt_of_le_of_lt (Finset.mem_Icc.mp k.2).2 pmax.isLt⟩ := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          exact ⟨p.val, Finset.mem_Icc.mpr hp, Fin.ext rfl⟩
        calc _ ≤ ((Finset.Icc pmin.val pmax.val).attach.image _).card := Finset.card_le_card himg
          _ ≤ (Finset.Icc pmin.val pmax.val).attach.card := Finset.card_image_le
          _ = (Finset.Icc pmin.val pmax.val).card := Finset.card_attach
          _ = pmax.val + 1 - pmin.val := Nat.card_Icc pmin.val pmax.val
          _ = pmax.val - pmin.val + 1 := by
              have hle' : pmin.val ≤ pmax.val := Finset.min'_le S pmax hmax_mem
              omega
      exact hle.trans hbij
    have hmin_ge : c - r ≤ quant h D pmin := by
      have := (Finset.mem_filter.mp hmin_mem).2; linarith [(abs_le.mp this).1]
    have hmax_le : quant h D pmax ≤ c + r := by
      have := (Finset.mem_filter.mp hmax_mem).2; linarith [(abs_le.mp this).2]
    have hcum_lo : cumulative l (c - r) ≤ ((pmin.val : ℝ) + 1) / (D : ℝ) := by
      rw [← (raw_locations h pmin).2.1]
      exact cumulative_monotone h hmin_ge
    have hcum_hi : ((pmax.val : ℝ) + 1) / (D : ℝ) ≤ cumulative l (c + r) := by
      rw [← (raw_locations h pmax).2.1]
      exact cumulative_monotone h hmax_le
    have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hdiff : (pmax.val : ℝ) - (pmin.val : ℝ) ≤ (D : ℝ) * (cumulative l (c + r) - cumulative l (c - r)) := by
      have h1 : ((pmax.val : ℝ) + 1) / (D : ℝ) - ((pmin.val : ℝ) + 1) / (D : ℝ) ≤
          cumulative l (c + r) - cumulative l (c - r) := by linarith
      have h2 : ((pmax.val : ℝ) + 1) / (D : ℝ) - ((pmin.val : ℝ) + 1) / (D : ℝ) =
          ((pmax.val : ℝ) - (pmin.val : ℝ)) / (D : ℝ) := by ring
      rw [h2, div_le_iff₀ hDposR] at h1
      linarith
    have hle' : pmin.val ≤ pmax.val := Finset.min'_le S pmax hmax_mem
    have hcardR : (S.card : ℝ) ≤ (pmax.val : ℝ) - (pmin.val : ℝ) + 1 := by
      have h1 : (S.card : ℝ) ≤ ((pmax.val - pmin.val + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
      have h2 : ((pmax.val - pmin.val + 1 : ℕ) : ℝ) = (pmax.val : ℝ) - (pmin.val : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hle', Nat.cast_one]
      linarith
    linarith
  · change (S.card : ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    have hdiff_nn : 0 ≤ cumulative l (c + r) - cumulative l (c - r) :=
      sub_nonneg.mpr (cumulative_monotone h (by linarith))
    positivity

/-- Modulus of continuity of `cumulative l` around all `J₀ + 1` coarse quantile endpoints. -/
def coarseBandMass {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) (r : ℝ) : ℝ :=
  (cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le + r) -
   cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le - r)) +
  (cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt + r) -
   cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt - r))

theorem coarseBandMass_nonneg {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ coarseBandMass h hJ₀ α r := by
  unfold coarseBandMass
  exact add_nonneg (sub_nonneg.mpr (cumulative_monotone h (by linarith)))
    (sub_nonneg.mpr (cumulative_monotone h (by linarith)))

theorem coarseBandMass_tendsto_zero {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α : Fin J₀) :
    Tendsto (fun r => coarseBandMass h hJ₀ α r) (𝓝 0) (𝓝 0) := by
  have hc := (cumulative_geometry h).1
  have h1 : Tendsto (fun r : ℝ => cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le + r) -
      cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le - r)) (𝓝 0) (𝓝 0) := by
    have ha : Tendsto (fun r : ℝ => cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le + r)) (𝓝 0)
        (𝓝 (cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le + 0))) :=
      (hc.tendsto _).comp (tendsto_const_nhds.add tendsto_id)
    have hb : Tendsto (fun r : ℝ => cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le - r)) (𝓝 0)
        (𝓝 (cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le - 0))) :=
      (hc.tendsto _).comp (tendsto_const_nhds.sub tendsto_id)
    simpa using ha.sub hb
  have h2 : Tendsto (fun r : ℝ => cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt + r) -
      cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt - r)) (𝓝 0) (𝓝 0) := by
    have ha : Tendsto (fun r : ℝ => cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt + r)) (𝓝 0)
        (𝓝 (cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt + 0))) :=
      (hc.tendsto _).comp (tendsto_const_nhds.add tendsto_id)
    have hb : Tendsto (fun r : ℝ => cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt - r)) (𝓝 0)
        (𝓝 (cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt - 0))) :=
      (hc.tendsto _).comp (tendsto_const_nhds.sub tendsto_id)
    simpa using ha.sub hb
  simpa [coarseBandMass] using h1.add h2

/-- Normalized HS bound between the discrete coarse projector `oldBlockProj hJ₀D α` and the
continuous bump `diag(coarseBump h hJ₀ α δ (Sslot))` whenever `‖oldLevel - quant‖ ≤ δ / 2`. -/
theorem squaredHS_oldBlockProj_sub_bump_le {l : ℝ} (h : 0 < l) {D J₀ : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ₀D : J₀ ∣ D) (R : Reference D)
    (α : Fin J₀) {δ : ℝ} (hδ : 0 < δ)
    (halign : ‖oldLevel l R.r - quant h D‖ ≤ δ / 2) :
    squaredHS (oldBlockProj hJ₀D α -
        Matrix.diagonal (fun i => (coarseBump h hJ₀ α δ (Sslot h R i) : ℂ))) ≤
      coarseBandMass h hJ₀ α (2 * δ) + 2 / (D : ℝ) := by
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hslot (p : Fin D) : (Sslot h R p).val = oldLevel l R.r p := by
    rw [Sslot, point_eq h (reference_unit h R.r)]
  have hdist (p : Fin D) : |oldLevel l R.r p - quant h D p| ≤ δ / 2 := by
    have h1 := norm_le_pi_norm (oldLevel l R.r - quant h D) p
    simpa [Pi.sub_apply, Real.norm_eq_abs] using h1.trans halign
  let S₁ := Finset.univ.filter fun p : Fin D => |quant h D p - coarseEndpoint h hJ₀ α.val α.isLt.le| ≤ 2 * δ
  let S₂ := Finset.univ.filter fun p : Fin D => |quant h D p - coarseEndpoint h hJ₀ (α.val + 1) α.isLt| ≤ 2 * δ
  have hdiag_le : ∀ p : Fin D,
      ‖(oldBlockProj hJ₀D α -
        Matrix.diagonal (fun i => (coarseBump h hJ₀ α δ (Sslot h R i) : ℂ))) p p‖ ^ 2 ≤
      if p ∈ S₁ ∪ S₂ then (1 : ℝ) else 0 := by
    intro p
    simp only [Matrix.sub_apply, oldBlockProj, Matrix.diagonal_apply_eq]
    by_cases hmem : p ∈ S₁ ∪ S₂
    · rw [if_pos hmem]
      have hbd := coarseBump_bounds h hJ₀ α δ (Sslot h R p)
      split_ifs
      · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have habs : |1 - coarseBump h hJ₀ α δ (Sslot h R p)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [sq_abs (1 - coarseBump h hJ₀ α δ (Sslot h R p))]
      · rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbd.1]
        nlinarith
    · rw [if_neg hmem]
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_le] at hmem
      obtain ⟨hfar1, hfar2⟩ := hmem
      have hd := hdist p
      have hdp : |oldLevel l R.r p - quant h D p| ≤ δ / 2 := hd
      split_ifs with hcell
      · have hq := (oldCell_iff_quant h hJ₀ hJ₀D α p).mp hcell
        have hl : α.val = 0 ∨ coarseEndpoint h hJ₀ α.val α.isLt.le + δ ≤ (Sslot h R p).val := by
          right
          rw [hslot]
          have h1 : coarseEndpoint h hJ₀ α.val α.isLt.le + 2 * δ < quant h D p := by
            rw [abs_of_pos (sub_pos.mpr hq.1)] at hfar1; linarith
          linarith [(abs_le.mp hdp).1]
        have hr : α.val + 1 = J₀ ∨ (Sslot h R p).val ≤ coarseEndpoint h hJ₀ (α.val + 1) α.isLt - δ := by
          right
          rw [hslot]
          have h2 : quant h D p < coarseEndpoint h hJ₀ (α.val + 1) α.isLt - 2 * δ := by
            have hne : quant h D p - coarseEndpoint h hJ₀ (α.val + 1) α.isLt ≤ 0 := by linarith [hq.2]
            rw [abs_of_nonpos hne] at hfar2; linarith
          linarith [(abs_le.mp hdp).2]
        rw [coarseBump_eq_one_inside h hJ₀ α hδ hl hr]; simp
      · have hnq := mt (oldCell_iff_quant h hJ₀ hJ₀D α p).mpr hcell
        rw [not_and_or] at hnq
        rcases hnq with hle | hgt
        · push_neg at hle
          have h0 : α.val ≠ 0 := by
            intro hzero
            have ha0 : coarseEndpoint h hJ₀ α.val α.isLt.le = -bohrRawRadius l := by
              have : coarseEndpoint h hJ₀ α.val α.isLt.le = coarseEndpoint h hJ₀ 0 (Nat.zero_le J₀) := by
                congr 1
              rw [this, coarseEndpoint_zero h hJ₀]
            have hq_mem : -bohrRawRadius l ≤ quant h D p := (abs_le.mp (raw_locations h p).1).1
            have hq_eq : quant h D p = -bohrRawRadius l := le_antisymm (ha0 ▸ hle) hq_mem
            rw [ha0, hq_eq, sub_self, abs_zero] at hfar1
            linarith
          have hx : (Sslot h R p).val ≤ coarseEndpoint h hJ₀ α.val α.isLt.le - δ := by
            rw [hslot]
            have h1 : quant h D p < coarseEndpoint h hJ₀ α.val α.isLt.le - 2 * δ := by
              rw [abs_of_nonpos (by linarith)] at hfar1; linarith
            linarith [(abs_le.mp hdp).2]
          rw [coarseBump_eq_zero_left h hJ₀ α hδ h0 hx]; simp
        · push_neg at hgt
          have h1 : α.val + 1 ≠ J₀ := by
            intro htop
            have hb0 : coarseEndpoint h hJ₀ (α.val + 1) α.isLt = bohrRawRadius l := by
              have : coarseEndpoint h hJ₀ (α.val + 1) α.isLt = coarseEndpoint h hJ₀ J₀ le_rfl := by
                congr 1
              rw [this, coarseEndpoint_top h hJ₀]
            have hq_mem : quant h D p ≤ bohrRawRadius l := (abs_le.mp (raw_locations h p).1).2
            linarith [hb0 ▸ hgt]
          have hx : coarseEndpoint h hJ₀ (α.val + 1) α.isLt + δ ≤ (Sslot h R p).val := by
            rw [hslot]
            have h2 : coarseEndpoint h hJ₀ (α.val + 1) α.isLt + 2 * δ < quant h D p := by
              rw [abs_of_pos (sub_pos.mpr hgt)] at hfar2; linarith
            linarith [(abs_le.mp hdp).1]
          rw [coarseBump_eq_zero_right h hJ₀ α hδ h1 hx]; simp
  have hsum_hs : ∑ i : Fin D, ∑ j : Fin D,
      ‖(oldBlockProj hJ₀D α - Matrix.diagonal (fun k => (coarseBump h hJ₀ α δ (Sslot h R k) : ℂ))) i j‖ ^ 2 ≤
      ((S₁ ∪ S₂).card : ℝ) := by
    calc ∑ i : Fin D, ∑ j : Fin D, _
        = ∑ i : Fin D, ‖(oldBlockProj hJ₀D α -
            Matrix.diagonal (fun k => (coarseBump h hJ₀ α δ (Sslot h R k) : ℂ))) i i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            simp [Matrix.sub_apply, oldBlockProj, Matrix.diagonal_apply_ne _ (Ne.symm hji)]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
      _ ≤ ∑ i : Fin D, (if i ∈ S₁ ∪ S₂ then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ => hdiag_le i
      _ = ((S₁ ∪ S₂).card : ℝ) := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcard_union : ((S₁ ∪ S₂).card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast Finset.card_union_le S₁ S₂
  have hc1 := card_quant_in_band_le h hD (coarseEndpoint h hJ₀ α.val α.isLt.le) (by positivity : 0 ≤ 2 * δ)
  have hc2 := card_quant_in_band_le h hD (coarseEndpoint h hJ₀ (α.val + 1) α.isLt) (by positivity : 0 ≤ 2 * δ)
  unfold squaredHS coarseBandMass
  calc (D : ℝ)⁻¹ * ∑ i : Fin D, ∑ j : Fin D, _
      ≤ (D : ℝ)⁻¹ * ((S₁ ∪ S₂).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_hs (inv_nonneg.mpr hDposR.le)
    _ ≤ (D : ℝ)⁻¹ * ((S₁.card : ℝ) + (S₂.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard_union (inv_nonneg.mpr hDposR.le)
    _ ≤ (D : ℝ)⁻¹ * (((D : ℝ) * (cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le + 2 * δ) -
          cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le - 2 * δ)) + 1) +
        ((D : ℝ) * (cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt + 2 * δ) -
          cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt - 2 * δ)) + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hc1 hc2) (inv_nonneg.mpr hDposR.le)
    _ = (cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le + 2 * δ) -
          cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le - 2 * δ)) +
        (cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt + 2 * δ) -
          cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt - 2 * δ)) + 2 / (D : ℝ) := by
        field_simp [hDposR.ne']; ring

/-- Coarse word moment comparison between discrete `oldBlockProj` and continuous `coarseBump`. -/
theorem coarseMoment_recRef_sub_bump_le {l : ℝ} (h : 0 < l) {D J₀ : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (hJ₀D : J₀ ∣ D) (R : Reference D)
    (αs : List (Fin J₀)) {δ : ℝ} (hδ : 0 < δ)
    (halign : ‖oldLevel l R.r - quant h D‖ ≤ δ / 2) :
    ‖coarseMoment hJ₀D (recRef l R) αs -
      cavg (fieldWord h R (recRef l R) (αs.map fun α => coarseBump h hJ₀ α δ))‖ ≤
      (max 1 (recRefCeiling l)) ^ (αs.length - 1) *
        ∑ k : Fin αs.length,
          recRefCeiling l * Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * δ) + 2 / (D : ℝ)) := by
  have hQ_pos : 0 < recRefCeiling l := recRefCeiling_pos h
  let M : ℝ := max 1 (recRefCeiling l)
  have hM_nn : 0 ≤ M := by positivity
  let As : List (Coupling D) := αs.map fun α => oldBlockProj hJ₀D α * recRef l R
  let Bs : List (Coupling D) := αs.map fun α =>
    Matrix.diagonal (fun i => (coarseBump h hJ₀ α δ (Sslot h R i) : ℂ)) * recRef l R
  have hcm_eq : coarseMoment hJ₀D (recRef l R) αs = cavg As.prod := by
    unfold coarseMoment cavg As
    rw [div_eq_inv_mul]
    congr 2
    clear halign hM_nn M Bs
    induction αs with
    | nil => simp [listWordProd]
    | cons α rest ih =>
      simp only [List.map_cons, listWordProd, List.prod_cons, ih, Matrix.mul_assoc]
  have hfw_eq : fieldWord h R (recRef l R) (αs.map fun α => coarseBump h hJ₀ α δ) = Bs.prod := by
    simp [fieldWord, Bs, List.map_map, Function.comp_def]
  have hlen : As.length = Bs.length := by simp [As, Bs]
  have hA : ∀ X ∈ As, ‖X‖ ≤ M := by
    intro X hX
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hX
    refine ((Matrix.l2_opNorm_mul _ _).trans ?_).trans (le_max_right 1 _)
    have h1 := oldBlockProj_opNorm_le hJ₀D α
    have h2 := recRef_opNorm_le h R
    simpa using mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
  have hB : ∀ Y ∈ Bs, ‖Y‖ ≤ M := by
    intro Y hY
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hY
    refine ((Matrix.l2_opNorm_mul _ _).trans ?_).trans (le_max_right 1 _)
    have h1 : ‖Matrix.diagonal (fun i : Fin D => (coarseBump h hJ₀ α δ (Sslot h R i) : ℂ))‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; rw [Complex.norm_real]
      exact (coarseBump h hJ₀ α δ).norm_coe_le_norm _ |>.trans (coarseBump_norm_le_one h hJ₀ α δ)
    have h2 := recRef_opNorm_le h R
    simpa using mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
  rw [hcm_eq, hfw_eq]
  have htele := cavg_list_prod_sub_le As Bs hlen hM_nn hA hB
  refine htele.trans ?_
  have hlenA : As.length = αs.length := by simp [As]
  rw [show M ^ (As.length - 1) = M ^ (αs.length - 1) by rw [hlenA]]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM_nn _)
  -- Reindex sum over `Fin As.length` to `Fin αs.length` via `finCongr hlenA`
  rw [Fintype.sum_equiv (finCongr hlenA)
    (fun k : Fin As.length => Real.sqrt (squaredHS (As.get k - Bs.get (k.cast hlen))))
    (fun k : Fin αs.length => Real.sqrt (squaredHS (As.get ((finCongr hlenA).symm k) -
      Bs.get (((finCongr hlenA).symm k).cast hlen))))
    (fun k => by simp)]
  refine Finset.sum_le_sum fun k _ => ?_
  have hAs_k : As.get ((finCongr hlenA).symm k) = oldBlockProj hJ₀D (αs.get k) * recRef l R := by
    simp [As]
  have hBs_k : Bs.get (((finCongr hlenA).symm k).cast hlen) =
      Matrix.diagonal (fun i => (coarseBump h hJ₀ (αs.get k) δ (Sslot h R i) : ℂ)) * recRef l R := by
    simp [Bs]
  rw [hAs_k, hBs_k, ← Matrix.sub_mul]
  have hsq_mul : squaredHS ((oldBlockProj hJ₀D (αs.get k) -
        Matrix.diagonal (fun i => (coarseBump h hJ₀ (αs.get k) δ (Sslot h R i) : ℂ))) * recRef l R) ≤
      (recRefCeiling l) ^ 2 *
        squaredHS (oldBlockProj hJ₀D (αs.get k) -
          Matrix.diagonal (fun i => (coarseBump h hJ₀ (αs.get k) δ (Sslot h R i) : ℂ))) := by
    have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hhs : ∀ X Y : Coupling D, squaredHS X = (D : ℝ)⁻¹ * hsNorm X ^ 2 := fun X _ => by
      unfold squaredHS
      rw [hsNorm_sq_eq_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        (Complex.normSq_eq_norm_sq _).symm
    rw [hhs _ (recRef l R), hhs _ (recRef l R)]
    have h1 := hsNorm_mul_le_hsNorm_mul_opNorm
      (oldBlockProj hJ₀D (αs.get k) -
        Matrix.diagonal (fun i => (coarseBump h hJ₀ (αs.get k) δ (Sslot h R i) : ℂ)))
      (recRef l R)
    have h2 : hsNorm ((oldBlockProj hJ₀D (αs.get k) -
        Matrix.diagonal (fun i => (coarseBump h hJ₀ (αs.get k) δ (Sslot h R i) : ℂ))) * recRef l R) ≤
        hsNorm (oldBlockProj hJ₀D (αs.get k) -
          Matrix.diagonal (fun i => (coarseBump h hJ₀ (αs.get k) δ (Sslot h R i) : ℂ))) *
        recRefCeiling l :=
      h1.trans (mul_le_mul_of_nonneg_left (recRef_opNorm_le h R) (hsNorm_nonneg_gen _))
    have hsq2 := pow_le_pow_left₀ (hsNorm_nonneg_gen _) h2 2
    rw [mul_pow] at hsq2
    calc (D : ℝ)⁻¹ * hsNorm _ ^ 2
        ≤ (D : ℝ)⁻¹ * (hsNorm _ ^ 2 * recRefCeiling l ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2 (inv_nonneg.mpr hDposR.le)
      _ = recRefCeiling l ^ 2 * ((D : ℝ)⁻¹ * hsNorm _ ^ 2) := by ring
  calc Real.sqrt (squaredHS _)
      ≤ Real.sqrt (recRefCeiling l ^ 2 *
          squaredHS (oldBlockProj hJ₀D (αs.get k) -
            Matrix.diagonal (fun i => (coarseBump h hJ₀ (αs.get k) δ (Sslot h R i) : ℂ)))) :=
        Real.sqrt_le_sqrt hsq_mul
    _ = recRefCeiling l * Real.sqrt (squaredHS _) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ_pos.le]
    _ ≤ recRefCeiling l * Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * δ) + 2 / (D : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (squaredHS_oldBlockProj_sub_bump_le h hD hJ₀ hJ₀D R (αs.get k) hδ halign))
          hQ_pos.le

/-- Alignment of the actual sorted reference spectrum with the classical quantiles. -/
theorem oldLevel_sub_quant_tendsto_zero {N p : ℕ → ℕ} {l : ℝ} {F : ∀ i, Fin 2 → Mat (N i)}
    (h : 0 < l) (H : Frozen N p (mixed l) F) (s : Sizes N p l) :
    Tendsto (fun j => ‖oldLevel l (slot H j).r - quant h (Quenched.dim (N j))‖) atTop (𝓝 0) := by
  have hord := Pinch.ordered_law h H s
  have hq := SourceLimit.quant_ordered h (Quenched.increasing s).tendsto_atTop
  have hal := SourceLimit.aligned hord hq
  refine hal.congr fun j => ?_
  dsimp only [oldGrid]
  rw [Quenched.physical s]

/-- Direct normalized HS comparison between two continuous coarse bumps of different widths
`δ₁, δ₂ > 0`, requiring no divisibility of `D` by `J₀`. -/
theorem squaredHS_bump_sub_bump_le {l : ℝ} (h : 0 < l) {D J₀ : ℕ}
    (hD : 0 < D) (hJ₀ : 0 < J₀) (R : Reference D) (α : Fin J₀)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (halign : ‖oldLevel l R.r - quant h D‖ ≤ max δ₁ δ₂) :
    squaredHS (Matrix.diagonal (fun i => (coarseBump h hJ₀ α δ₁ (Sslot h R i) : ℂ)) -
        Matrix.diagonal (fun i => (coarseBump h hJ₀ α δ₂ (Sslot h R i) : ℂ))) ≤
      coarseBandMass h hJ₀ α (2 * max δ₁ δ₂) + 2 / (D : ℝ) := by
  let δ := max δ₁ δ₂
  have hδ : 0 < δ := lt_of_lt_of_le hδ₁ (le_max_left _ _)
  have hδ₁le : δ₁ ≤ δ := le_max_left _ _
  have hδ₂le : δ₂ ≤ δ := le_max_right _ _
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hslot (p : Fin D) : (Sslot h R p).val = oldLevel l R.r p := by
    rw [Sslot, point_eq h (reference_unit h R.r)]
  have hdist (p : Fin D) : |oldLevel l R.r p - quant h D p| ≤ δ := by
    have h1 := norm_le_pi_norm (oldLevel l R.r - quant h D) p
    simpa [Pi.sub_apply, Real.norm_eq_abs, δ] using h1.trans halign
  let S₁ := Finset.univ.filter fun p : Fin D => |quant h D p - coarseEndpoint h hJ₀ α.val α.isLt.le| ≤ 2 * δ
  let S₂ := Finset.univ.filter fun p : Fin D => |quant h D p - coarseEndpoint h hJ₀ (α.val + 1) α.isLt| ≤ 2 * δ
  have hdiag_le : ∀ p : Fin D,
      ‖(Matrix.diagonal (fun i => (coarseBump h hJ₀ α δ₁ (Sslot h R i) : ℂ)) -
        Matrix.diagonal (fun i => (coarseBump h hJ₀ α δ₂ (Sslot h R i) : ℂ))) p p‖ ^ 2 ≤
      if p ∈ S₁ ∪ S₂ then (1 : ℝ) else 0 := by
    intro p
    simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
    by_cases hmem : p ∈ S₁ ∪ S₂
    · rw [if_pos hmem]
      have h1 := coarseBump_bounds h hJ₀ α δ₁ (Sslot h R p)
      have h2 := coarseBump_bounds h hJ₀ α δ₂ (Sslot h R p)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have habs : |coarseBump h hJ₀ α δ₁ (Sslot h R p) - coarseBump h hJ₀ α δ₂ (Sslot h R p)| ≤ 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [sq_abs (coarseBump h hJ₀ α δ₁ (Sslot h R p) - coarseBump h hJ₀ α δ₂ (Sslot h R p))]
    · rw [if_neg hmem]
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_le] at hmem
      obtain ⟨hfar1, hfar2⟩ := hmem
      have hdp := hdist p
      have hab_lt : coarseEndpoint h hJ₀ α.val α.isLt.le < coarseEndpoint h hJ₀ (α.val + 1) α.isLt :=
        coarseEndpoint_strictMono h hJ₀ α.isLt.le α.isLt (Nat.lt_succ_self _)
      by_cases hgt : coarseEndpoint h hJ₀ α.val α.isLt.le < quant h D p
      · by_cases hlt : quant h D p < coarseEndpoint h hJ₀ (α.val + 1) α.isLt
        · have hl1 : α.val = 0 ∨ coarseEndpoint h hJ₀ α.val α.isLt.le + δ₁ ≤ (Sslot h R p).val := by
            right; rw [hslot]
            have := hfar1; rw [abs_of_pos (sub_pos.mpr hgt)] at this
            linarith [(abs_le.mp hdp).1]
          have hr1 : α.val + 1 = J₀ ∨ (Sslot h R p).val ≤ coarseEndpoint h hJ₀ (α.val + 1) α.isLt - δ₁ := by
            right; rw [hslot]
            have := hfar2; rw [abs_of_neg (sub_neg.mpr hlt)] at this
            linarith [(abs_le.mp hdp).2]
          have hl2 : α.val = 0 ∨ coarseEndpoint h hJ₀ α.val α.isLt.le + δ₂ ≤ (Sslot h R p).val := by
            right; rw [hslot]
            have := hfar1; rw [abs_of_pos (sub_pos.mpr hgt)] at this
            linarith [(abs_le.mp hdp).1]
          have hr2 : α.val + 1 = J₀ ∨ (Sslot h R p).val ≤ coarseEndpoint h hJ₀ (α.val + 1) α.isLt - δ₂ := by
            right; rw [hslot]
            have := hfar2; rw [abs_of_neg (sub_neg.mpr hlt)] at this
            linarith [(abs_le.mp hdp).2]
          rw [coarseBump_eq_one_inside h hJ₀ α hδ₁ hl1 hr1,
            coarseBump_eq_one_inside h hJ₀ α hδ₂ hl2 hr2]; simp
        · push_neg at hlt
          have h1 : α.val + 1 ≠ J₀ := by
            intro htop
            have hb0 : coarseEndpoint h hJ₀ (α.val + 1) α.isLt = bohrRawRadius l := by
              have : coarseEndpoint h hJ₀ (α.val + 1) α.isLt = coarseEndpoint h hJ₀ J₀ le_rfl := by congr 1
              rw [this, coarseEndpoint_top h hJ₀]
            have hq_mem : quant h D p ≤ bohrRawRadius l := (abs_le.mp (raw_locations h p).1).2
            have hq_eq : quant h D p = bohrRawRadius l := le_antisymm hq_mem (hb0 ▸ hlt)
            rw [hb0, hq_eq, sub_self, abs_zero] at hfar2
            linarith
          have hx1 : coarseEndpoint h hJ₀ (α.val + 1) α.isLt + δ₁ ≤ (Sslot h R p).val := by
            rw [hslot]
            have := hfar2; rw [abs_of_nonneg (sub_nonneg.mpr hlt)] at this
            linarith [(abs_le.mp hdp).1]
          have hx2 : coarseEndpoint h hJ₀ (α.val + 1) α.isLt + δ₂ ≤ (Sslot h R p).val := by
            rw [hslot]
            have := hfar2; rw [abs_of_nonneg (sub_nonneg.mpr hlt)] at this
            linarith [(abs_le.mp hdp).1]
          rw [coarseBump_eq_zero_right h hJ₀ α hδ₁ h1 hx1,
            coarseBump_eq_zero_right h hJ₀ α hδ₂ h1 hx2]; simp
      · push_neg at hgt
        have h0 : α.val ≠ 0 := by
          intro hzero
          have ha0 : coarseEndpoint h hJ₀ α.val α.isLt.le = -bohrRawRadius l := by
            have : coarseEndpoint h hJ₀ α.val α.isLt.le = coarseEndpoint h hJ₀ 0 (Nat.zero_le J₀) := by congr 1
            rw [this, coarseEndpoint_zero h hJ₀]
          have hq_mem : -bohrRawRadius l ≤ quant h D p := (abs_le.mp (raw_locations h p).1).1
          have hq_eq : quant h D p = -bohrRawRadius l := le_antisymm (ha0 ▸ hgt) hq_mem
          rw [ha0, hq_eq, sub_self, abs_zero] at hfar1
          linarith
        have hx1 : (Sslot h R p).val ≤ coarseEndpoint h hJ₀ α.val α.isLt.le - δ₁ := by
          rw [hslot]
          have := hfar1; rw [abs_of_nonpos (sub_nonpos.mpr hgt)] at this
          linarith [(abs_le.mp hdp).2]
        have hx2 : (Sslot h R p).val ≤ coarseEndpoint h hJ₀ α.val α.isLt.le - δ₂ := by
          rw [hslot]
          have := hfar1; rw [abs_of_nonpos (sub_nonpos.mpr hgt)] at this
          linarith [(abs_le.mp hdp).2]
        rw [coarseBump_eq_zero_left h hJ₀ α hδ₁ h0 hx1,
          coarseBump_eq_zero_left h hJ₀ α hδ₂ h0 hx2]; simp
  have hsum_hs : ∑ i : Fin D, ∑ j : Fin D,
      ‖(Matrix.diagonal (fun k => (coarseBump h hJ₀ α δ₁ (Sslot h R k) : ℂ)) -
        Matrix.diagonal (fun k => (coarseBump h hJ₀ α δ₂ (Sslot h R k) : ℂ))) i j‖ ^ 2 ≤
      ((S₁ ∪ S₂).card : ℝ) := by
    calc ∑ i : Fin D, ∑ j : Fin D, _
        = ∑ i : Fin D, ‖(Matrix.diagonal (fun k => (coarseBump h hJ₀ α δ₁ (Sslot h R k) : ℂ)) -
            Matrix.diagonal (fun k => (coarseBump h hJ₀ α δ₂ (Sslot h R k) : ℂ))) i i‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · intro j _ hji
            simp [Matrix.sub_apply, Matrix.diagonal_apply_ne _ (Ne.symm hji)]
          · intro hi; exact (hi (Finset.mem_univ _)).elim
      _ ≤ ∑ i : Fin D, (if i ∈ S₁ ∪ S₂ then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ => hdiag_le i
      _ = ((S₁ ∪ S₂).card : ℝ) := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcard_union : ((S₁ ∪ S₂).card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast Finset.card_union_le S₁ S₂
  have hc1 := card_quant_in_band_le h hD (coarseEndpoint h hJ₀ α.val α.isLt.le) (by positivity : 0 ≤ 2 * δ)
  have hc2 := card_quant_in_band_le h hD (coarseEndpoint h hJ₀ (α.val + 1) α.isLt) (by positivity : 0 ≤ 2 * δ)
  unfold squaredHS coarseBandMass
  calc (D : ℝ)⁻¹ * ∑ i : Fin D, ∑ j : Fin D, _
      ≤ (D : ℝ)⁻¹ * ((S₁ ∪ S₂).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_hs (inv_nonneg.mpr hDposR.le)
    _ ≤ (D : ℝ)⁻¹ * ((S₁.card : ℝ) + (S₂.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard_union (inv_nonneg.mpr hDposR.le)
    _ ≤ (D : ℝ)⁻¹ * (((D : ℝ) * (cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le + 2 * δ) -
          cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le - 2 * δ)) + 1) +
        ((D : ℝ) * (cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt + 2 * δ) -
          cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt - 2 * δ)) + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hc1 hc2) (inv_nonneg.mpr hDposR.le)
    _ = (cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le + 2 * δ) -
          cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le - 2 * δ)) +
        (cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt + 2 * δ) -
          cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt - 2 * δ)) + 2 / (D : ℝ) := by
        field_simp [hDposR.ne']; ring

/-- Difference bound between two bump-smoothed native continuous word means. -/
theorem nativeContinuousWordMean_bump_diff_le {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (αs : List (Fin J₀)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ‖nativeContinuousWordMean h (αs.map fun α => coarseBump h hJ₀ α δ₁) -
      nativeContinuousWordMean h (αs.map fun α => coarseBump h hJ₀ α δ₂)‖ ≤
      (max 1 (recRefCeiling l)) ^ (αs.length - 1) *
        ∑ k : Fin αs.length,
          recRefCeiling l * Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * max δ₁ δ₂)) := by
  let L₀ := cOriginal h
  let H₀ := L₀.cfrozen
  have hQ_pos : 0 < recRefCeiling l := recRefCeiling_pos h
  let M : ℝ := max 1 (recRefCeiling l)
  have hM_nn : 0 ≤ M := by positivity
  have hlim1 := cavg_recRef_continuous_limit h H₀ (αs.map fun α => coarseBump h hJ₀ α δ₁)
  have hlim2 := cavg_recRef_continuous_limit h H₀ (αs.map fun α => coarseBump h hJ₀ α δ₂)
  have hlim_norm := (hlim1.sub hlim2).norm
  have halign := oldLevel_sub_quant_tendsto_zero h H₀.toFrozen L₀.size
  have hdim_top : Tendsto (fun j => (Quenched.dim (L₀.N j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Quenched.increasing L₀.size).tendsto_atTop
  have hinv_zero : Tendsto (fun j => 2 / (Quenched.dim (L₀.N j) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdim_top
  have hrhs_lim : Tendsto (fun j => M ^ (αs.length - 1) *
      ∑ k : Fin αs.length,
        recRefCeiling l * Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * max δ₁ δ₂) +
          2 / (Quenched.dim (L₀.N j) : ℝ))) atTop
      (𝓝 (M ^ (αs.length - 1) *
        ∑ k : Fin αs.length,
          recRefCeiling l * Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * max δ₁ δ₂)))) := by
    refine Tendsto.const_mul _ (tendsto_finset_sum _ fun k _ => Tendsto.const_mul _ ?_)
    have hadd := (tendsto_const_nhds (x := coarseBandMass h hJ₀ (αs.get k) (2 * max δ₁ δ₂))).add hinv_zero
    rw [add_zero] at hadd
    exact (Real.continuous_sqrt.tendsto _).comp hadd
  have hev : ∀ᶠ j in atTop,
      ‖cavg (fieldWord h (slot H₀.toFrozen j) (recRef l (slot H₀.toFrozen j))
          (αs.map fun α => coarseBump h hJ₀ α δ₁)) -
        cavg (fieldWord h (slot H₀.toFrozen j) (recRef l (slot H₀.toFrozen j))
          (αs.map fun α => coarseBump h hJ₀ α δ₂))‖ ≤
      M ^ (αs.length - 1) *
        ∑ k : Fin αs.length,
          recRefCeiling l * Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * max δ₁ δ₂) +
            2 / (Quenched.dim (L₀.N j) : ℝ)) := by
    have hδ : 0 < max δ₁ δ₂ := lt_of_lt_of_le hδ₁ (le_max_left _ _)
    filter_upwards [halign.eventually (Iic_mem_nhds hδ)] with j hj
    let R := slot H₀.toFrozen j
    let D := Quenched.dim (L₀.N j)
    have hD : 0 < D := by simp [D]
    let As : List (Coupling D) := αs.map fun α =>
      Matrix.diagonal (fun i => (coarseBump h hJ₀ α δ₁ (Sslot h R i) : ℂ)) * recRef l R
    let Bs : List (Coupling D) := αs.map fun α =>
      Matrix.diagonal (fun i => (coarseBump h hJ₀ α δ₂ (Sslot h R i) : ℂ)) * recRef l R
    have hfw1 : fieldWord h R (recRef l R) (αs.map fun α => coarseBump h hJ₀ α δ₁) = As.prod := by
      simp [fieldWord, As, List.map_map, Function.comp_def]
    have hfw2 : fieldWord h R (recRef l R) (αs.map fun α => coarseBump h hJ₀ α δ₂) = Bs.prod := by
      simp [fieldWord, Bs, List.map_map, Function.comp_def]
    have hlen : As.length = Bs.length := by simp [As, Bs]
    have hA : ∀ X ∈ As, ‖X‖ ≤ M := by
      intro X hX; obtain ⟨α, _, rfl⟩ := List.mem_map.mp hX
      refine ((Matrix.l2_opNorm_mul _ _).trans ?_).trans (le_max_right 1 _)
      have h1 : ‖Matrix.diagonal (fun i : Fin D => (coarseBump h hJ₀ α δ₁ (Sslot h R i) : ℂ))‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; rw [Complex.norm_real]
        exact (coarseBump h hJ₀ α δ₁).norm_coe_le_norm _ |>.trans (coarseBump_norm_le_one h hJ₀ α δ₁)
      simpa using mul_le_mul h1 (recRef_opNorm_le h R) (norm_nonneg _) zero_le_one
    have hB : ∀ Y ∈ Bs, ‖Y‖ ≤ M := by
      intro Y hY; obtain ⟨α, _, rfl⟩ := List.mem_map.mp hY
      refine ((Matrix.l2_opNorm_mul _ _).trans ?_).trans (le_max_right 1 _)
      have h1 : ‖Matrix.diagonal (fun i : Fin D => (coarseBump h hJ₀ α δ₂ (Sslot h R i) : ℂ))‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
        intro i; rw [Complex.norm_real]
        exact (coarseBump h hJ₀ α δ₂).norm_coe_le_norm _ |>.trans (coarseBump_norm_le_one h hJ₀ α δ₂)
      simpa using mul_le_mul h1 (recRef_opNorm_le h R) (norm_nonneg _) zero_le_one
    rw [hfw1, hfw2]
    refine (cavg_list_prod_sub_le As Bs hlen hM_nn hA hB).trans ?_
    have hlenA : As.length = αs.length := by simp [As]
    rw [show M ^ (As.length - 1) = M ^ (αs.length - 1) by rw [hlenA]]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM_nn _)
    rw [Fintype.sum_equiv (finCongr hlenA)
      (fun k : Fin As.length => Real.sqrt (squaredHS (As.get k - Bs.get (k.cast hlen))))
      (fun k : Fin αs.length => Real.sqrt (squaredHS (As.get ((finCongr hlenA).symm k) -
        Bs.get (((finCongr hlenA).symm k).cast hlen))))
      (fun k => by simp)]
    refine Finset.sum_le_sum fun k _ => ?_
    have hAs_k : As.get ((finCongr hlenA).symm k) =
        Matrix.diagonal (fun i => (coarseBump h hJ₀ (αs.get k) δ₁ (Sslot h R i) : ℂ)) * recRef l R := by
      simp [As]
    have hBs_k : Bs.get (((finCongr hlenA).symm k).cast hlen) =
        Matrix.diagonal (fun i => (coarseBump h hJ₀ (αs.get k) δ₂ (Sslot h R i) : ℂ)) * recRef l R := by
      simp [Bs]
    rw [hAs_k, hBs_k, ← Matrix.sub_mul]
    have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hhs : ∀ X : Coupling D, squaredHS X = (D : ℝ)⁻¹ * hsNorm X ^ 2 := fun X => by
      unfold squaredHS; rw [hsNorm_sq_eq_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        (Complex.normSq_eq_norm_sq _).symm
    have hsq_mul : squaredHS ((Matrix.diagonal (fun i => (coarseBump h hJ₀ (αs.get k) δ₁ (Sslot h R i) : ℂ)) -
        Matrix.diagonal (fun i => (coarseBump h hJ₀ (αs.get k) δ₂ (Sslot h R i) : ℂ))) * recRef l R) ≤
        recRefCeiling l ^ 2 *
          squaredHS (Matrix.diagonal (fun i => (coarseBump h hJ₀ (αs.get k) δ₁ (Sslot h R i) : ℂ)) -
            Matrix.diagonal (fun i => (coarseBump h hJ₀ (αs.get k) δ₂ (Sslot h R i) : ℂ))) := by
      rw [hhs, hhs]
      have h1 := hsNorm_mul_le_hsNorm_mul_opNorm
        (Matrix.diagonal (fun i => (coarseBump h hJ₀ (αs.get k) δ₁ (Sslot h R i) : ℂ)) -
          Matrix.diagonal (fun i => (coarseBump h hJ₀ (αs.get k) δ₂ (Sslot h R i) : ℂ)))
        (recRef l R)
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (recRef_opNorm_le h R) (hsNorm_nonneg_gen _))
      have hsq2 := pow_le_pow_left₀ (hsNorm_nonneg_gen _) h2 2
      rw [mul_pow] at hsq2
      calc (D : ℝ)⁻¹ * hsNorm _ ^ 2
          ≤ (D : ℝ)⁻¹ * (hsNorm _ ^ 2 * recRefCeiling l ^ 2) :=
            mul_le_mul_of_nonneg_left hsq2 (inv_nonneg.mpr hDposR.le)
        _ = recRefCeiling l ^ 2 * ((D : ℝ)⁻¹ * hsNorm _ ^ 2) := by ring
    calc Real.sqrt (squaredHS _)
        ≤ Real.sqrt (recRefCeiling l ^ 2 * squaredHS _) := Real.sqrt_le_sqrt hsq_mul
      _ = recRefCeiling l * Real.sqrt (squaredHS _) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQ_pos.le]
      _ ≤ recRefCeiling l * Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * max δ₁ δ₂) + 2 / (D : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (squaredHS_bump_sub_bump_le h hD hJ₀ R (αs.get k) hδ₁ hδ₂ hj))
            hQ_pos.le
  exact le_of_tendsto_of_tendsto hlim_norm hrhs_lim hev

theorem nativeContinuousWordMean_bump_cauchy {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (αs : List (Fin J₀)) :
    CauchySeq (fun n : ℕ =>
      nativeContinuousWordMean h (αs.map fun α => coarseBump h hJ₀ α (1 / ((n : ℝ) + 1)))) := by
  have hQ_pos : 0 < recRefCeiling l := recRefCeiling_pos h
  let M : ℝ := max 1 (recRefCeiling l)
  have hM_nn : 0 ≤ M := by positivity
  have hzero : Tendsto (fun n : ℕ => M ^ (αs.length - 1) *
      ∑ k : Fin αs.length,
        recRefCeiling l * Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * (1 / ((n : ℝ) + 1)))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have hinv := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa using hinv.const_mul 2
    have hsum : Tendsto (fun n : ℕ => ∑ k : Fin αs.length,
        recRefCeiling l * Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * (1 / ((n : ℝ) + 1)))))
        atTop (𝓝 0) := by
      have hterm (k : Fin αs.length) :
          Tendsto (fun n : ℕ => recRefCeiling l *
            Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * (1 / ((n : ℝ) + 1))))) atTop (𝓝 0) := by
        have hb := (coarseBandMass_tendsto_zero h hJ₀ (αs.get k)).comp h1
        have hsq := (Real.continuous_sqrt.tendsto 0).comp hb
        rw [Real.sqrt_zero] at hsq
        simpa using hsq.const_mul (recRefCeiling l)
      simpa using tendsto_finset_sum Finset.univ fun k _ => hterm k
    simpa using hsum.const_mul (M ^ (αs.length - 1))
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp hzero ε hε).exists_forall_of_atTop
  refine ⟨N, fun m hm n hn => ?_⟩
  have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hle_m : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
  have hle_n : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
  have hmax_le : max (1 / ((m : ℝ) + 1)) (1 / ((n : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) :=
    max_le hle_m hle_n
  have hdiff := nativeContinuousWordMean_bump_diff_le h hJ₀ αs hm_pos hn_pos
  have hmono_band (α : Fin J₀) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
      coarseBandMass h hJ₀ α r₁ ≤ coarseBandMass h hJ₀ α r₂ := by
    unfold coarseBandMass
    have h1 := cumulative_monotone h (show coarseEndpoint h hJ₀ α.val α.isLt.le + r₁ ≤
      coarseEndpoint h hJ₀ α.val α.isLt.le + r₂ by linarith)
    have h2 := cumulative_monotone h (show coarseEndpoint h hJ₀ α.val α.isLt.le - r₂ ≤
      coarseEndpoint h hJ₀ α.val α.isLt.le - r₁ by linarith)
    have h3 := cumulative_monotone h (show coarseEndpoint h hJ₀ (α.val + 1) α.isLt + r₁ ≤
      coarseEndpoint h hJ₀ (α.val + 1) α.isLt + r₂ by linarith)
    have h4 := cumulative_monotone h (show coarseEndpoint h hJ₀ (α.val + 1) α.isLt - r₂ ≤
      coarseEndpoint h hJ₀ (α.val + 1) α.isLt - r₁ by linarith)
    linarith
  have hN' := hN N le_rfl
  rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hM_nn _)
    (Finset.sum_nonneg fun k _ => mul_nonneg hQ_pos.le (Real.sqrt_nonneg _)))] at hN'
  rw [dist_eq_norm]
  refine hdiff.trans_lt ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmono_band (αs.get k) (by linarith))) hQ_pos.le)
    (pow_nonneg hM_nn _)).trans_lt hN')

/-- Purely native coarse-cell complex word moment `m_{native}(α₁, …, α_k)` defined as the `δ → 0`
limit of the bump-smoothed native continuous word means. -/
def nativeCoarseMoment {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (αs : List (Fin J₀)) : ℂ :=
  Classical.choose (cauchySeq_tendsto_of_complete (nativeContinuousWordMean_bump_cauchy h hJ₀ αs))

theorem nativeContinuousWordMean_bump_tendsto {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (αs : List (Fin J₀)) :
    Tendsto (fun n : ℕ =>
      nativeContinuousWordMean h (αs.map fun α => coarseBump h hJ₀ α (1 / ((n : ℝ) + 1))))
      atTop (𝓝 (nativeCoarseMoment h hJ₀ αs)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (nativeContinuousWordMean_bump_cauchy h hJ₀ αs))

/-- Bound between the `q`-Law integral of `coarseBump h hJ₀ α δ` and `1 / J₀`. -/
theorem coarseBump_integral_sub_inv_le {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀)
    (α : Fin J₀) {δ : ℝ} (hδ : 0 < δ) :
    |(∫ y, coarseBump h hJ₀ α δ y ∂bohrRawQProbabilityMeasure l) - (J₀ : ℝ)⁻¹| ≤
      coarseBandMass h hJ₀ α (2 * δ) := by
  have hsub_atTop : Tendsto (fun k : ℕ => (k + 1) * J₀) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by
      have : 1 ≤ J₀ := hJ₀
      nlinarith⟩
  have hweak := (SourceLimit.quant_weak h (coarseBump h hJ₀ α δ)).comp hsub_atTop
  have hlim : Tendsto (fun k : ℕ =>
      |((((k + 1) * J₀ : ℕ) : ℝ)⁻¹ * ∑ i : Fin ((k + 1) * J₀),
        coarseBump h hJ₀ α δ (SourceLimit.quantCell h ((k + 1) * J₀) i)) - (J₀ : ℝ)⁻¹|)
      atTop (𝓝 |(∫ y, coarseBump h hJ₀ α δ y ∂bohrRawQProbabilityMeasure l) - (J₀ : ℝ)⁻¹|) :=
    (hweak.sub tendsto_const_nhds).abs
  have hrhs_lim : Tendsto (fun k : ℕ => coarseBandMass h hJ₀ α (2 * δ) +
      2 / (((k + 1) * J₀ : ℕ) : ℝ)) atTop (𝓝 (coarseBandMass h hJ₀ α (2 * δ))) := by
    have hdiv : Tendsto (fun k : ℕ => 2 / (((k + 1) * J₀ : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hsub_atTop)
    simpa using (tendsto_const_nhds (x := coarseBandMass h hJ₀ α (2 * δ))).add hdiv
  refine le_of_tendsto_of_tendsto hlim hrhs_lim (Eventually.of_forall fun k => ?_)
  let D := (k + 1) * J₀
  have hD : 0 < D := Nat.mul_pos (Nat.succ_pos k) hJ₀
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hJ₀D : J₀ ∣ D := ⟨k + 1, by simp [D, mul_comm]⟩
  have hcard_cell : (Finset.univ.filter fun p : Fin D => ((coarseEquiv hJ₀D).symm p).1 = α).card = k + 1 := by
    have hbij : (Finset.univ.filter fun p : Fin D => ((coarseEquiv hJ₀D).symm p).1 = α) =
        Finset.univ.image (fun r : Fin (D / J₀) => coarseEquiv hJ₀D (α, r)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hp
        exact ⟨((coarseEquiv hJ₀D).symm p).2, by
          have : (α, ((coarseEquiv hJ₀D).symm p).2) = (coarseEquiv hJ₀D).symm p :=
            Prod.ext hp.symm rfl
          rw [this, Equiv.apply_symm_apply]⟩
      · rintro ⟨r, rfl⟩
        simp
    rw [hbij, Finset.card_image_of_injective _ (fun r₁ r₂ heq =>
      congrArg Prod.snd ((coarseEquiv hJ₀D).injective heq)), Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_div_cancel (k + 1) hJ₀
  have hinv_eq : (J₀ : ℝ)⁻¹ = (D : ℝ)⁻¹ * ∑ p : Fin D,
      if ((coarseEquiv hJ₀D).symm p).1 = α then (1 : ℝ) else 0 := by
    rw [Finset.sum_boole, hcard_cell]
    have hDR : (D : ℝ) = ((k + 1 : ℕ) : ℝ) * (J₀ : ℝ) := by exact_mod_cast rfl
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hJ_ne : (J₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hJ₀).ne'
    rw [hDR]
    field_simp [hk_ne, hJ_ne]
  let S₁ := Finset.univ.filter fun p : Fin D => |quant h D p - coarseEndpoint h hJ₀ α.val α.isLt.le| ≤ 2 * δ
  let S₂ := Finset.univ.filter fun p : Fin D => |quant h D p - coarseEndpoint h hJ₀ (α.val + 1) α.isLt| ≤ 2 * δ
  have hpt (p : Fin D) :
      |coarseBump h hJ₀ α δ (SourceLimit.quantCell h D p) -
        (if ((coarseEquiv hJ₀D).symm p).1 = α then (1 : ℝ) else 0)| ≤
      if p ∈ S₁ ∪ S₂ then (1 : ℝ) else 0 := by
    have hval : (SourceLimit.quantCell h D p).val = quant h D p := by
      rw [SourceLimit.quantCell, point_eq h (quant_band h D)]
    by_cases hmem : p ∈ S₁ ∪ S₂
    · rw [if_pos hmem]
      have hbd := coarseBump_bounds h hJ₀ α δ (SourceLimit.quantCell h D p)
      split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [if_neg hmem]
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or, not_le] at hmem
      obtain ⟨hfar1, hfar2⟩ := hmem
      split_ifs with hcell
      · have hq := (oldCell_iff_quant h hJ₀ hJ₀D α p).mp hcell
        have hl : α.val = 0 ∨ coarseEndpoint h hJ₀ α.val α.isLt.le + δ ≤ (SourceLimit.quantCell h D p).val := by
          right; rw [hval]
          rw [abs_of_pos (sub_pos.mpr hq.1)] at hfar1; linarith
        have hr : α.val + 1 = J₀ ∨ (SourceLimit.quantCell h D p).val ≤ coarseEndpoint h hJ₀ (α.val + 1) α.isLt - δ := by
          right; rw [hval]
          rw [abs_of_nonpos (by linarith [hq.2])] at hfar2; linarith
        rw [coarseBump_eq_one_inside h hJ₀ α hδ hl hr]; simp
      · have hnq := mt (oldCell_iff_quant h hJ₀ hJ₀D α p).mpr hcell
        rw [not_and_or] at hnq
        rcases hnq with hle | hgt
        · push_neg at hle
          have h0 : α.val ≠ 0 := by
            intro hzero
            have ha0 : coarseEndpoint h hJ₀ α.val α.isLt.le = -bohrRawRadius l := by
              have : coarseEndpoint h hJ₀ α.val α.isLt.le = coarseEndpoint h hJ₀ 0 (Nat.zero_le J₀) := by congr 1
              rw [this, coarseEndpoint_zero h hJ₀]
            have hq_eq : quant h D p = -bohrRawRadius l :=
              le_antisymm (ha0 ▸ hle) (abs_le.mp (raw_locations h p).1).1
            rw [ha0, hq_eq, sub_self, abs_zero] at hfar1; linarith
          have hx : (SourceLimit.quantCell h D p).val ≤ coarseEndpoint h hJ₀ α.val α.isLt.le - δ := by
            rw [hval]; rw [abs_of_nonpos (by linarith)] at hfar1; linarith
          rw [coarseBump_eq_zero_left h hJ₀ α hδ h0 hx]; simp
        · push_neg at hgt
          have h1 : α.val + 1 ≠ J₀ := by
            intro htop
            have hb0 : coarseEndpoint h hJ₀ (α.val + 1) α.isLt = bohrRawRadius l := by
              have : coarseEndpoint h hJ₀ (α.val + 1) α.isLt = coarseEndpoint h hJ₀ J₀ le_rfl := by congr 1
              rw [this, coarseEndpoint_top h hJ₀]
            have hq_mem : quant h D p ≤ bohrRawRadius l := (abs_le.mp (raw_locations h p).1).2
            linarith [hb0 ▸ hgt]
          have hx : coarseEndpoint h hJ₀ (α.val + 1) α.isLt + δ ≤ (SourceLimit.quantCell h D p).val := by
            rw [hval]; rw [abs_of_pos (sub_pos.mpr hgt)] at hfar2; linarith
          rw [coarseBump_eq_zero_right h hJ₀ α hδ h1 hx]; simp
  dsimp only
  change |(D : ℝ)⁻¹ * ∑ i : Fin D, coarseBump h hJ₀ α δ (SourceLimit.quantCell h D i) - (J₀ : ℝ)⁻¹| ≤ _
  rw [hinv_eq, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hDposR.le)]
  have hsum_le : |∑ p : Fin D, (coarseBump h hJ₀ α δ (SourceLimit.quantCell h D p) -
      if ((coarseEquiv hJ₀D).symm p).1 = α then 1 else 0)| ≤ ((S₁ ∪ S₂).card : ℝ) := by
    calc |∑ p : Fin D, _|
        ≤ ∑ p : Fin D, |coarseBump h hJ₀ α δ (SourceLimit.quantCell h D p) -
            if ((coarseEquiv hJ₀D).symm p).1 = α then 1 else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : Fin D, (if p ∈ S₁ ∪ S₂ then (1 : ℝ) else 0) := Finset.sum_le_sum fun p _ => hpt p
      _ = ((S₁ ∪ S₂).card : ℝ) := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcard_union : ((S₁ ∪ S₂).card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    exact_mod_cast Finset.card_union_le S₁ S₂
  have hc1 := card_quant_in_band_le h hD (coarseEndpoint h hJ₀ α.val α.isLt.le) (by positivity : 0 ≤ 2 * δ)
  have hc2 := card_quant_in_band_le h hD (coarseEndpoint h hJ₀ (α.val + 1) α.isLt) (by positivity : 0 ≤ 2 * δ)
  unfold coarseBandMass
  calc (D : ℝ)⁻¹ * |∑ p : Fin D, _|
      ≤ (D : ℝ)⁻¹ * ((S₁ ∪ S₂).card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hDposR.le)
    _ ≤ (D : ℝ)⁻¹ * ((S₁.card : ℝ) + (S₂.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard_union (inv_nonneg.mpr hDposR.le)
    _ ≤ (D : ℝ)⁻¹ * (((D : ℝ) * (cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le + 2 * δ) -
          cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le - 2 * δ)) + 1) +
        ((D : ℝ) * (cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt + 2 * δ) -
          cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt - 2 * δ)) + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hc1 hc2) (inv_nonneg.mpr hDposR.le)
    _ = (cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le + 2 * δ) -
          cumulative l (coarseEndpoint h hJ₀ α.val α.isLt.le - 2 * δ)) +
        (cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt + 2 * δ) -
          cumulative l (coarseEndpoint h hJ₀ (α.val + 1) α.isLt - 2 * δ)) + 2 / (D : ℝ) := by
        field_simp [hDposR.ne']; ring

/-- Exact degree-2 native coarse moment: `nativeCoarseMoment h hJ₀ [α, β] = J₀⁻²`. -/
theorem nativeCoarseMoment_pair {l : ℝ} (h : 0 < l) {J₀ : ℕ} (hJ₀ : 0 < J₀) (α β : Fin J₀) :
    nativeCoarseMoment h hJ₀ [α, β] = (((J₀ : ℝ)⁻¹ ^ 2 : ℝ) : ℂ) := by
  have h1 := nativeContinuousWordMean_bump_tendsto h hJ₀ [α, β]
  have hint (γ : Fin J₀) : Tendsto (fun n : ℕ =>
      ∫ y, coarseBump h hJ₀ γ (1 / ((n : ℝ) + 1)) y ∂bohrRawQProbabilityMeasure l)
      atTop (𝓝 (J₀ : ℝ)⁻¹) := by
    have hzero : Tendsto (fun n : ℕ => coarseBandMass h hJ₀ γ (2 * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      rw [mul_zero] at h2
      exact (coarseBandMass_tendsto_zero h hJ₀ γ).comp h2
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hzero ε hε] with n hn
    rw [dist_zero_right, Real.norm_of_nonneg (coarseBandMass_nonneg h hJ₀ γ (by positivity))] at hn
    rw [Real.dist_eq]
    exact (coarseBump_integral_sub_inv_le h hJ₀ γ (by positivity)).trans_lt hn
  have h2 : Tendsto (fun n : ℕ =>
      nativeContinuousWordMean h ([α, β].map fun γ => coarseBump h hJ₀ γ (1 / ((n : ℝ) + 1))))
      atTop (𝓝 (((J₀ : ℝ)⁻¹ ^ 2 : ℝ) : ℂ)) := by
    have hmul := (hint α).mul (hint β)
    rw [← sq] at hmul
    have hc := (Complex.continuous_ofReal.tendsto _).comp hmul
    exact hc.congr fun n => (nativeContinuousWordMean_pair h _ _).symm
  exact tendsto_nhds_unique h1 h2

/-- Fixed-stage convergence of discrete coarse moments of `recRef` to `nativeCoarseMoment`
on any supported `ComplexLaboratory`. -/
theorem coarseMoment_recRef_tendsto {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l)
    {J₀ : ℕ} (hJ₀ : 0 < J₀) (αs : List (Fin J₀)) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ (hJ₀D : J₀ ∣ Quenched.dim (L.N j)),
      ‖coarseMoment hJ₀D (recRef l (slot L.cfrozen.toFrozen j)) αs -
        nativeCoarseMoment h hJ₀ αs‖ < ε := by
  intro ε hε
  have hQ_pos : 0 < recRefCeiling l := recRefCeiling_pos h
  let M : ℝ := max 1 (recRefCeiling l)
  have hM_nn : 0 ≤ M := by positivity
  have hzero : Tendsto (fun n : ℕ => M ^ (αs.length - 1) *
      ∑ k : Fin αs.length,
        recRefCeiling l * Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * (1 / ((n : ℝ) + 1)))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    have hsum : Tendsto (fun n : ℕ => ∑ k : Fin αs.length,
        recRefCeiling l * Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * (1 / ((n : ℝ) + 1)))))
        atTop (𝓝 0) := by
      have hterm (k : Fin αs.length) :
          Tendsto (fun n : ℕ => recRefCeiling l *
            Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * (1 / ((n : ℝ) + 1))))) atTop (𝓝 0) := by
        have hb := (coarseBandMass_tendsto_zero h hJ₀ (αs.get k)).comp h1
        have hsq := (Real.continuous_sqrt.tendsto 0).comp hb
        rw [Real.sqrt_zero] at hsq
        simpa using hsq.const_mul (recRefCeiling l)
      simpa using tendsto_finset_sum Finset.univ fun k _ => hterm k
    simpa using hsum.const_mul (M ^ (αs.length - 1))
  obtain ⟨n, hn_band, hn_nat⟩ : ∃ n : ℕ,
      M ^ (αs.length - 1) *
        ∑ k : Fin αs.length,
          recRefCeiling l * Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * (1 / ((n : ℝ) + 1)))) < ε / 4 ∧
      ‖nativeContinuousWordMean h (αs.map fun α => coarseBump h hJ₀ α (1 / ((n : ℝ) + 1))) -
        nativeCoarseMoment h hJ₀ αs‖ < ε / 3 := by
    have h1 := (Metric.tendsto_nhds.mp hzero (ε / 4) (by positivity)).mono fun m hm => by
      rwa [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hM_nn _)
        (Finset.sum_nonneg fun k _ => mul_nonneg hQ_pos.le (Real.sqrt_nonneg _)))] at hm
    have h2 := (Metric.tendsto_nhds.mp (nativeContinuousWordMean_bump_tendsto h hJ₀ αs) (ε / 3) (by positivity)).mono
      fun m hm => by rwa [dist_eq_norm] at hm
    exact (h1.and h2).exists
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have halign := oldLevel_sub_quant_tendsto_zero h L.cfrozen.toFrozen L.size
  have hcont := cavg_recRef_continuous_limit h L.cfrozen (αs.map fun α => coarseBump h hJ₀ α δ)
  have hdim_top : Tendsto (fun j => (Quenched.dim (L.N j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Quenched.increasing L.size).tendsto_atTop
  have hinv_zero : Tendsto (fun j => 2 / (Quenched.dim (L.N j) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hdim_top
  have hbound_lim : Tendsto (fun j => M ^ (αs.length - 1) *
      ∑ k : Fin αs.length,
        recRefCeiling l * Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * δ) +
          2 / (Quenched.dim (L.N j) : ℝ))) atTop
      (𝓝 (M ^ (αs.length - 1) *
        ∑ k : Fin αs.length,
          recRefCeiling l * Real.sqrt (coarseBandMass h hJ₀ (αs.get k) (2 * δ)))) := by
    refine Tendsto.const_mul _ (tendsto_finset_sum _ fun k _ => Tendsto.const_mul _ ?_)
    have hadd := (tendsto_const_nhds (x := coarseBandMass h hJ₀ (αs.get k) (2 * δ))).add hinv_zero
    rw [add_zero] at hadd
    exact (Real.continuous_sqrt.tendsto _).comp hadd
  filter_upwards [halign.eventually (Iic_mem_nhds (show 0 < δ / 2 by positivity)),
    Metric.tendsto_nhds.mp hcont (ε / 3) (by positivity),
    hbound_lim.eventually (Iio_mem_nhds (lt_trans hn_band (by linarith : ε / 4 < ε / 3)))] with
    j hj_align hj_cont hj_bd hJ₀D
  have hD : 0 < Quenched.dim (L.N j) := by simp
  have hsub := coarseMoment_recRef_sub_bump_le h hD hJ₀ hJ₀D (slot L.cfrozen.toFrozen j) αs hδ hj_align
  rw [dist_eq_norm] at hj_cont
  have ht1 : ‖coarseMoment hJ₀D (recRef l (slot L.cfrozen.toFrozen j)) αs -
      nativeCoarseMoment h hJ₀ αs‖ ≤
      ‖coarseMoment hJ₀D (recRef l (slot L.cfrozen.toFrozen j)) αs -
        cavg (fieldWord h (slot L.cfrozen.toFrozen j) (recRef l (slot L.cfrozen.toFrozen j))
          (αs.map fun α => coarseBump h hJ₀ α δ))‖ +
      ‖cavg (fieldWord h (slot L.cfrozen.toFrozen j) (recRef l (slot L.cfrozen.toFrozen j))
          (αs.map fun α => coarseBump h hJ₀ α δ)) -
        nativeContinuousWordMean h (αs.map fun α => coarseBump h hJ₀ α δ)‖ +
      ‖nativeContinuousWordMean h (αs.map fun α => coarseBump h hJ₀ α δ) -
        nativeCoarseMoment h hJ₀ αs‖ := by
    have ha := norm_sub_le_norm_sub_add_norm_sub
      (coarseMoment hJ₀D (recRef l (slot L.cfrozen.toFrozen j)) αs)
      (cavg (fieldWord h (slot L.cfrozen.toFrozen j) (recRef l (slot L.cfrozen.toFrozen j))
        (αs.map fun α => coarseBump h hJ₀ α δ)))
      (nativeCoarseMoment h hJ₀ αs)
    have hb := norm_sub_le_norm_sub_add_norm_sub
      (cavg (fieldWord h (slot L.cfrozen.toFrozen j) (recRef l (slot L.cfrozen.toFrozen j))
        (αs.map fun α => coarseBump h hJ₀ α δ)))
      (nativeContinuousWordMean h (αs.map fun α => coarseBump h hJ₀ α δ))
      (nativeCoarseMoment h hJ₀ αs)
    linarith
  linarith

/-- Exact algebraic identity: for Hermitian `Q`, `D⁻¹ ‖Q_{αβ}‖_HS²` is the degree-2 coarse moment
`coarseMoment hJ₀D Q [α, β]`. -/
theorem coarseBlock_mass_div_D_eq_coarseMoment {D J₀ : ℕ} (hJ₀D : J₀ ∣ D)
    {Q : Coupling D} (hQ : Q.IsHermitian) (α β : Fin J₀) :
    ((Joint.mass (coarseBlock hJ₀D Q α β) / (D : ℝ) : ℝ) : ℂ) = coarseMoment hJ₀D Q [α, β] := by
  have htr : ((Joint.mass (coarseBlock hJ₀D Q α β) : ℝ) : ℂ) =
      (listWordProd Q ([α, β].map (oldBlockProj hJ₀D))).trace := by
    have hhm : (coarseBlock hJ₀D Q α β * (coarseBlock hJ₀D Q α β)ᴴ).trace.im = 0 := by
      have hh : (coarseBlock hJ₀D Q α β * (coarseBlock hJ₀D Q α β)ᴴ).IsHermitian := by
        change (coarseBlock hJ₀D Q α β * (coarseBlock hJ₀D Q α β)ᴴ)ᴴ = _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      have hconj : star (coarseBlock hJ₀D Q α β * (coarseBlock hJ₀D Q α β)ᴴ).trace =
          (coarseBlock hJ₀D Q α β * (coarseBlock hJ₀D Q α β)ᴴ).trace := by
        rw [← Matrix.trace_conjTranspose, hh.eq]
      simpa [Complex.star_def, Complex.conj_eq_iff_im] using hconj
    have hm_eq : ((Joint.mass (coarseBlock hJ₀D Q α β) : ℝ) : ℂ) =
        (coarseBlock hJ₀D Q α β * (coarseBlock hJ₀D Q α β)ᴴ).trace := by
      apply Complex.ext <;> simp [Joint.mass, Joint.gram, hhm]
    rw [hm_eq]
    have hprod_eq : listWordProd Q ([α, β].map (oldBlockProj hJ₀D)) =
        (oldBlockProj hJ₀D α * Q) * (oldBlockProj hJ₀D β * Q) := by
      simp [listWordProd]
    rw [hprod_eq, Matrix.trace, Matrix.trace]
    simp only [Matrix.diag_apply]
    have hmul_lhs (i : Fin (D / J₀)) :
        (coarseBlock hJ₀D Q α β * (coarseBlock hJ₀D Q α β)ᴴ) i i =
          ∑ j : Fin (D / J₀), Q (coarseEquiv hJ₀D (α, i)) (coarseEquiv hJ₀D (β, j)) *
            star (Q (coarseEquiv hJ₀D (α, i)) (coarseEquiv hJ₀D (β, j))) := by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, coarseBlock]
    have hmul_rhs (p : Fin D) :
        ((oldBlockProj hJ₀D α * Q) * (oldBlockProj hJ₀D β * Q)) p p =
          ∑ k : Fin D, (oldBlockProj hJ₀D α * Q) p k * (oldBlockProj hJ₀D β * Q) k p := by
      rw [Matrix.mul_apply]
    simp_rw [hmul_lhs, hmul_rhs]
    rw [← (coarseEquiv hJ₀D).sum_comp]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (coarseEquiv hJ₀D).sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single β]
      · refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : (oldBlockProj hJ₀D α * Q) (coarseEquiv hJ₀D (α, i)) (coarseEquiv hJ₀D (β, j)) =
            Q (coarseEquiv hJ₀D (α, i)) (coarseEquiv hJ₀D (β, j)) := by
          simp [oldBlockProj, Matrix.diagonal_mul]
        have h2 : (oldBlockProj hJ₀D β * Q) (coarseEquiv hJ₀D (β, j)) (coarseEquiv hJ₀D (α, i)) =
            star (Q (coarseEquiv hJ₀D (α, i)) (coarseEquiv hJ₀D (β, j))) := by
          have hh := congrArg (fun M : Coupling D => M (coarseEquiv hJ₀D (β, j)) (coarseEquiv hJ₀D (α, i))) hQ.eq
          simp only [Matrix.conjTranspose_apply] at hh
          rw [oldBlockProj, Matrix.diagonal_mul]
          simp [hh]
        rw [h1, h2]
      · intro γ _ hγ
        refine Finset.sum_eq_zero fun j _ => ?_
        have h2 : (oldBlockProj hJ₀D β * Q) (coarseEquiv hJ₀D (γ, j)) (coarseEquiv hJ₀D (α, i)) = 0 := by
          rw [oldBlockProj, Matrix.diagonal_mul]; simp [hγ]
        rw [h2, mul_zero]
      · intro hβ; exact (hβ (Finset.mem_univ _)).elim
    · intro γ _ hγ
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
      have h1 : (oldBlockProj hJ₀D α * Q) (coarseEquiv hJ₀D (γ, i)) k = 0 := by
        rw [oldBlockProj, Matrix.diagonal_mul]; simp [hγ]
      rw [h1, zero_mul]
    · intro hα; exact (hα (Finset.mem_univ _)).elim
  unfold coarseMoment
  rw [Complex.ofReal_div, Complex.ofReal_natCast, htr, div_eq_inv_mul]

/-- Every coarse diagonal block of `recRef` has zero trace (since `recRef` is hollow). -/
theorem recRef_diagBlock_trace_zero {l : ℝ} (h : 0 < l) {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (R : Reference D)
    (α : Fin J₀) : (coarseBlock hJ₀D (recRef l R) α α).trace = 0 := by
  rw [Matrix.trace]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Matrix.diag_apply, coarseBlock, Matrix.of_apply]
  exact recRef_diag_zero h R _

/-- Fixed-stage convergence `D⁻¹ ‖Q̃_{αβ}‖_HS² → J₀⁻²` for every coarse block `(α, β)`. -/
theorem coarseBlock_recRef_mass_div_D_tendsto {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l)
    {J₀ : ℕ} (hJ₀ : 0 < J₀) (α β : Fin J₀) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ (hJ₀D : J₀ ∣ Quenched.dim (L.N j)),
      |Joint.mass (coarseBlock hJ₀D (recRef l (slot L.cfrozen.toFrozen j)) α β) /
          (Quenched.dim (L.N j) : ℝ) - (J₀ : ℝ)⁻¹ ^ 2| < ε := by
  intro ε hε
  filter_upwards [coarseMoment_recRef_tendsto h L hJ₀ [α, β] ε hε] with j hj hJ₀D
  have h1 := hj hJ₀D
  rw [← coarseBlock_mass_div_D_eq_coarseMoment hJ₀D (recRef_isHermitian h _) α β,
    nativeCoarseMoment_pair h hJ₀ α β, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
  exact h1

/-- Exact symmetric block calibration factor
`t_{αβ} = √((n₀² - δ_{αβ}) / (D · ‖Q_{αβ}‖_HS²))` (`1` if denominator is nonpositive). -/
def calScale {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (Q : Coupling D) (α β : Fin J₀) : ℝ :=
  if 0 < (D : ℝ) * Joint.mass (coarseBlock hJ₀D Q α β) then
    Real.sqrt ((((D / J₀ : ℕ) : ℝ) ^ 2 - (if α = β then 1 else 0)) /
      ((D : ℝ) * Joint.mass (coarseBlock hJ₀D Q α β)))
  else 1

theorem calScale_symm {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) {Q : Coupling D} (hQ : Q.IsHermitian)
    (α β : Fin J₀) : calScale hJ₀D Q α β = calScale hJ₀D Q β α := by
  have hblk : coarseBlock hJ₀D Q β α = (coarseBlock hJ₀D Q α β)ᴴ := by
    ext j i
    have hh := congrArg (fun M : Coupling D => M (coarseEquiv hJ₀D (β, j)) (coarseEquiv hJ₀D (α, i))) hQ.eq.symm
    simpa [coarseBlock, Matrix.conjTranspose_apply] using hh
  have hmass : Joint.mass (coarseBlock hJ₀D Q β α) = Joint.mass (coarseBlock hJ₀D Q α β) := by
    rw [hblk, ← hsNorm_sq_eq_mass, hsNorm_conjTranspose, hsNorm_sq_eq_mass]
  unfold calScale
  rw [hmass]
  by_cases hαβ : α = β <;> simp [hαβ, eq_comm (a := β)]

/-- Coarse block-rescaled reference matrix `(Q₀)_{(α,i),(β,j)} = t_{αβ} Q_{(α,i),(β,j)}`. -/
def calRef {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (Q : Coupling D) : Coupling D :=
  (Matrix.of fun p q : Fin J₀ × Fin (D / J₀) =>
    ((calScale hJ₀D Q p.1 q.1 : ℝ) : ℂ) * Q (coarseEquiv hJ₀D p) (coarseEquiv hJ₀D q)).submatrix
      (coarseEquiv hJ₀D).symm (coarseEquiv hJ₀D).symm

theorem calRef_isHermitian {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) {Q : Coupling D} (hQ : Q.IsHermitian) :
    (calRef hJ₀D Q).IsHermitian := by
  unfold calRef
  refine Matrix.IsHermitian.submatrix ?_ (coarseEquiv hJ₀D).symm
  ext p q
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, StarMul.star_mul, Complex.star_def,
    Complex.conj_ofReal]
  have hh := congrArg (fun M : Coupling D => M (coarseEquiv hJ₀D p) (coarseEquiv hJ₀D q)) hQ.eq
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at hh
  rw [hh, calScale_symm hJ₀D hQ q.1 p.1, mul_comm]

theorem calRef_coarseBlock {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (Q : Coupling D) (α β : Fin J₀) :
    coarseBlock hJ₀D (calRef hJ₀D Q) α β =
      ((calScale hJ₀D Q α β : ℝ) : ℂ) • coarseBlock hJ₀D Q α β := by
  ext i j
  simp [coarseBlock, calRef]

theorem calRef_diagBlock_trace_zero {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (Q : Coupling D) (α : Fin J₀)
    (htr : (coarseBlock hJ₀D Q α α).trace = 0) :
    (coarseBlock hJ₀D (calRef hJ₀D Q) α α).trace = 0 := by
  rw [calRef_coarseBlock, Matrix.trace_smul, htr, smul_zero]

/-- Exact coarse-block calibration `CoarseBlockCalibrated hJ₀D (calRef hJ₀D Q)` whenever every
coarse block has positive mass and `2 ≤ D / J₀`. -/
theorem calRef_coarseBlockCalibrated {D J₀ : ℕ} (hD : 0 < D) (hJ₀D : J₀ ∣ D)
    (hn₀ : 2 ≤ D / J₀) {Q : Coupling D} (hQ : Q.IsHermitian)
    (htr : ∀ α : Fin J₀, (coarseBlock hJ₀D Q α α).trace = 0)
    (hpos : ∀ α β : Fin J₀, 0 < Joint.mass (coarseBlock hJ₀D Q α β)) :
    CoarseBlockCalibrated hJ₀D (calRef hJ₀D Q) := by
  refine ⟨calRef_isHermitian hJ₀D hQ, fun α => calRef_diagBlock_trace_zero hJ₀D Q α (htr α), ?_⟩
  intro α β
  rw [calRef_coarseBlock]
  have hms_smul : ∀ (r : ℝ) (M : Matrix (Fin (D / J₀)) (Fin (D / J₀)) ℂ),
      Joint.mass ((r : ℂ) • M) = r ^ 2 * Joint.mass M := fun r M => by
    rw [← hsNorm_sq_eq_mass, ← hsNorm_sq_eq_mass, hsNorm_sq_eq_sum, hsNorm_sq_eq_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_ofReal, sq]
  rw [hms_smul]
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hden : 0 < (D : ℝ) * Joint.mass (coarseBlock hJ₀D Q α β) := mul_pos hDposR (hpos α β)
  have hnum_nn : 0 ≤ ((D / J₀ : ℕ) : ℝ) ^ 2 - (if α = β then 1 else 0) := by
    have hnR : (2 : ℝ) ≤ ((D / J₀ : ℕ) : ℝ) := by exact_mod_cast hn₀
    split_ifs <;> nlinarith
  unfold calScale
  rw [if_pos hden, Real.sq_sqrt (div_nonneg hnum_nn hden.le)]
  have hmp : Joint.mass (coarseBlock hJ₀D Q α β) ≠ 0 := (hpos α β).ne'
  field_simp [hDposR.ne', hmp]

/-- Operator-norm perturbation bound for coarse block rescaling via `WallFactory.schurMul_opNorm_le`. -/
theorem calRef_sub_opNorm_le {D J₀ : ℕ} (hJ₀D : J₀ ∣ D) (Q : Coupling D)
    {B : ℝ} (hB : 0 ≤ B) (hscale : ∀ α β : Fin J₀, |calScale hJ₀D Q α β - 1| ≤ B) :
    ‖calRef hJ₀D Q - Q‖ ≤ (J₀ : ℝ) * B * ‖Q‖ := by
  let e : (Σ _α : Fin J₀, Fin (D / J₀)) ≃ Fin D :=
    (Equiv.sigmaEquivProd (Fin J₀) (Fin (D / J₀))).trans (coarseEquiv hJ₀D)
  let A : Matrix (Σ _α : Fin J₀, Fin (D / J₀)) (Σ _α : Fin J₀, Fin (D / J₀)) ℂ := Q.submatrix e e
  have hsub_eq : (calRef hJ₀D Q - Q).submatrix e e =
      schurMul (fun α β => (((calScale hJ₀D Q α β - 1 : ℝ) : ℂ))) A := by
    ext ⟨α, i⟩ ⟨β, j⟩
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, calRef, schurMul, Matrix.of_apply, A, e,
      Equiv.trans_apply, Equiv.sigmaEquivProd_apply, Equiv.symm_apply_apply]
    push_cast; ring
  have h1 : ‖calRef hJ₀D Q - Q‖ = ‖(calRef hJ₀D Q - Q).submatrix e e‖ :=
    (l2_opNorm_submatrix_equiv e (calRef hJ₀D Q - Q)).symm
  have h2 : ‖A‖ = ‖Q‖ := l2_opNorm_submatrix_equiv e Q
  rw [h1, hsub_eq, ← h2]
  have hsc := schurMul_opNorm_le (E := fun _ : Fin J₀ => Fin (D / J₀))
    (fun α β => (((calScale hJ₀D Q α β - 1 : ℝ) : ℂ))) hB
    (fun α β => by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact hscale α β) A
  simpa [Fintype.card_fin] using hsc

/-- Fixed-stage convergence `calScale → 1` and eventual positivity of every coarse block mass. -/
theorem calScale_tendsto_one {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l)
    {J₀ : ℕ} (hJ₀ : 0 < J₀) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ (hJ₀D : J₀ ∣ Quenched.dim (L.N j)),
      (∀ α β : Fin J₀, 0 < Joint.mass (coarseBlock hJ₀D (recRef l (slot L.cfrozen.toFrozen j)) α β)) ∧
      (∀ α β : Fin J₀, |calScale hJ₀D (recRef l (slot L.cfrozen.toFrozen j)) α β - 1| < ε) := by
  intro ε hε
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hJ2_pos : (0 : ℝ) < (J₀ : ℝ)⁻¹ ^ 2 := by positivity
  -- Use continuity of `x ↦ √x` at `x = 1`
  have hsqrt_cont : Tendsto (fun r : ℝ => Real.sqrt r) (𝓝 1) (𝓝 1) := by
    simpa using Real.continuous_sqrt.tendsto 1
  obtain ⟨η, hη, hη_spec⟩ := Metric.tendsto_nhds_nhds.mp hsqrt_cont ε hε
  have hη1 : 0 < min η (1 / 2) := lt_min hη (by norm_num)
  let δm : ℝ := (min η (1 / 2) / 4) * (J₀ : ℝ)⁻¹ ^ 2
  have hδm : 0 < δm := by positivity
  have hall_mass : ∀ᶠ j in atTop, ∀ (hJ₀D : J₀ ∣ Quenched.dim (L.N j)),
      ∀ α β : Fin J₀,
        |Joint.mass (coarseBlock hJ₀D (recRef l (slot L.cfrozen.toFrozen j)) α β) /
          (Quenched.dim (L.N j) : ℝ) - (J₀ : ℝ)⁻¹ ^ 2| < δm := by
    have hfin : ∀ᶠ j in atTop, ∀ p : Fin J₀ × Fin J₀, ∀ (hJ₀D : J₀ ∣ Quenched.dim (L.N j)),
        |Joint.mass (coarseBlock hJ₀D (recRef l (slot L.cfrozen.toFrozen j)) p.1 p.2) /
          (Quenched.dim (L.N j) : ℝ) - (J₀ : ℝ)⁻¹ ^ 2| < δm :=
      Filter.eventually_all.mpr fun p => coarseBlock_recRef_mass_div_D_tendsto h L hJ₀ p.1 p.2 δm hδm
    exact hfin.mono fun j hj hJ₀D α β => hj (α, β) hJ₀D
  have hdim_top : Tendsto (fun j => (Quenched.dim (L.N j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Quenched.increasing L.size).tendsto_atTop
  have hinv2_zero : Tendsto (fun j => 1 / (Quenched.dim (L.N j) : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Tendsto.atTop_mul_atTop₀ hdim_top hdim_top |>.congr fun j => (sq _).symm)
  filter_upwards [hall_mass, hinv2_zero.eventually (Iio_mem_nhds hδm)] with j hj_mass hj_D2 hJ₀D
  have hD : 0 < Quenched.dim (L.N j) := by simp
  have hDposR : (0 : ℝ) < (Quenched.dim (L.N j) : ℝ) := Nat.cast_pos.mpr hD
  have hpos : ∀ α β : Fin J₀, 0 < Joint.mass (coarseBlock hJ₀D (recRef l (slot L.cfrozen.toFrozen j)) α β) := by
    intro α β
    have hm := hj_mass hJ₀D α β
    have hδ_lt : δm < (J₀ : ℝ)⁻¹ ^ 2 := by
      dsimp only [δm]
      have : min η (1 / 2) / 4 < 1 := by linarith [min_le_right η (1 / 2)]
      nlinarith
    have hdiv_pos : 0 < Joint.mass (coarseBlock hJ₀D (recRef l (slot L.cfrozen.toFrozen j)) α β) /
        (Quenched.dim (L.N j) : ℝ) := by
      linarith [(abs_lt.mp hm).1]
    exact (div_pos_iff_of_pos_right hDposR).mp hdiv_pos
  refine ⟨hpos, fun α β => ?_⟩
  let D : ℝ := (Quenched.dim (L.N j) : ℝ)
  let m : ℝ := Joint.mass (coarseBlock hJ₀D (recRef l (slot L.cfrozen.toFrozen j)) α β)
  have hD_ne : D ≠ 0 := hDposR.ne'
  have hm_pos : 0 < m := hpos α β
  have hden : 0 < D * m := mul_pos hDposR hm_pos
  have hn₀R : ((Quenched.dim (L.N j) / J₀ : ℕ) : ℝ) = D / (J₀ : ℝ) := by
    have heq : J₀ * (Quenched.dim (L.N j) / J₀) = Quenched.dim (L.N j) := Nat.mul_div_cancel' hJ₀D
    have hR : (J₀ : ℝ) * ((Quenched.dim (L.N j) / J₀ : ℕ) : ℝ) = D := by
      dsimp only [D]; exact_mod_cast heq
    rw [eq_div_iff hJ₀p.ne', mul_comm]; exact hR
  let ratio : ℝ := ((((Quenched.dim (L.N j) / J₀ : ℕ) : ℝ) ^ 2 - (if α = β then 1 else 0)) / (D * m))
  have hcal : calScale hJ₀D (recRef l (slot L.cfrozen.toFrozen j)) α β = Real.sqrt ratio := by
    unfold calScale; rw [if_pos hden]
  rw [hcal]
  have hratio_eq : ratio = ((J₀ : ℝ)⁻¹ ^ 2 - (if α = β then 1 else 0) / D ^ 2) / (m / D) := by
    dsimp only [ratio]
    rw [hn₀R, div_pow]
    field_simp [hD_ne, hm_pos.ne', hJ₀p.ne']
  have hnum_diff : |((J₀ : ℝ)⁻¹ ^ 2 - (if α = β then 1 else 0) / D ^ 2) - (J₀ : ℝ)⁻¹ ^ 2| < δm := by
    rw [sub_sub_cancel_left, abs_neg]
    split_ifs
    · rw [abs_of_pos (show 0 < 1 / D ^ 2 by positivity)]
      exact hj_D2
    · simpa using hδm
  have hden_diff : |m / D - (J₀ : ℝ)⁻¹ ^ 2| < δm := hj_mass hJ₀D α β
  have hden_lb : (1 / 2) * (J₀ : ℝ)⁻¹ ^ 2 < m / D := by
    have hδ_le : δm ≤ (1 / 8) * (J₀ : ℝ)⁻¹ ^ 2 := by
      dsimp only [δm]
      have : min η (1 / 2) / 4 ≤ 1 / 8 := by linarith [min_le_right η (1 / 2)]
      nlinarith
    linarith [(abs_lt.mp hden_diff).1]
  have hratio_dist : |ratio - 1| < η := by
    rw [hratio_eq]
    have hmd_pos : 0 < m / D := div_pos hm_pos hDposR
    have hsub : ((J₀ : ℝ)⁻¹ ^ 2 - (if α = β then 1 else 0) / D ^ 2) / (m / D) - 1 =
        (((J₀ : ℝ)⁻¹ ^ 2 - (if α = β then 1 else 0) / D ^ 2 - (J₀ : ℝ)⁻¹ ^ 2) -
          (m / D - (J₀ : ℝ)⁻¹ ^ 2)) / (m / D) := by
      field_simp [hmd_pos.ne', hD_ne, hm_pos.ne', hJ₀p.ne']; ring
    rw [hsub, abs_div, abs_of_pos hmd_pos]
    have htop : |((J₀ : ℝ)⁻¹ ^ 2 - (if α = β then 1 else 0) / D ^ 2 - (J₀ : ℝ)⁻¹ ^ 2) -
        (m / D - (J₀ : ℝ)⁻¹ ^ 2)| < 2 * δm := by
      have ht := abs_sub ((J₀ : ℝ)⁻¹ ^ 2 - (if α = β then 1 else 0) / D ^ 2 - (J₀ : ℝ)⁻¹ ^ 2)
        (m / D - (J₀ : ℝ)⁻¹ ^ 2)
      linarith
    calc _ < (2 * δm) / (m / D) := div_lt_div_of_pos_right htop hmd_pos
      _ ≤ (2 * δm) / ((1 / 2) * (J₀ : ℝ)⁻¹ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_lb.le
      _ = min η (1 / 2) := by
          dsimp only [δm]; field_simp [hJ2_pos.ne']; ring
      _ ≤ η := min_le_left _ _
  have hspec := hη_spec (show dist ratio 1 < η by rwa [Real.dist_eq])
  rwa [Real.dist_eq] at hspec

/-- Fixed-stage eventual admission of exact block calibration (`CoarseBlockCalibrated`,
`J₀² max |t_{αβ} - 1| ≤ J₀⁻¹`, `‖Q₀ - Q̃‖ ≤ Q_* / J₀`, and `‖Q₀‖ ≤ 2 Q_*`). -/
theorem calRef_eventually_calibrated {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l)
    {J₀ : ℕ} (hJ₀ : 0 < J₀) :
    ∀ᶠ j in atTop, ∀ (hJ₀D : J₀ ∣ Quenched.dim (L.N j)),
      let Qtilde := recRef l (slot L.cfrozen.toFrozen j)
      let Q₀ := calRef hJ₀D Qtilde
      (∀ α β : Fin J₀, 0 < Joint.mass (coarseBlock hJ₀D Qtilde α β)) ∧
      (∀ α β : Fin J₀, (J₀ : ℝ) ^ 2 * |calScale hJ₀D Qtilde α β - 1| ≤ (J₀ : ℝ)⁻¹) ∧
      CoarseBlockCalibrated hJ₀D Q₀ ∧
      ‖Q₀ - Qtilde‖ ≤ recRefCeiling l / (J₀ : ℝ) ∧
      ‖Q₀‖ ≤ 2 * recRefCeiling l := by
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  have hJ₀1 : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀
  have hε : 0 < ((J₀ : ℝ) ^ 3)⁻¹ := by positivity
  have hdim_top := (Quenched.increasing L.size).tendsto_atTop
  filter_upwards [calScale_tendsto_one h L hJ₀ ((J₀ : ℝ) ^ 3)⁻¹ hε,
    hdim_top.eventually (eventually_ge_atTop (2 * J₀))] with j hj hD_ge hJ₀D
  obtain ⟨hpos, hscale⟩ := hj hJ₀D
  have hD : 0 < Quenched.dim (L.N j) := by simp
  have hn₀ : 2 ≤ Quenched.dim (L.N j) / J₀ :=
    (Nat.le_div_iff_mul_le hJ₀).mpr hD_ge
  let Qtilde := recRef l (slot L.cfrozen.toFrozen j)
  let Q₀ := calRef hJ₀D Qtilde
  have hJ2 : ∀ α β : Fin J₀, (J₀ : ℝ) ^ 2 * |calScale hJ₀D Qtilde α β - 1| ≤ (J₀ : ℝ)⁻¹ := by
    intro α β
    have h1 := (hscale α β).le
    have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (J₀ : ℝ))
    refine hmul.trans_eq ?_
    field_simp [hJ₀p.ne']
  have hcal : CoarseBlockCalibrated hJ₀D Q₀ :=
    calRef_coarseBlockCalibrated hD hJ₀D hn₀ (recRef_isHermitian h _)
      (recRef_diagBlock_trace_zero h hJ₀D _) hpos
  have hdiff : ‖Q₀ - Qtilde‖ ≤ recRefCeiling l / (J₀ : ℝ) := by
    have hB : ∀ α β : Fin J₀, |calScale hJ₀D Qtilde α β - 1| ≤ ((J₀ : ℝ) ^ 3)⁻¹ :=
      fun α β => (hscale α β).le
    have h1 := calRef_sub_opNorm_le hJ₀D Qtilde (by positivity) hB
    have h2 : (J₀ : ℝ) * ((J₀ : ℝ) ^ 3)⁻¹ * ‖Qtilde‖ ≤ (J₀ : ℝ)⁻¹ * recRefCeiling l := by
      have hJ3 : (J₀ : ℝ) * ((J₀ : ℝ) ^ 3)⁻¹ ≤ (J₀ : ℝ)⁻¹ := by
        rw [show (J₀ : ℝ) * ((J₀ : ℝ) ^ 3)⁻¹ = ((J₀ : ℝ) ^ 2)⁻¹ by field_simp [hJ₀p.ne']]
        exact inv_anti₀ hJ₀p (by nlinarith)
      exact mul_le_mul hJ3 (recRef_opNorm_le h _) (norm_nonneg _) (inv_nonneg.mpr hJ₀p.le)
    exact (h1.trans h2).trans_eq (by ring)
  have hnorm : ‖Q₀‖ ≤ 2 * recRefCeiling l := by
    have h1 : ‖Q₀‖ ≤ ‖Q₀ - Qtilde‖ + ‖Qtilde‖ := by
      simpa using norm_add_le (Q₀ - Qtilde) Qtilde
    have h2 : recRefCeiling l / (J₀ : ℝ) ≤ recRefCeiling l :=
      div_le_self (recRefCeiling_pos h).le hJ₀1
    linarith [recRef_opNorm_le h (slot L.cfrozen.toFrozen j)]
  exact ⟨hpos, hJ2, hcal, hdiff, hnorm⟩

/-- Fixed-stage convergence of all calibrated coarse complex word moments to `nativeCoarseMoment`. -/
theorem coarseMoment_calRef_tendsto {l : ℝ} (h : 0 < l) (L : ComplexLaboratory l)
    {J₀ : ℕ} (hJ₀ : 0 < J₀) (αs : List (Fin J₀)) :
    ∀ ε > 0, ∀ᶠ j in atTop, ∀ (hJ₀D : J₀ ∣ Quenched.dim (L.N j)),
      ‖coarseMoment hJ₀D (calRef hJ₀D (recRef l (slot L.cfrozen.toFrozen j))) αs -
        nativeCoarseMoment h hJ₀ αs‖ < ε := by
  intro ε hε
  have hQ_pos : 0 < recRefCeiling l := recRefCeiling_pos h
  have hJ₀p : (0 : ℝ) < (J₀ : ℝ) := Nat.cast_pos.mpr hJ₀
  let M : ℝ := max 1 (2 * recRefCeiling l)
  have hM_nn : 0 ≤ M := by positivity
  let C : ℝ := M ^ (αs.length - 1) * ((αs.length : ℝ) + 1) * (J₀ : ℝ) * recRefCeiling l
  have hC_pos : 0 < C := by positivity
  let η : ℝ := min 1 (ε / (2 * C))
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  filter_upwards [coarseMoment_recRef_tendsto h L hJ₀ αs (ε / 2) (by positivity),
    calScale_tendsto_one h L hJ₀ (η / (J₀ : ℝ)) (by positivity)] with j hj_rec hj_sc hJ₀D
  let R := slot L.cfrozen.toFrozen j
  let D := Quenched.dim (L.N j)
  let Qtilde := recRef l R
  let Q₀ := calRef hJ₀D Qtilde
  have hsc := (hj_sc hJ₀D).2
  have hdiff_op : ‖Q₀ - Qtilde‖ ≤ η * recRefCeiling l := by
    have h1 := calRef_sub_opNorm_le hJ₀D Qtilde (by positivity : 0 ≤ η / (J₀ : ℝ))
      (fun α β => (hsc α β).le)
    have h2 : (J₀ : ℝ) * (η / (J₀ : ℝ)) * ‖Qtilde‖ ≤ η * recRefCeiling l := by
      rw [mul_div_cancel₀ _ hJ₀p.ne']
      exact mul_le_mul_of_nonneg_left (recRef_opNorm_le h R) hη.le
    exact h1.trans h2
  have hQ0_norm : ‖Q₀‖ ≤ 2 * recRefCeiling l := by
    have h1 : ‖Q₀‖ ≤ ‖Q₀ - Qtilde‖ + ‖Qtilde‖ := by simpa using norm_add_le (Q₀ - Qtilde) Qtilde
    have hη1 : η ≤ 1 := min_le_left _ _
    have h2 : η * recRefCeiling l ≤ recRefCeiling l := by nlinarith
    linarith [recRef_opNorm_le h R]
  let As : List (Coupling D) := αs.map fun α => oldBlockProj hJ₀D α * Q₀
  let Bs : List (Coupling D) := αs.map fun α => oldBlockProj hJ₀D α * Qtilde
  have hcmA : coarseMoment hJ₀D Q₀ αs = cavg As.prod := by
    unfold coarseMoment cavg As; rw [div_eq_inv_mul]; congr 2
    clear hdiff_op hQ0_norm hj_rec hj_sc hsc hM_nn M C hC_pos η hη Bs
    induction αs with
    | nil => simp [listWordProd]
    | cons α rest ih => simp only [List.map_cons, listWordProd, List.prod_cons, ih, Matrix.mul_assoc]
  have hcmB : coarseMoment hJ₀D Qtilde αs = cavg Bs.prod := by
    unfold coarseMoment cavg Bs; rw [div_eq_inv_mul]; congr 2
    clear hdiff_op hQ0_norm hj_rec hj_sc hsc hM_nn M C hC_pos η hη As hcmA
    induction αs with
    | nil => simp [listWordProd]
    | cons α rest ih => simp only [List.map_cons, listWordProd, List.prod_cons, ih, Matrix.mul_assoc]
  have hlen : As.length = Bs.length := by simp [As, Bs]
  have hA : ∀ X ∈ As, ‖X‖ ≤ M := by
    intro X hX; obtain ⟨α, _, rfl⟩ := List.mem_map.mp hX
    refine ((Matrix.l2_opNorm_mul _ _).trans ?_).trans (le_max_right 1 _)
    simpa using mul_le_mul (oldBlockProj_opNorm_le hJ₀D α) hQ0_norm (norm_nonneg _) zero_le_one
  have hB : ∀ Y ∈ Bs, ‖Y‖ ≤ M := by
    intro Y hY; obtain ⟨α, _, rfl⟩ := List.mem_map.mp hY
    refine ((Matrix.l2_opNorm_mul _ _).trans ?_).trans (le_max_right 1 _)
    have hQt2 : ‖Qtilde‖ ≤ 2 * recRefCeiling l := by linarith [recRef_opNorm_le h R]
    simpa using mul_le_mul (oldBlockProj_opNorm_le hJ₀D α) hQt2 (norm_nonneg _) zero_le_one
  have htele := cavg_list_prod_sub_le As Bs hlen hM_nn hA hB
  rw [← hcmA, ← hcmB] at htele
  have hlenA : As.length = αs.length := by simp [As]
  have hcal_diff : ‖coarseMoment hJ₀D Q₀ αs - coarseMoment hJ₀D Qtilde αs‖ < ε / 2 := by
    refine htele.trans_lt ?_
    rw [show M ^ (As.length - 1) = M ^ (αs.length - 1) by rw [hlenA]]
    have hterm : ∀ k : Fin As.length,
        Real.sqrt (squaredHS (As.get k - Bs.get (k.cast hlen))) ≤ η * recRefCeiling l := by
      intro k
      have hk_eq : As.get k - Bs.get (k.cast hlen) =
          oldBlockProj hJ₀D (αs.get (k.cast hlenA)) * (Q₀ - Qtilde) := by
        simp [As, Bs, Matrix.mul_sub]
      rw [hk_eq]
      have hnorm_k : ‖oldBlockProj hJ₀D (αs.get (k.cast hlenA)) * (Q₀ - Qtilde)‖ ≤ η * recRefCeiling l := by
        refine (Matrix.l2_opNorm_mul _ _).trans ?_
        simpa using mul_le_mul (oldBlockProj_opNorm_le hJ₀D _) hdiff_op (norm_nonneg _) zero_le_one
      exact (Real.sqrt_le_sqrt (squaredHS_le_opNorm_sq _)).trans
        ((Real.sqrt_sq (norm_nonneg _)).le.trans hnorm_k)
    have hsum : ∑ k : Fin As.length, Real.sqrt (squaredHS (As.get k - Bs.get (k.cast hlen))) ≤
        (αs.length : ℝ) * (η * recRefCeiling l) := by
      calc ∑ k : Fin As.length, _
          ≤ ∑ _k : Fin As.length, (η * recRefCeiling l) := Finset.sum_le_sum fun k _ => hterm k
        _ = (As.length : ℝ) * (η * recRefCeiling l) := by simp
        _ = (αs.length : ℝ) * (η * recRefCeiling l) := by rw [hlenA]
    have h1 : M ^ (αs.length - 1) * ∑ k : Fin As.length,
        Real.sqrt (squaredHS (As.get k - Bs.get (k.cast hlen))) ≤
        M ^ (αs.length - 1) * ((αs.length : ℝ) * (η * recRefCeiling l)) :=
      mul_le_mul_of_nonneg_left hsum (pow_nonneg hM_nn _)
    have hJ1 : (1 : ℝ) ≤ (J₀ : ℝ) := by exact_mod_cast hJ₀
    have hlt_C : M ^ (αs.length - 1) * ((αs.length : ℝ) * (η * recRefCeiling l)) < η * C := by
      dsimp only [C]
      have hα_lt : (αs.length : ℝ) < ((αs.length : ℝ) + 1) * (J₀ : ℝ) := by nlinarith
      have hpos_rest : 0 < M ^ (αs.length - 1) * (η * recRefCeiling l) := by
        have hM1 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        positivity
      nlinarith
    have hηC : η * C ≤ ε / 2 := by
      have hle : η ≤ ε / (2 * C) := min_le_right _ _
      have := mul_le_mul_of_nonneg_right hle hC_pos.le
      refine this.trans_eq ?_
      field_simp [hC_pos.ne']
    linarith
  have hrec := hj_rec hJ₀D
  have htri := norm_sub_le_norm_sub_add_norm_sub (coarseMoment hJ₀D Q₀ αs) (coarseMoment hJ₀D Qtilde αs)
    (nativeCoarseMoment h hJ₀ αs)
  linarith

end CoarseCalibration

end SixBirdsBH.Replica.Gravitational.WallCoarse
