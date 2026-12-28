import SixBirdsBH.Replica.Gravitational.WallFactoryFallback

/-! Full complex D-Q-D projective chart `Q^ξ` of eq. (7) preserving exact joint masses,
Hermiticity, conjugate reverse adjoints, and frozen diagonal blocks, plus cyclic cubic
gradient `cyclicCubicZ` and the pure-imaginary `i Q_{uv}` discriminating test. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallFactory
open Matrix Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology BigOperators ComplexConjugate Matrix.Norms.L2Operator
open SixBirdsBH.Replica.Gravitational.WallInverse
open SixBirdsBH.Replica.Gravitational.Joint
open SixBirdsBH.Replica.Scrambling
set_option maxHeartbeats 650000

/-- Full complex Hilbert–Schmidt inner product `Tr(Aᴴ B)`. -/
def hsInner {I J : Type*} [Fintype I] [Fintype J] (A B : Matrix I J ℂ) : ℂ :=
  (Aᴴ * B).trace

theorem hsInner_self {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℂ) :
    hsInner A A = (mass A : ℂ) := by
  unfold hsInner mass Joint.gram
  have hcomm : (Aᴴ * A).trace = (A * Aᴴ).trace := Matrix.trace_mul_comm Aᴴ A
  have hherm : (A * Aᴴ).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  have him : (A * Aᴴ).trace.im = 0 := by
    have hs : star (A * Aᴴ).trace = (A * Aᴴ).trace := by
      rw [← Matrix.trace_conjTranspose, hherm.eq]
    simpa [Complex.star_def, Complex.conj_eq_iff_im] using hs
  rw [hcomm]
  apply Complex.ext <;> simp [him]

theorem hsInner_conjTranspose {I J : Type*} [Fintype I] [Fintype J]
    (A B : Matrix I J ℂ) :
    hsInner Aᴴ Bᴴ = star (hsInner A B) := by
  unfold hsInner
  calc (Aᴴᴴ * Bᴴ).trace
      = (A * Bᴴ).trace := by rw [Matrix.conjTranspose_conjTranspose]
    _ = (Bᴴ * A).trace := Matrix.trace_mul_comm A Bᴴ
    _ = (Aᴴ * B)ᴴ.trace := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = star (Aᴴ * B).trace := Matrix.trace_conjTranspose _

theorem hsInner_sub_right {I J : Type*} [Fintype I] [Fintype J]
    (A B C : Matrix I J ℂ) :
    hsInner A (B - C) = hsInner A B - hsInner A C := by
  simp [hsInner, Matrix.mul_sub, Matrix.trace_sub]

theorem hsInner_smul_right {I J : Type*} [Fintype I] [Fintype J]
    (c : ℂ) (A B : Matrix I J ℂ) :
    hsInner A (c • B) = c * hsInner A B := by
  simp [hsInner, Matrix.mul_smul, Matrix.trace_smul]

theorem mass_add_of_hsInner_zero {I J : Type*} [Fintype I] [Fintype J]
    {A B : Matrix I J ℂ} (hAB : hsInner A B = 0) :
    mass (A + B) = mass A + mass B := by
  have h1 : (Aᴴ * B).trace = 0 := hAB
  have h2 : (Bᴴ * A).trace = 0 := by
    have : Bᴴ * A = (Aᴴ * B)ᴴ := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [this, Matrix.trace_conjTranspose, h1, star_zero]
  have htr : ((A + B)ᴴ * (A + B)).trace = (Aᴴ * A).trace + (Bᴴ * B).trace := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.trace_add, h1, h2, add_zero, zero_add]
  have ha := congrArg Complex.re (hsInner_self A)
  have hb := congrArg Complex.re (hsInner_self B)
  have hab := congrArg Complex.re (hsInner_self (A + B))
  simp only [Complex.ofReal_re, hsInner] at ha hb hab
  rw [← hab, htr, Complex.add_re, ha, hb]

/-- Hermitian cyclic cubic gradient `A Q B Q C Q D + Dᴴ Q Cᴴ Q Bᴴ Q Aᴴ` with four `G` factors. -/
def cyclicCubicZ {I : Type*} [Fintype I] [DecidableEq I]
    (G₀ G₁ G₂ G₃ Q : Matrix I I ℂ) : Matrix I I ℂ :=
  G₀ * Q * G₁ * Q * G₂ * Q * G₃ + G₃ᴴ * Q * G₂ᴴ * Q * G₁ᴴ * Q * G₀ᴴ

theorem cyclicCubicZ_isHermitian {I : Type*} [Fintype I] [DecidableEq I]
    (G₀ G₁ G₂ G₃ : Matrix I I ℂ) {Q : Matrix I I ℂ} (hQ : Q.IsHermitian) :
    (cyclicCubicZ G₀ G₁ G₂ G₃ Q).IsHermitian := by
  unfold cyclicCubicZ
  change (G₀ * Q * G₁ * Q * G₂ * Q * G₃ + G₃ᴴ * Q * G₂ᴴ * Q * G₁ᴴ * Q * G₀ᴴ)ᴴ =
    G₀ * Q * G₁ * Q * G₂ * Q * G₃ + G₃ᴴ * Q * G₂ᴴ * Q * G₁ᴴ * Q * G₀ᴴ
  rw [Matrix.conjTranspose_add]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ.eq,
    Matrix.mul_assoc, add_comm]

/-- Full complex block projection coefficient `a_{uv} = Tr(Q_{uv}^* Z_{uv}) / m_{uv}`. -/
def projCoeff {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)]
    [∀ u, DecidableEq (E u)] (D : ℝ) (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) : ℂ :=
  if u ≠ v ∧ 0 < prescribedMass E D u v then
    hsInner (rows Q u v) (rows Z u v) / (prescribedMass E D u v : ℂ)
  else 0

/-- Orthogonalized block tangent `v_{uv} = Z_{uv} - a_{uv} Q_{uv}` (`0` on diagonals). -/
def projTang {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)]
    [∀ u, DecidableEq (E u)] (D : ℝ) (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) :
    Matrix (Σ u, E u) (Σ u, E u) ℂ :=
  Matrix.of fun p q =>
    if p.1 ≠ q.1 ∧ 0 < prescribedMass E D p.1 q.1 then
      Z p q - projCoeff E D Q Z p.1 q.1 * Q p q
    else 0

/-- Real nonnegative curvature factor `C_{uv} = ReTr(v_{uv}^* v_{uv}) / m_{uv}`. -/
def projCurve {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)]
    [∀ u, DecidableEq (E u)] (D : ℝ) (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) : ℝ :=
  if u ≠ v ∧ 0 < prescribedMass E D u v then
    mass (rows (projTang E D Q Z) u v) / prescribedMass E D u v
  else 0

/-- Full complex equivariant chart `Q^ξ` (eq. (7)) with frozen diagonal blocks. -/
def chartBlocks {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)]
    [∀ u, DecidableEq (E u)] (D : ℝ) (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) :
    Matrix (Σ u, E u) (Σ u, E u) ℂ :=
  schurMul (fun u v => (((Real.sqrt (1 + projCurve E D Q Z u v))⁻¹ : ℝ) : ℂ))
    (Q + projTang E D Q Z)

private theorem rows_conjTranspose_block {C : Type*} {E : C → Type*}
    {A : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hA : A.IsHermitian) (u v : C) :
    rows A v u = (rows A u v)ᴴ := by
  ext j i
  have h := congrArg (fun M => M ⟨v, j⟩ ⟨u, i⟩) hA.eq.symm
  simpa [rows, Matrix.conjTranspose_apply] using h

private theorem prescribedMass_symm' {C : Type*} [DecidableEq C] (E : C → Type*)
    [∀ u, Fintype (E u)] (D : ℝ) (u v : C) :
    prescribedMass E D v u = prescribedMass E D u v := by
  by_cases huv : v = u
  · subst huv; rfl
  · have hvu : u ≠ v := Ne.symm huv
    simp [prescribedMass, huv, hvu, mul_comm]

theorem projCoeff_conj {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)]
    [∀ u, DecidableEq (E u)] (D : ℝ) {Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ}
    (hQ : Q.IsHermitian) (hZ : Z.IsHermitian) (u v : C) :
    projCoeff E D Q Z v u = star (projCoeff E D Q Z u v) := by
  unfold projCoeff
  by_cases h : u ≠ v ∧ 0 < prescribedMass E D u v
  · have h' : v ≠ u ∧ 0 < prescribedMass E D v u :=
      ⟨h.1.symm, (prescribedMass_symm' E D u v).symm ▸ h.2⟩
    rw [if_pos h', if_pos h, prescribedMass_symm' E D u v,
      rows_conjTranspose_block hQ u v, rows_conjTranspose_block hZ u v,
      hsInner_conjTranspose]
    simp
  · have h' : ¬ (v ≠ u ∧ 0 < prescribedMass E D v u) := fun hvu =>
      h ⟨hvu.1.symm, prescribedMass_symm' E D u v ▸ hvu.2⟩
    simp [h, h']

theorem projTang_isHermitian {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)]
    [∀ u, DecidableEq (E u)] (D : ℝ) {Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ}
    (hQ : Q.IsHermitian) (hZ : Z.IsHermitian) :
    (projTang E D Q Z).IsHermitian := by
  ext p q
  simp only [projTang, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : p.1 ≠ q.1 ∧ 0 < prescribedMass E D p.1 q.1
  · have h' : q.1 ≠ p.1 ∧ 0 < prescribedMass E D q.1 p.1 :=
      ⟨h.1.symm, (prescribedMass_symm' E D p.1 q.1).symm ▸ h.2⟩
    rw [if_pos h', if_pos h, projCoeff_conj E D hQ hZ p.1 q.1]
    have hZqp := congrArg (fun M => M p q) hZ.eq
    have hQqp := congrArg (fun M => M p q) hQ.eq
    simp only [Matrix.conjTranspose_apply] at hZqp hQqp
    rw [star_sub, StarMul.star_mul, star_star, hZqp, hQqp]
    ring
  · have h' : ¬ (q.1 ≠ p.1 ∧ 0 < prescribedMass E D q.1 p.1) := fun hqp =>
      h ⟨hqp.1.symm, prescribedMass_symm' E D p.1 q.1 ▸ hqp.2⟩
    simp [h, h']

theorem projTang_orthog {C : Type*} [Fintype C] [DecidableEq C] (E : C → Type*)
    [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] {D M : ℝ}
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Core Q D M)
    (Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) {u v : C} (huv : u ≠ v)
    (hm : 0 < prescribedMass E D u v) :
    hsInner (rows Q u v) (rows (projTang E D Q Z) u v) = 0 := by
  have hrow : rows (projTang E D Q Z) u v =
      rows Z u v - projCoeff E D Q Z u v • rows Q u v := by
    ext i j
    simp [projTang, rows, huv, hm]
  have hne : (prescribedMass E D u v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hpos_card : 0 < Fintype.card (E u) := by
    by_contra hc
    have h0 : Fintype.card (E u) = 0 := Nat.eq_zero_of_not_pos hc
    have hsz : size (E u) = 0 := by simp [size, h0]
    simp [prescribedMass, hsz, huv.symm] at hm
  obtain ⟨ju⟩ := Fintype.card_pos_iff.mp hpos_card
  have hmass : mass (rows Q u v) = prescribedMass E D u v := by
    simpa [prescribedMass] using hQ.masses u ju v
  rw [hrow, hsInner_sub_right, hsInner_smul_right, hsInner_self, hmass]
  simp only [projCoeff, huv, hm, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
  field_simp [hne]
  ring

private theorem mass_nonneg_chart {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    0 ≤ mass M := by
  simp only [mass, Joint.gram, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have : (M i j * star (M i j)).re = Complex.normSq (M i j) := by
    change (M i j * (starRingEnd ℂ) (M i j)).re = Complex.normSq (M i j)
    rw [Complex.mul_conj]; simp
  rw [this]
  exact Complex.normSq_nonneg _

theorem projCurve_nonneg {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)]
    [∀ u, DecidableEq (E u)] (D : ℝ) (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u v : C) :
    0 ≤ projCurve E D Q Z u v := by
  unfold projCurve
  split_ifs with h
  · exact div_nonneg (mass_nonneg_chart _) h.2.le
  · exact le_rfl

theorem projCurve_symm {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)]
    [∀ u, DecidableEq (E u)] (D : ℝ) {Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ}
    (hQ : Q.IsHermitian) (hZ : Z.IsHermitian) (u v : C) :
    projCurve E D Q Z v u = projCurve E D Q Z u v := by
  unfold projCurve
  by_cases h : u ≠ v ∧ 0 < prescribedMass E D u v
  · have h' : v ≠ u ∧ 0 < prescribedMass E D v u :=
      ⟨h.1.symm, (prescribedMass_symm' E D u v).symm ▸ h.2⟩
    rw [if_pos h', if_pos h, prescribedMass_symm' E D u v]
    have hV : (projTang E D Q Z).IsHermitian := projTang_isHermitian E D hQ hZ
    rw [rows_conjTranspose_block hV u v]
    have hmass : mass (rows (projTang E D Q Z) u v)ᴴ = mass (rows (projTang E D Q Z) u v) := by
      have htr := Matrix.trace_mul_comm (rows (projTang E D Q Z) u v)ᴴ (rows (projTang E D Q Z) u v)
      simpa [mass, Joint.gram, Matrix.conjTranspose_conjTranspose] using congrArg Complex.re htr
    rw [hmass]
  · have h' : ¬ (v ≠ u ∧ 0 < prescribedMass E D v u) := fun hvu =>
      h ⟨hvu.1.symm, prescribedMass_symm' E D u v ▸ hvu.2⟩
    simp [h, h']

theorem chartBlocks_diag_eq {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)]
    [∀ u, DecidableEq (E u)] (D : ℝ) (Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) (u : C) :
    rows (chartBlocks E D Q Z) u u = rows Q u u := by
  ext i j
  simp [chartBlocks, schurMul, projCurve, projTang, rows]

theorem chartBlocks_isHermitian {C : Type*} [DecidableEq C] (E : C → Type*) [∀ u, Fintype (E u)]
    [∀ u, DecidableEq (E u)] (D : ℝ) {Q Z : Matrix (Σ u, E u) (Σ u, E u) ℂ}
    (hQ : Q.IsHermitian) (hZ : Z.IsHermitian) :
    (chartBlocks E D Q Z).IsHermitian := by
  have hV := projTang_isHermitian E D hQ hZ
  ext p q
  simp only [chartBlocks, schurMul, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.add_apply,
    StarMul.star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [projCurve_symm E D hQ hZ p.1 q.1, mul_comm]
  have hQqp := congrArg (fun M => M p q) hQ.eq
  have hVqp := congrArg (fun M => M p q) hV.eq
  simp only [Matrix.conjTranspose_apply] at hQqp hVqp
  congr 1
  rw [map_add]
  simp only [← Complex.star_def, hQqp, hVqp]

theorem chartBlocks_center {C : Type*} [Fintype C] [DecidableEq C] (E : C → Type*)
    [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] {D M : ℝ}
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Core Q D M)
    (Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) (v : C) :
    (rows (chartBlocks E D Q Z) v v).trace = 0 := by
  rw [chartBlocks_diag_eq]
  exact hQ.center v

theorem chartBlocks_masses {C : Type*} [Fintype C] [DecidableEq C] (E : C → Type*)
    [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] {D M : ℝ}
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Core Q D M)
    (Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) :
    ∀ v, E v → ∀ u, mass (rows (chartBlocks E D Q Z) v u) = prescribedMass E D v u := by
  intro v jv u
  by_cases huv : v = u
  · subst huv
    rw [chartBlocks_diag_eq]
    simpa [prescribedMass] using hQ.masses v jv v
  · by_cases hm : 0 < prescribedMass E D v u
    · have hrow : rows (chartBlocks E D Q Z) v u =
          (((Real.sqrt (1 + projCurve E D Q Z v u))⁻¹ : ℝ) : ℂ) •
            (rows Q v u + rows (projTang E D Q Z) v u) := by
        ext i j
        simp [chartBlocks, schurMul, rows]
      have hsmul (r : ℝ) (A : Matrix (E v) (E u) ℂ) : mass ((r : ℂ) • A) = r ^ 2 * mass A := by
        have h : Joint.gram ((r : ℂ) • A) = ((r ^ 2 : ℝ) : ℂ) • Joint.gram A := by
          unfold Joint.gram
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          push_cast; ring_nf
        rw [mass, h, Matrix.trace_smul, smul_eq_mul]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mass]
      have horth := projTang_orthog E hQ Z huv hm
      have hadd := mass_add_of_hsInner_zero horth
      have hc0 : 0 ≤ projCurve E D Q Z v u := projCurve_nonneg E D Q Z v u
      have hq : mass (rows Q v u) = prescribedMass E D v u := by
        simpa [prescribedMass] using hQ.masses v jv u
      have hv : mass (rows (projTang E D Q Z) v u) = prescribedMass E D v u * projCurve E D Q Z v u := by
        simp only [projCurve, huv, hm, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        rw [mul_div_cancel₀ _ hm.ne']
      rw [hrow, hsmul, inv_pow, Real.sq_sqrt (by positivity), hadd, hq, hv]
      have hfac : prescribedMass E D v u + prescribedMass E D v u * projCurve E D Q Z v u =
          prescribedMass E D v u * (1 + projCurve E D Q Z v u) := by ring
      rw [hfac]
      field_simp [show (1 + projCurve E D Q Z v u) ≠ 0 by positivity]
    · have hm_le : prescribedMass E D v u ≤ 0 := not_lt.mp hm
      have hcard_pos : 0 < size (E v) := by
        unfold size; exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨jv⟩)
      haveI : IsEmpty (E u) := by
        by_contra hne
        have hup : 0 < size (E u) := by
          unfold size; exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hne))
        have hpos : 0 < prescribedMass E D v u := by
          unfold prescribedMass
          rw [if_neg (Ne.symm huv), sub_zero]
          exact div_pos (mul_pos hcard_pos hup) hQ.positive
        exact hm hpos
      have hzero : mass (rows (chartBlocks E D Q Z) v u) = 0 := by
        simp [mass, Joint.gram, Matrix.trace, Matrix.mul_apply]
      have hu0 : size (E u) = 0 := by simp [size, Fintype.card_eq_zero]
      simp [prescribedMass, hu0, Ne.symm huv, hzero]

/-- Discriminating test (Astra §4C): if `Z_{uv} = i Q_{uv}` (`u ≠ v`), full complex
projection yields `a_{uv} = i`, `v_{uv} = 0`, `C_{uv} = 0`, and `Q^ξ_{uv} = Q_{uv}`. -/
theorem chart_kills_pure_imag {C : Type*} [Fintype C] [DecidableEq C] (E : C → Type*)
    [∀ u, Fintype (E u)] [∀ u, DecidableEq (E u)] {D M : ℝ}
    {Q : Matrix (Σ u, E u) (Σ u, E u) ℂ} (hQ : Core Q D M)
    (Z : Matrix (Σ u, E u) (Σ u, E u) ℂ) {u v : C} (huv : u ≠ v)
    (hm : 0 < prescribedMass E D u v)
    (hZuv : rows Z u v = Complex.I • rows Q u v) :
    projCoeff E D Q Z u v = Complex.I ∧
    rows (projTang E D Q Z) u v = 0 ∧
    projCurve E D Q Z u v = 0 ∧
    rows (chartBlocks E D Q Z) u v = rows Q u v := by
  have hpos_card : 0 < Fintype.card (E u) := by
    by_contra hc
    have h0 : Fintype.card (E u) = 0 := Nat.eq_zero_of_not_pos hc
    have hsz : size (E u) = 0 := by simp [size, h0]
    simp [prescribedMass, hsz, huv.symm] at hm
  obtain ⟨ju⟩ := Fintype.card_pos_iff.mp hpos_card
  have hmass : mass (rows Q u v) = prescribedMass E D u v := by
    simpa [prescribedMass] using hQ.masses u ju v
  have hne : (prescribedMass E D u v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have ha : projCoeff E D Q Z u v = Complex.I := by
    simp only [projCoeff, huv, hm, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
    rw [hZuv, hsInner_smul_right, hsInner_self, hmass]
    field_simp [hne]
  have hv : rows (projTang E D Q Z) u v = 0 := by
    ext i j
    have hZij : Z ⟨u, i⟩ ⟨v, j⟩ = Complex.I * Q ⟨u, i⟩ ⟨v, j⟩ := by
      have := congrArg (fun M : Matrix (E u) (E v) ℂ => M i j) hZuv
      simpa [rows] using this
    simp [projTang, rows, huv, hm, ha, hZij]
  have hc : projCurve E D Q Z u v = 0 := by
    simp [projCurve, huv, hm, hv, mass, Joint.gram]
  have hch : rows (chartBlocks E D Q Z) u v = rows Q u v := by
    ext i j
    have hvij : projTang E D Q Z ⟨u, i⟩ ⟨v, j⟩ = 0 := by
      have := congrArg (fun M : Matrix (E u) (E v) ℂ => M i j) hv
      simpa [rows] using this
    simp [chartBlocks, schurMul, rows, hc, hvij]
  exact ⟨ha, hv, hc, hch⟩

#print axioms hsInner
#print axioms hsInner_self
#print axioms hsInner_conjTranspose
#print axioms mass_add_of_hsInner_zero
#print axioms cyclicCubicZ
#print axioms cyclicCubicZ_isHermitian
#print axioms projCoeff
#print axioms projTang
#print axioms projCurve
#print axioms chartBlocks
#print axioms projCoeff_conj
#print axioms projTang_isHermitian
#print axioms projTang_orthog
#print axioms projCurve_nonneg
#print axioms projCurve_symm
#print axioms chartBlocks_diag_eq
#print axioms chartBlocks_isHermitian
#print axioms chartBlocks_center
#print axioms chartBlocks_masses
#print axioms chart_kills_pure_imag
end SixBirdsBH.Replica.Gravitational.WallFactory
