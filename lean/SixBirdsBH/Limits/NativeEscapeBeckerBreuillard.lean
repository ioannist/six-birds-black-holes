import SixBirdsBH.Limits.NativeEscapeProjectiveDegree
import SixBirdsBH.Limits.NativeProductReturn
import SixBirdsBH.Limits.NativeEscapeLength
import Mathlib.Topology.Algebra.MvPolynomial

/-! Becker–Breuillard §1.2, Theorem 1.3, on the real special-unitary group
with the §3 realification chart. The published estimate is an explicit
input. The specialization to the native word is the proved return below. -/

noncomputable section
namespace SixBirdsBH.Limits.NativeEscapeBeckerBreuillard
open SixBirdsBH.Evaporation SixBirdsBH.Decoding
open NativeCutPolynomials NativeEscapeGeometry NativeEscapeApplicability
open NativeEscapeProjectiveDegree NativeEscapeRealification NativeProductReturn
open NativeEscapeBudget EarlyClassical NativeWordSource
open MeasureTheory ProbabilityTheory MvPolynomial
open scoped BigOperators ENNReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance {W : Type*} [Fintype W] [DecidableEq W] : MeasurableSpace (NativeLetter W) := ⊤

abbrev SU (ι : Type*) [Fintype ι] [DecidableEq ι] := Matrix.specialUnitaryGroup ι ℂ

def complexGroup (ι : Type*) [Fintype ι] [DecidableEq ι] : Set (Variables ι → ℂ) :=
  locus (detEquation :: (Finset.univ : Finset (ι × ι)).toList.map (fun ij => gramEquation ij.1 ij.2))

theorem mem_complexGroup (z : Variables ι → ℂ) : z ∈ complexGroup ι ↔
    (∀ i j, eval z (gramEquation i j) = 0) ∧ eval z detEquation = 0 := by
  simp only [complexGroup, locus, Set.mem_setOf_eq, List.mem_cons, forall_eq_or_imp,
    List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
  rw [and_comm]
  constructor
  · intro ⟨hg,hd⟩
    exact ⟨fun i j => hg (i,j),hd⟩
  · intro ⟨hg,hd⟩
    exact ⟨fun ij => hg ij.1 ij.2,hd⟩

private def asMatrix (sgn : ℂ) (z : Variables ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => eval z (entry sgn i j)

private def fromMatrices (X Y : Matrix ι ι ℂ) : Variables ι → ℂ :=
  fun ⟨i,j,b⟩ => if b then (X i j - Y i j)/(2*Complex.I) else (X i j + Y i j)/2

private theorem position_round_trip (z : Variables ι → ℂ) :
    fromMatrices (asMatrix Complex.I z) (asMatrix (-Complex.I) z) = z := by
  ext ⟨i,j,b⟩
  cases b <;> simp [fromMatrices,asMatrix,entry] <;> field_simp <;> ring

private theorem matrix_round_trip (X Y : Matrix ι ι ℂ) :
    asMatrix Complex.I (fromMatrices X Y) = X ∧ asMatrix (-Complex.I) (fromMatrices X Y) = Y := by
  constructor <;> ext i j
  · simpa [asMatrix,fromMatrices,entry] using (coordinate_inverse (X i j) (Y i j)).1
  · simpa [asMatrix,fromMatrices,entry,sub_eq_add_neg] using (coordinate_inverse (X i j) (Y i j)).2

theorem complex_group_graph (z : Variables ι → ℂ) : z ∈ complexGroup ι ↔
    (asMatrix (-Complex.I) z).transpose = (asMatrix Complex.I z).adjugate ∧
      (asMatrix Complex.I z).det = 1 := by
  rw [← graph_iff,mem_complexGroup]
  apply and_congr
  · constructor
    · intro h
      ext i j
      simpa [asMatrix,gramEquation,Matrix.mul_apply,sub_eq_zero] using h i j
    · intro h i j
      simpa [asMatrix,gramEquation,Matrix.mul_apply,sub_eq_zero] using congrFun (congrFun h i) j
  · simp only [detEquation,map_sub,map_one,sub_eq_zero,RingHom.map_det]
    rfl

/-- The two group blocks form the adjugate graph of `SL_D(ℂ)`. The forward
coordinates are linear polynomials and the inverse uses the adjugate minors. -/
def complexGroupEquivSL : (complexGroup ι) ≃ Matrix.SpecialLinearGroup ι ℂ where
  toFun z := ⟨asMatrix Complex.I z.val,(complex_group_graph z.val).mp z.property |>.2⟩
  invFun A := ⟨fromMatrices A.val A.val.adjugate.transpose, by
    have h := matrix_round_trip A.val A.val.adjugate.transpose
    exact (complex_group_graph _).mpr ⟨by rw [h.1,h.2,Matrix.transpose_transpose],
      by simpa only [h.1] using A.property⟩⟩
  left_inv z := by
    apply Subtype.ext
    change fromMatrices (asMatrix Complex.I z.val) (asMatrix Complex.I z.val).adjugate.transpose = z.val
    have h := ((complex_group_graph z.val).mp z.property).1
    rw [← h,Matrix.transpose_transpose, position_round_trip]
  right_inv A := Subtype.ext (matrix_round_trip A.val A.val.adjugate.transpose).1

/-- The real points of the same polynomial system are the original SU
matrices in their real and imaginary entry coordinates. -/
theorem mem_complexGroup_realPoint (U : Matrix ι ι ℂ) :
    point U ∈ complexGroup ι ↔ U ∈ Matrix.specialUnitaryGroup ι ℂ := by
  rw [mem_complexGroup,Matrix.mem_specialUnitaryGroup_iff,Matrix.mem_unitaryGroup_iff']
  apply and_congr
  · constructor
    · intro h
      ext i j
      simpa [gramEquation,Matrix.mul_apply,sub_eq_zero,(eval_entries U _ _).1,
        (eval_entries U _ _).2] using h i j
    · intro h i j
      simpa [gramEquation,Matrix.mul_apply,sub_eq_zero,(eval_entries U _ _).1,
        (eval_entries U _ _).2] using congrFun (congrFun h i) j
  · simp only [detEquation,map_sub,map_one,sub_eq_zero,RingHom.map_det]
    let M := (eval (point U)).mapMatrix (entry Complex.I : Matrix ι ι (NativeEscapeGeometry.Poly ι))
    have hM : M = U := by ext i j; exact (eval_entries U i j).1
    change (M.det = 1 ↔ U.det = 1)
    rw [hM]

theorem realPoints (z : Variables ι → ℝ) :
    (fun v => (z v : ℂ)) ∈ complexGroup ι ↔ ∃ U : SU ι, coordinates U.val = z := by
  let U : Matrix ι ι ℂ := fun i j => ⟨z (i,j,false),z (i,j,true)⟩
  have hr : coordinates U = z := by
    ext ⟨i,j,b⟩
    cases b <;> rfl
  constructor
  · intro h
    have he : point U = (fun v => (z v : ℂ)) := congrArg (fun z v => (z v : ℂ)) hr
    exact ⟨⟨U, (mem_complexGroup_realPoint U).mp (he ▸ h)⟩, hr⟩
  · rintro ⟨u,hu⟩
    have he : point u.val = (fun v => (z v : ℂ)) := congrArg (fun z v => (z v : ℂ)) hu
    exact he ▸ (mem_complexGroup_realPoint u.val).mpr u.property

def complexBlock (z : Variables ι → ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  block (fun i j => z (i,j,false)) (fun i j => z (i,j,true))

def complexProduct (z w : Variables ι → ℂ) : Variables ι → ℂ :=
  recover (complexBlock z * complexBlock w)

private theorem product_asMatrix (s : ℂ) (hs : s*s = -1) (z w : Variables ι → ℂ) :
    asMatrix s (complexProduct z w) = asMatrix s z * asMatrix s w := by
  let x : Matrix ι ι ℂ := fun i j => z (i,j,false)
  let y : Matrix ι ι ℂ := fun i j => z (i,j,true)
  let u : Matrix ι ι ℂ := fun i j => w (i,j,false)
  let v : Matrix ι ι ℂ := fun i j => w (i,j,true)
  have hp (A B : Matrix ι ι ℂ) : asMatrix s (recover (block A B)) = A + s • B := by
    ext i j; simp [asMatrix,entry,recover,block,Matrix.fromBlocks]
  change asMatrix s (recover (block x y * block u v)) = asMatrix s z * asMatrix s w
  rw [block_mul,hp]
  have hz : asMatrix s z = x+s•y := by ext i j; simp [asMatrix,entry,x,y]
  have hw : asMatrix s w = u+s•v := by ext i j; simp [asMatrix,entry,u,v]
  rw [hz,hw]
  simp [Matrix.add_mul,Matrix.mul_add,smul_add,smul_smul,hs,
    sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

theorem complexGroup_product (z w : complexGroup ι) : complexProduct z.val w.val ∈ complexGroup ι := by
  have hz := (complex_group_graph z.val).mp z.property
  have hw := (complex_group_graph w.val).mp w.property
  apply (complex_group_graph _).mpr
  rw [product_asMatrix _ Complex.I_mul_I, product_asMatrix _ (by simp [Complex.I_mul_I])]
  rw [Matrix.transpose_mul, hz.1, hw.1, Matrix.adjugate_mul_distrib]
  exact ⟨rfl, by rw [Matrix.det_mul,hz.2,hw.2,mul_one]⟩

theorem complexGroupEquivSL_mul (z w : complexGroup ι) :
    complexGroupEquivSL ⟨complexProduct z.val w.val,complexGroup_product z w⟩ =
      complexGroupEquivSL z * complexGroupEquivSL w :=
  Subtype.ext (product_asMatrix _ Complex.I_mul_I _ _)

/-- The projective degree of the group itself meets the manuscript's
affine Bézout bound in the exact source chart. -/
theorem complexGroup_degree (geometry : AffineBezout ι) (hD : 2 ≤ Fintype.card ι) :
    geometry.degree (complexGroup ι) ≤ (Fintype.card ι) ^ (2*(Fintype.card ι)^2) := by
  let D := Fintype.card ι
  change geometry.degree (complexGroup ι) ≤ D^(2*D^2)
  have h := quartic_locus_bound geometry.degree geometry.space.le geometry.cut (by omega : 1 ≤ D)
      (0 : NativeCutPolynomials.Polynomial ι) (by simp)
  dsimp only at h
  simp only [map_zero,show ∀ l : List (NativeEscapeGeometry.Poly ι), locus (0 :: l) = locus l by
    intro l; ext z; simp [locus, List.mem_cons, forall_eq_or_imp]] at h
  have hDsq : 3 ≤ D^2 := by change 2 ≤ D at hD; nlinarith
  have hFour : 4 ≤ D^2 := by change 2 ≤ D at hD; nlinarith
  calc
    _ ≤ 4*D*2^(D^2) := h
    _ ≤ D^2*D*D^(D^2) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hFour)
      (Nat.pow_le_pow_left (show 2 ≤ D from hD) _)
    _ = D^(3+D^2) := by rw [← pow_succ D 2, ← pow_add]
    _ ≤ D^(2*D^2) := Nat.pow_le_pow_right (by omega : 0 < D) (by omega)

/-- A subvariety defined over ℝ on the realified group and its actual
complex locus before taking the §3 projective closure. -/
def RealVariety (V : Set (SU ι)) (A : Set (Variables ι → ℂ)) : Prop :=
  ∃ F : Set (NativeCutPolynomials.Polynomial ι),
    V = {U | ∀ q ∈ F, eval (coordinates U.val) q = 0} ∧
    A = complexGroup ι ∩ {z | ∀ q ∈ F, eval z (MvPolynomial.map Complex.ofRealHom q) = 0}

def RealAlgebraicSubgroup (H : Subgroup (SU ι)) : Prop :=
  ∃ F : Set (NativeCutPolynomials.Polynomial ι),
    (H : Set (SU ι)) = {U | ∀ p ∈ F, eval (coordinates U.val) p = 0}

theorem realAlgebraicSubgroup_closed {H : Subgroup (SU ι)} (hH : RealAlgebraicSubgroup H) :
    IsClosed (H : Set (SU ι)) := by
  rcases hH with ⟨F,hF⟩
  rw [hF]
  have hCoord : Continuous (fun U : SU ι => coordinates U.val) := by
    apply continuous_pi
    rintro ⟨i,j,b⟩
    cases b
    · exact Complex.continuous_re.comp ((continuous_apply j).comp
        ((continuous_apply i).comp continuous_subtype_val))
    · exact Complex.continuous_im.comp ((continuous_apply j).comp
        ((continuous_apply i).comp continuous_subtype_val))
  rw [show {U : SU ι | ∀ p ∈ F, eval (coordinates U.val) p = 0} =
    ⋂ p : F, {U : SU ι | eval (coordinates U.val) p.val = 0} by ext U; simp]
  apply isClosed_iInter
  intro p
  exact isClosed_eq ((MvPolynomial.continuous_eval p.val).comp hCoord) continuous_const

def cosetProbabilities {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → SU ι) : Set ℝ :=
  {p | ∃ H : Subgroup (SU ι), H ≠ ⊤ ∧ RealAlgebraicSubgroup H ∧
    ∃ g : SU ι, μ.real {ω | X ω ∈ (fun h => g * h) '' (H : Set (SU ι))} = p}

def beta {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → SU ι) : ℝ :=
  1 - sSup (cosetProbabilities μ X)

def decay (ι : Type*) [Fintype ι] (ε' : ℝ) : ℝ := ε' / 4^((2*Fintype.card ι)^2)

/-- The `k = ℝ`, `G = SU(D)` instance of Becker–Breuillard, arXiv:2512.15364v1,
Theorem 1.3, for the `GL_(2D)(ℝ)` realification. `ε'` is their positive
dimension-only constant from Corollary 1.2. The premise ranges over all
proper subvarieties and all independent random variables in this group. -/
def BeckerBreuillard13 (ι : Type*) [Fintype ι] [DecidableEq ι] (ε' : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace (SU ι)] [BorelSpace (SU ι)]
    (μ : ProbabilityMeasure Ω) {L : ℕ} (_ : 0 < L) (X : Fin L → Ω → SU ι),
    (∀ i, Measurable (X i)) → iIndepFun X (μ : Measure Ω) →
    ∀ (V : Set (SU ι)) (A : Set (Variables ι → ℂ)) (e : ℕ),
      V ≠ Set.univ → RealVariety V A → HasProjectiveDegree A e →
      (μ : Measure Ω).real {ω | (List.ofFn (fun i => X i ω)).prod ∈ V} ≤
        Real.sqrt (1 + (affineDimension A : ℝ)) * (e : ℝ) *
          Real.exp (-decay ι ε' * ∑ i, beta (μ : Measure Ω) (X i))

/-- Only the restriction of Theorem 1.3 to finite probability spaces
is needed. No limiting or approximation assertion on the laws occurs. -/
def FiniteEscape (ι : Type*) [Fintype ι] [DecidableEq ι] (ε' : ℝ) : Prop :=
  ∀ {Ω : Type} [Finite Ω] [MeasurableSpace Ω] [MeasurableSpace (SU ι)] [BorelSpace (SU ι)]
    (μ : ProbabilityMeasure Ω) {L : ℕ} (_ : 0 < L) (X : Fin L → Ω → SU ι),
    (∀ i, Measurable (X i)) → iIndepFun X (μ : Measure Ω) →
    ∀ (V : Set (SU ι)) (A : Set (Variables ι → ℂ)) (e : ℕ),
      V ≠ Set.univ → RealVariety V A → HasProjectiveDegree A e →
      (μ : Measure Ω).real {ω | (List.ofFn (fun i => X i ω)).prod ∈ V} ≤
        Real.sqrt (1 + (affineDimension A : ℝ)) * (e : ℝ) *
          Real.exp (-decay ι ε' * ∑ i, beta (μ : Measure Ω) (X i))

theorem beta_native {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    (hW : 4 ≤ Fintype.card W) {L : ℕ} (i : Fin L) :
    ((Fintype.card W * (Fintype.card W + 2) : ℕ) : ℝ)⁻¹ ≤
      beta (words W L) (fun w : NativeWord W L => nativeLetterSU hW (w i.rev)) := by
  let h : ℝ := ((Fintype.card W * (Fintype.card W + 2) : ℕ) : ℝ)⁻¹
  have hh : h ≤ 1 := by
    apply inv_le_one_of_one_le₀
    exact_mod_cast Nat.one_le_of_lt (by positivity : 0 < Fintype.card W * (Fintype.card W + 2))
  apply le_sub_comm.mp
  by_cases hn : (cosetProbabilities (words W L) (fun w : NativeWord W L => nativeLetterSU hW (w i.rev))).Nonempty
  · refine csSup_le hn ?_
    rintro p ⟨H,hH,ha,g,rfl⟩
    have hc := coset_probability hW i H (realAlgebraicSubgroup_closed ha) hH g
    rw [← ENNReal.toReal_ofReal (sub_nonneg.mpr hh)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hc
  · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
    linarith

def B (W : Type*) [Fintype W] : ℝ :=
  4*(2^Fintype.card W : ℝ)^(2*(2^Fintype.card W : ℕ)^2+1)

theorem B_ge_one (W : Type*) [Fintype W] : 1 ≤ B W := by
  unfold B
  exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (one_le_pow₀ (by norm_num)))

private theorem event_le_one {T : Type*} [Fintype T] (μ : FiniteLaw T) (P : T → Prop) :
    eventMass μ P ≤ 1 := by
  classical
  rw [← μ.total]
  unfold eventMass
  apply Finset.sum_le_sum
  intro t _
  split_ifs
  · exact le_rfl
  · exact μ.nonneg t

set_option maxHeartbeats 600000 in
theorem quartic_from_finite_escape {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (hW : 4 ≤ Fintype.card W) (L : ℕ) {ε' : ℝ} (hε' : 0 < ε')
    (bb : FiniteEscape (Basis W) ε') (geometry : AffineBezout (Basis W)) :
    QuarticEscapeInput W L (B W) (decay (Basis W) ε') := by
  classical
  intro p hp hproper
  by_cases hL : 0 < L
  swap
  · have hL₀ : L = 0 := by omega
    simp only [hL₀,Nat.cast_zero,mul_zero,zero_div,Real.exp_zero,mul_one]
    exact (event_le_one _ _).trans (B_ge_one W)
  let pairs := (Finset.univ : Finset (Basis W × Basis W)).toList
  let A := locus (MvPolynomial.map Complex.ofRealHom p :: detEquation ::
    pairs.map (fun ij => gramEquation ij.1 ij.2))
  let V : Set (SU (Basis W)) := {U | eval (coordinates U.val) p = 0}
  have hD : 2 ≤ Fintype.card (Basis W) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ Fintype.card W)
  obtain ⟨hgeo,hpref⟩ := quartic_complexity geometry hD p hp
  have hV : V ≠ Set.univ := by
    obtain ⟨U,hU⟩ := hproper
    intro he
    apply hU
    change U ∈ V
    simp [he]
  have hA : RealVariety V A := by
    refine ⟨{p}, ?_, ?_⟩
    · ext U; simp [V]
    · ext z; simp [A,complexGroup,pairs,locus,List.mem_cons,forall_eq_or_imp,and_comm]
  letI : MeasurableSpace (SU (Basis W)) := borel _
  letI : BorelSpace (SU (Basis W)) := ⟨rfl⟩
  let X (i : Fin L) (w : NativeWord W L) := nativeLetterSU hW (w i.rev)
  have hX : ∀ i, Measurable (X i) := fun _ => measurable_of_countable _
  letI : IsProbabilityMeasure (letterMeasure W) := PMF.toMeasure.isProbabilityMeasure _
  let μ : ProbabilityMeasure (NativeWord W L) := ⟨words W L, by unfold words; infer_instance⟩
  have hBound := bb μ hL X hX (independent_letters hW) V A (geometry.degree A) hV hA hgeo
  have hP : ((words W L).real {w : NativeWord W L | (List.ofFn (fun i => X i w)).prod ∈ V}) =
      eventMass (nativeWordLaw W L) (fun w => eval (coordinates (nativeWordMatrix w)) p = 0) :=
    quartic_event hW p
  have hβ : (L:ℝ) * (((Fintype.card W * (Fintype.card W + 2) : ℕ) : ℝ)⁻¹) ≤
      ∑ i, beta (words W L) (X i) := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) (fun i _ => beta_native hW i)
  have hE : Real.exp (-decay (Basis W) ε' * ∑ i, beta (words W L) (X i)) ≤
      Real.exp (-decay (Basis W) ε' * (L:ℝ) / ((Fintype.card W * (Fintype.card W + 2) : ℕ) : ℝ)) := by
    rw [Real.exp_le_exp, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonpos_left hβ (neg_nonpos.mpr (div_nonneg hε'.le (by positivity)))
  have hB : Real.sqrt (1 + (affineDimension A : ℝ)) * (geometry.degree A : ℝ) ≤ B W := by
    simpa [B,Fintype.card_fun, Fintype.card_fin] using hpref
  rw [← hP]
  exact hBound.trans (mul_le_mul hB hE (Real.exp_pos _).le (by unfold B; positivity))

/-- Recover the original general-source wrapper by restriction. -/
theorem quartic_from_beckerBreuillard {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (hW : 4 ≤ Fintype.card W) (L : ℕ) {ε' : ℝ} (hε' : 0 < ε')
    (bb : BeckerBreuillard13 (Basis W) ε') (geometry : AffineBezout (Basis W)) :
    QuarticEscapeInput W L (B W) (decay (Basis W) ε') := by
  apply quartic_from_finite_escape hW L hε' _ geometry
  intro Ω _ _ _ _ μ
  exact bb μ

#print axioms realAlgebraicSubgroup_closed
#print axioms complexGroupEquivSL
#print axioms complexGroupEquivSL_mul
#print axioms realPoints
#print axioms complexGroup_degree
#print axioms beta_native
#print axioms quartic_from_beckerBreuillard

end SixBirdsBH.Limits.NativeEscapeBeckerBreuillard
