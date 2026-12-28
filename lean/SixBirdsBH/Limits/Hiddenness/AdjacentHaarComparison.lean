import SixBirdsBH.Limits.NativeEscapeApplicability
import SixBirdsBH.Limits.Hiddenness.NativeGapMomentReturn
import SixBirdsBH.Replica.Scrambling.HaarPauliColumn
import SixBirdsBH.Replica.Gravitational.BohrSoftStreamingNativeReturn
import Mathlib.Analysis.Matrix.Order

/-! Adjacent-edge assembly of the two published operator-norm estimates of
Brandão–Harrow–Horodecki, arXiv:1208.0692v3, Theorem 5(1) and (128).
The two local wires and all spectator coordinates are retained at every copy. -/
noncomputable section
open scoped ComplexOrder Matrix Kronecker MatrixOrder Matrix.Norms.L2Operator
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling MeasureTheory

namespace SixBirdsBH.Limits.Hiddenness.AdjacentHaarComparison
abbrev Idx (h : ℕ) (I : Type) := (Fin h → I) × (Fin h → I)
abbrev Op (I : Type) := Matrix I I ℂ
abbrev Site := Basis Bool
open SixBirdsBH.Replica.Gravitational SixBirdsBH.Limits.NativeWordSource

def balanced {I : Type} (h : ℕ) (U : Op I) : Op (Idx h I) := fun x y =>
  (∏ i, U (x.1 i) (y.1 i)) * star (∏ i, U (x.2 i) (y.2 i))

local instance {I : Type} [Fintype I] [DecidableEq I] : MeasurableSpace (Op I) := borel _
local instance {I : Type} [Fintype I] [DecidableEq I] : BorelSpace (Op I) := ⟨rfl⟩

def haar {I : Type} [Fintype I] [DecidableEq I] (h : ℕ) : Op (Idx h I) := fun x y =>
  ∫ u : Matrix.unitaryGroup I ℂ, balanced h u.val x y ∂frameHaar

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The selected adjacent wires go to the false and true positions of Bool.
The other physical wires keep their own labels. -/
def edgeSplit {n : ℕ} (order : W ≃ Fin (n+2)) (i : Fin (n+1)) :=
  (pairSplit (order.symm i.castSucc) (order.symm i.succ)
    (fun he => (Fin.ne_of_lt i.castSucc_lt_succ) (order.symm.injective he))).symm

def edge {n : ℕ} (order : W ≃ Fin (n+2)) (i : Fin (n+1)) :=
  wireSplitBasisEquiv (edgeSplit order i)

def splitCopies {I J K : Type} (h : ℕ) (e : I ≃ J × K) :
    Idx h I ≃ Idx h J × Idx h K where
  toFun x := (((fun t => (e (x.1 t)).1), fun t => (e (x.2 t)).1),
              ((fun t => (e (x.1 t)).2), fun t => (e (x.2 t)).2))
  invFun x := ((fun t => e.symm (x.1.1 t,x.2.1 t)), fun t => e.symm (x.1.2 t,x.2.2 t))
  left_inv _ := by simp
  right_inv _ := by simp

def lift {J K I : Type} [DecidableEq K] (e : I ≃ J × K) (A : Op J) : Op I :=
  (A ⊗ₖ (1 : Op K)).submatrix e e

def edgeAverage {n h : ℕ} (order : W ≃ Fin (n+2)) (A : Op (Idx h Site)) : Op (Idx h (Basis W)) :=
  ((n+1:ℝ)⁻¹) • ∑ i : Fin (n+1), lift (splitCopies h (edge order i)) A

def gateAverage {J : Type} [Fintype J] (h : ℕ) (G : J → Op Site) : Op (Idx h Site) :=
  (Fintype.card J : ℝ)⁻¹ • ∑ i, balanced h (G i)

def denominator (d n h : ℕ) : ℝ :=
  42500 * n * (⌈Real.logb d (4*h)⌉₊ : ℝ)^2 * (d:ℝ)^2 *
    (h:ℝ)^5 * (h:ℝ)^((31/10:ℝ)/Real.log d)

/-- Qubit specialization of Theorem 5(1), in the balanced tuple basis.
The exponent uses natural logarithms except inside the stated ceiling. -/
def bhhThm5Qubits : Prop := ∀ (W : Type) [Fintype W] [DecidableEq W] (n h : ℕ)
  (order : W ≃ Fin (n+2)), 0 < h →
  ‖edgeAverage order (haar (I := Site) h) - haar (I := Basis W) h‖ ≤
    1 - (denominator 2 (n+2) h)⁻¹

/-- The uniform local estimate (128) for any specified admissible gate set.
Its algebraicity, inverses and universality are applicability duties. -/
def bhhLocal128 {J : Type} [Fintype J] (G : J → Op Site) : Prop :=
  ∃ l : ℝ, 0 ≤ l ∧ l < 1 ∧ ∀ h : ℕ, 0 < h → ‖gateAverage h G - haar h‖ ≤ l

/-- The gate-set quantifiers of §VI, (127)–(128). Universality here is on
SU(4), as required of the determinant-one gates of Corollary 7. Scalar
unitaries act trivially on every balanced power. -/
def bhhPublished128 : Prop := ∀ (J : Type) [Fintype J] [Nonempty J]
    (G : J → Matrix.unitaryGroup Site ℂ), Function.Injective G →
    (∀ j, (G j).val.det = 1) → (∀ j a b, IsAlgebraic ℚ ((G j).val a b)) →
    (∀ j, ∃ t, (G t).val = (G j).valᴴ) →
    (∀ U : Matrix.specialUnitaryGroup Site ℂ,
      U.val ∈ (Submonoid.closure (Set.range (fun j => (G j).val))).topologicalClosure) →
    bhhLocal128 (fun j => (G j).val)

theorem qubit_constant (n h : ℕ) (hh : 0 < h) :
    denominator 2 n h = 170000 * n * (⌈Real.logb 2 (4*h)⌉₊ : ℝ)^2 *
        (h:ℝ)^(5+(31/10:ℝ)/Real.log 2) := by
  rw [Real.rpow_add (by exact_mod_cast hh : (0:ℝ) < h)]
  norm_num [denominator, Real.rpow_ofNat]; ring

/-- Restrict the norm estimate to the orthogonal complement of P. This
gives 1-l as the energy coefficient even for negative gate eigenvalues. -/
theorem norm_to_energy {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (M P : Op I) (hM : M.IsHermitian) (hP : P.IsHermitian) (hPP : P*P=P)
    (hMP : M*P=P) (hPM : P*M=P) {l : ℝ} (hd : ‖M-P‖ ≤ l) :
    (1-l) • (1-P) ≤ 1-M := by
  letI : CStarAlgebra (Op I) := {}
  have hs : IsSelfAdjoint (M-P) := hM.sub hP
  have h := hs.le_algebraMap_norm_self
  have h' : M-P ≤ l • (1 : Op I) := by
    refine h.trans ?_
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_right hd (by positivity)
  have hc := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h')).conjTranspose_mul_mul_same (1-P)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq] at hc
  have he : (1-P)*(l • (1:Op I)-(M-P))*(1-P) = (1-M)-(1-l) • (1-P) := by
    simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, one_mul, mul_one,
      hMP, hPM, hPP, sub_smul, one_smul, smul_sub]
    abel
  exact sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr (he ▸ hc))

theorem lift_mono {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq K]
    (e : I ≃ J × K) {A B : Op J} (h : A ≤ B) : lift e A ≤ lift e B := by
  have hp := ((Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).kronecker
    (Matrix.PosSemidef.one (n := K) (R := ℂ))).submatrix e
  apply sub_nonneg.mp
  apply Matrix.nonneg_iff_posSemidef.mpr
  convert hp using 1
  ext i j
  simp [lift, sub_mul]

private theorem lift_sub {I J K : Type} [DecidableEq K] (e : I ≃ J × K) (A B : Op J) :
    lift e (A-B) = lift e A - lift e B := by
  ext i j; simp [lift, sub_mul]

private theorem lift_one {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (e : I ≃ J × K) : lift e 1 = 1 := by
  simp [lift, Matrix.submatrix_one_equiv]

private theorem lift_smul {I J K : Type} [DecidableEq K] (e : I ≃ J × K) (r : ℝ) (A : Op J) :
    lift e (r • A) = r • lift e A := by
  simp [lift, Matrix.smul_kronecker, Matrix.submatrix_smul]

theorem edge_energy {n h : ℕ} (order : W ≃ Fin (n+2)) (P M : Op (Idx h Site)) (k : ℝ)
    (hl : k • (1-P) ≤ 1-M) :
    k • (1-edgeAverage order P) ≤ 1-edgeAverage order M := by
  let E (i : Fin (n+1)) := splitCopies h (edge order i)
  have local_bound (i : Fin (n+1)) : k • (1-lift (E i) P) ≤ 1-lift (E i) M := by
    simpa only [lift_smul, lift_sub, lift_one] using lift_mono (E i) hl
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => local_bound i)
  have hw : (0:ℝ) < (n+1:ℝ) := by positivity
  have hb := smul_le_smul_of_nonneg_left hsum (inv_nonneg.mpr hw.le)
  simp only [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add,
    Nat.cast_one, smul_sub, smul_comm (n+1:ℝ)⁻¹ k, smul_smul, inv_mul_cancel₀ hw.ne',
    one_smul] at hb
  rw [show (n+1:ℝ)⁻¹ * (k * (n+1)) = k by field_simp] at hb
  simpa only [edgeAverage, smul_sub, smul_smul] using hb

section Haar
open NativeGapMomentReturn Measure
variable {I : Type} [Fintype I] [DecidableEq I]
local instance : CompactSpace (Matrix.unitaryGroup I ℂ) := matrixUnitary_compact
local instance : IsProbabilityMeasure (frameHaar (I := I)) := isProbabilityMeasure_frameHaar
local instance : Measure.IsHaarMeasure (frameHaar (I := I)) := by unfold frameHaar; infer_instance

local instance : IsMulRightInvariant (frameHaar (I:=I)) :=
  ⟨fun V => (frameHaar_right_mul V).map_eq⟩
local instance : IsInvInvariant (frameHaar (I:=I)) := by
  let μ := frameHaar (I:=I)
  haveI : IsHaarMeasure μ.inv := {}
  haveI : IsProbabilityMeasure μ.inv := by
    rw [inv_def]
    exact Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  exact ⟨isHaarMeasure_eq_of_isProbabilityMeasure μ.inv μ⟩

omit [DecidableEq I] in
private theorem bal_mul (h : ℕ) (U V : Op I) :
    balanced h (U*V) = balanced h U * balanced h V := by
  ext x y
  change tensorPower h (U*V) x.1 y.1 * star (tensorPower h (U*V) x.2 y.2) = _
  rw [tensorPower_mul]
  simp only [balanced, tensorPower, Matrix.mul_apply, star_sum,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [star_mul]; ring

private theorem bal_cont (h : ℕ) (x y : Idx h I) :
    Continuous (fun u : Matrix.unitaryGroup I ℂ => balanced h u.val x y) := by
  unfold balanced
  have entry (a b : I) : Continuous (fun u : Matrix.unitaryGroup I ℂ => u.val a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
  exact (continuous_finset_prod _ (fun i _ => entry _ _)).mul
    (continuous_star.comp (continuous_finset_prod _ (fun i _ => entry _ _)))

private theorem bal_int (h : ℕ) (x y : Idx h I) :
    Integrable (fun u : Matrix.unitaryGroup I ℂ => balanced h u.val x y) frameHaar :=
  (bal_cont h x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Left translation of normalized Haar supplies the fixed part for every gate. -/
theorem gate_fixes_haar (h : ℕ) (u : Matrix.unitaryGroup I ℂ) :
    balanced h u.val * haar h = haar h := by
  ext x y
  simp only [Matrix.mul_apply, haar, ← integral_const_mul]
  rw [← integral_finset_sum _ (fun j _ => (bal_int h j y).const_mul _)]
  have he (v : Matrix.unitaryGroup I ℂ) :
      ∑ j, balanced h u.val x j * balanced h v.val j y = balanced h (u*v).val x y :=
    (congrFun (congrFun (bal_mul h u.val v.val) x) y).symm
  simp only [he]
  exact integral_mul_left_eq_self (fun v : Matrix.unitaryGroup I ℂ => balanced h v.val x y) u

theorem haar_idempotent (h : ℕ) : (haar (I := I) h)*(haar h) = haar h := by
  ext x y
  change (∑ j, (∫ u : Matrix.unitaryGroup I ℂ, balanced h u.val x j ∂frameHaar) *
    haar h j y) = _
  simp only [← integral_mul_const]
  rw [← integral_finset_sum _ (fun j _ => (bal_int h x j).mul_const _)]
  have he (u : Matrix.unitaryGroup I ℂ) :
      ∑ j, balanced h u.val x j * haar h j y = haar h x y :=
    congrFun (congrFun (gate_fixes_haar h u) x) y
  simp [he]

theorem haar_hermitian (h : ℕ) : (haar (I := I) h).IsHermitian := by
  ext x y
  change star (∫ u : Matrix.unitaryGroup I ℂ, balanced h u.val y x ∂frameHaar) = _
  rw [Complex.star_def, ← integral_conj]
  have he (u : Matrix.unitaryGroup I ℂ) :
      starRingEnd ℂ (balanced h u.val y x) = balanced h u⁻¹.val x y := by
    change star (balanced h u.val y x) = balanced h u.valᴴ x y
    simp [balanced, Matrix.conjTranspose_apply, star_prod]
  simp only [he]
  exact integral_inv_eq_self (fun v : Matrix.unitaryGroup I ℂ => balanced h v.val x y) frameHaar

end Haar

private theorem bal_adj {I : Type} (h : ℕ) (u : Op I) :
    (balanced h u)ᴴ = balanced h uᴴ := by
  ext i j; simp [balanced, Matrix.conjTranspose_apply, star_prod]

private theorem avg_hermitian {J : Type} [Fintype J] (h : ℕ) (G : J → Op Site)
    (invG : J ≃ J) (hi : ∀ j, (G j)ᴴ = G (invG j)) : (gateAverage h G).IsHermitian := by
  unfold Matrix.IsHermitian gateAverage
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sum, bal_adj, hi]
  rw [Equiv.sum_comp invG (fun j => balanced h (G j))]

private theorem edge_hermitian {n h : ℕ} (order : W ≃ Fin (n+2)) (A : Op (Idx h Site)) (ha : A.IsHermitian) :
    (edgeAverage order A).IsHermitian := by
  unfold Matrix.IsHermitian edgeAverage lift
  simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kronecker, ha.eq, Matrix.conjTranspose_one]

/-- Comparison on the actual adjacent tensor blocks. On the orthogonal
complement of the full Haar projection the subtractive Haar term vanishes. -/
theorem published_adjacent_energy {J : Type} [Fintype J] [Nonempty J]
    (G : J → Matrix.unitaryGroup Site ℂ) (invG : J ≃ J)
    (hi : ∀ j, (G j).valᴴ = (G (invG j)).val)
    (published5 : bhhThm5Qubits) (published128 : bhhLocal128 (fun j => (G j).val)) :
    ∃ k : ℝ, 0 < k ∧ ∀ (W : Type) [Fintype W] [DecidableEq W] (n h : ℕ) (order : W ≃ Fin (n+2)), 0 < h →
      ((k / denominator 2 (n+2) h) • (1 : Op (Idx h (Basis W))) -
        k • haar h) ≤ 1-edgeAverage order (gateAverage h (fun j => (G j).val)) := by
  obtain ⟨l,_,hl,hm⟩ := published128
  refine ⟨1-l, sub_pos.mpr hl, ?_⟩
  intro W _ _ n h order hh
  let M := gateAverage h (fun j => (G j).val)
  let P := haar (I:=Site) h
  have hmH : M.IsHermitian := avg_hermitian h _ invG hi
  have hpH : P.IsHermitian := haar_hermitian h
  have hmP : M*P=P := by
    dsimp [M,gateAverage,P]
    rw [Matrix.smul_mul, Finset.sum_mul]
    simp only [gate_fixes_haar, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card J : ℝ) ≠ 0),
      one_smul]
  have hpM : P*M=P := by
    simpa only [Matrix.conjTranspose_mul, hpH.eq, hmH.eq] using congrArg Matrix.conjTranspose hmP
  have hsite := norm_to_energy M P hmH hpH (haar_idempotent h) hmP hpM (hm h hh)
  have hadj := edge_energy order P M (1-l) hsite
  let H := edgeAverage order P
  let A := haar (I:=Basis W) h
  let g := (denominator 2 (n+2) h)⁻¹
  have hHS : IsSelfAdjoint (H-A) := (edge_hermitian order P hpH).sub (haar_hermitian h)
  letI : CStarAlgebra (Op (Idx h (Basis W))) := {}
  have hHA : H-A ≤ (1-g) • (1 : Op _) := by
    have := hHS.le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at this
    exact this.trans (smul_le_smul_of_nonneg_right (published5 W n h order hh) (by positivity))
  have hpaid : g • (1 : Op _) - A ≤ 1-H := by
    rw [sub_smul, one_smul] at hHA
    apply sub_nonneg.mp
    convert sub_nonneg.mpr hHA using 1; abel
  have h := (smul_le_smul_of_nonneg_left hpaid (sub_nonneg.mpr hl.le)).trans hadj
  simpa only [div_eq_mul_inv, smul_sub, smul_smul, g] using h

section LocalDensity
open NativeEscapeApplicability

abbrev Phase := rootsOfUnity 16 ℂ
def scalar (p : Phase) : ℂ := (p.val : ℂ)

private def phaseHull (K : Submonoid (Op Site)) : Submonoid (Op Site) where
  carrier := {U | ∃ p : Phase, scalar p • U ∈ K}
  one_mem' := ⟨1,by simp [scalar]⟩
  mul_mem' := by
    rintro a b ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p*q,?_⟩
    simpa [scalar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (q.val : ℂ) (p.val : ℂ)] using K.mul_mem hp hq

/-- Finite central phases suffice to lift projective universality back to
literal SU(4). The three finite checks below are performed in Q[z]/(z^8+1)
by check_bhh_comparison_gates.py. -/
theorem normalized_local_dense {J : Type} (G : J → Op Site)
    (detG : ∀ j, (G j).det = 1)
    (letters : ∀ g : NativeLetter Bool, ∃ p : Phase,
      scalar p • g.matrix ∈ Submonoid.closure (Set.range G))
    (central : ∀ p : Phase, scalar p ^ 4 = 1 →
      scalar p⁻¹ • (1 : Op Site) ∈ Submonoid.closure (Set.range G))
    (U : Matrix.specialUnitaryGroup Site ℂ) :
    U.val ∈ (Submonoid.closure (Set.range G)).topologicalClosure := by
  let S := Submonoid.closure (Set.range G)
  let K := S.topologicalClosure
  have hc : IsClosed (phaseHull K : Set (Op Site)) := by
    have he : (phaseHull K : Set (Op Site)) =
        ⋃ p : Phase, (fun a : Op Site => scalar p • a) ⁻¹' (K : Set (Op Site)) := by
      ext a; simp [phaseHull]
    rw [he]
    exact isClosed_iUnion_of_finite fun p => S.isClosed_topologicalClosure.preimage
      (continuous_const.smul continuous_id)
  have hwords : exactNativeWords Bool ≤ phaseHull K := by
    rintro A ⟨w,rfl⟩
    induction w with
    | nil => simpa [nativeListMatrix, Decoding.placedWordMatrix] using (phaseHull K).one_mem
    | cons g w ih =>
      have hg : g.matrix ∈ phaseHull K := by
        obtain ⟨p,hp⟩ := letters g
        exact ⟨p,S.le_topologicalClosure hp⟩
      exact (phaseHull K).mul_mem ih hg
  have hU := (exactNativeWords Bool).topologicalClosure_minimal hwords hc
      (specialUnitary_mem_exactNativeClosure false U)
  obtain ⟨p,hp⟩ := hU
  let D : Submonoid (Op Site) := (⊥ : Submonoid ℂ).comap Matrix.detMonoidHom
  have hS : S ≤ D := Submonoid.closure_le.mpr (by rintro A ⟨j,rfl⟩; exact detG j)
  have hD : IsClosed (D : Set (Op Site)) := by
    change IsClosed {m : Op Site | m.det = 1}
    exact isClosed_eq (continuous_id.matrix_det) continuous_const
  have hdet : (scalar p • U.val).det = 1 := S.topologicalClosure_minimal hS hD hp
  have h4 : Fintype.card Site = 4 := by decide
  have huDet : U.val.det = 1 := U.property.2
  rw [Matrix.det_smul, h4, huDet, mul_one] at hdet
  have hb := K.mul_mem (S.le_topologicalClosure (central p hdet)) hp
  simpa [scalar, Matrix.smul_mul, Matrix.mul_smul, smul_smul] using hb

end LocalDensity

section PhysicalAction
open NativeGapMomentReturn

theorem balanced_lift {I J K : Type} [Fintype K] [DecidableEq K]
    (h : ℕ) (e : I ≃ J × K) (U : Op J) :
    balanced h (lift e U) = lift (splitCopies h e) (balanced h U) := by
  ext x y
  let cx := splitCopies h e x
  let cy := splitCopies h e y
  have f (a b : Fin h → I) :
      (∏ i, lift e U (a i) (b i)) =
        (∏ i, U (e (a i)).1 (e (b i)).1) *
          (1 : Op (Fin h → K)) (fun i => (e (a i)).2) (fun i => (e (b i)).2) := by
    change (∏ i, U _ _ * (1 : Op K) _ _) = _
    rw [Finset.prod_mul_distrib]
    congr 1
    exact congrFun (congrFun (tensorPower_one (I:=K) h) _) _
  change (∏ i, lift e U (x.1 i) (y.1 i)) * star (∏ i, lift e U (x.2 i) (y.2 i)) =
    balanced h U cx.1 cy.1 * (1 : Op _) cx.2 cy.2
  rw [f,f]
  change ((∏ i, U (cx.1.1 i) (cy.1.1 i)) * (1 : Op _) cx.2.1 cy.2.1) *
      star ((∏ i, U (cx.1.2 i) (cy.1.2 i)) * (1 : Op _) cx.2.2 cy.2.2) = _
  by_cases h₁ : cx.2.1 = cy.2.1 <;> by_cases h₂ : cx.2.2 = cy.2.2 <;>
    simp [Matrix.one_apply, Prod.ext_iff, h₁, h₂, balanced]

theorem balanced_mulVec {I : Type} [Fintype I] [DecidableEq I] (h : ℕ)
    (U : Op I) (hU : IsEncoding U) (v : HS.HermitianSpace (Fin h → I)) :
    balanced h U *ᵥ (fun x => HS.toMatrix v x.1 x.2) =
      fun x => HS.toMatrix (kCopyAction h U hU v) x.1 x.2 := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, balanced, toMatrix_kCopyAction,
    Matrix.mul_apply, tensorPower, Matrix.conjTranspose_apply, ← star_prod, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem haar_kills_orthogonal {W : Type} [Fintype W] [DecidableEq W] (h : ℕ)
    (v : KMomentSpace W h) (hv : v ∈ (haarInvariant (W:=W) h)ᗮ) :
    haar (I:=Basis W) h *ᵥ (fun x => HS.toMatrix v x.1 x.2) = 0 := by
  have hz : haarAverage (W:=W) h v = 0 := by
    rw [haarAverage_eq_starProjection]
    exact (Submodule.ker_starProjection (haarInvariant (W:=W) h) ▸ hv :
      v ∈ (haarInvariant (W:=W) h).starProjection.ker)
  funext x
  change (∑ j, (∫ u : Matrix.unitaryGroup (Basis W) ℂ, balanced h u.val x j ∂frameHaar) *
    HS.toMatrix v j.1 j.2) = 0
  simp only [← integral_mul_const]
  rw [← integral_finset_sum _ (fun j _ => (bal_int h x j).mul_const _)]
  let ev : KMomentSpace W h →L[ℝ] ℂ :=
    ((EuclideanSpace.proj (𝕜 := ℂ) x).restrictScalars ℝ).comp (HS.hermitianSubmodule _).subtypeL
  have pt (u : Matrix.unitaryGroup (Basis W) ℂ) :
      ∑ j : Idx h (Basis W), balanced h u.val x j * HS.toMatrix v j.1 j.2 =
        ev (kCopyAction h u.val (Matrix.mem_unitaryGroup_iff'.mp u.property) v) :=
    congrFun (balanced_mulVec h u.val (Matrix.mem_unitaryGroup_iff'.mp u.property) v) x
  simp only [pt]
  rw [ev.integral_comp_comm (kCopyAction_unitary_integrable (W:=W) h v)]
  change ev (haarAverage (W:=W) h v) = 0
  simp [hz]

private theorem real_pairing {I : Type} [Fintype I] (v w : HS.HermitianSpace I) :
    (star (fun x : I × I => HS.toMatrix v x.1 x.2) ⬝ᵥ
      (fun x : I × I => HS.toMatrix w x.1 x.2)).re = inner ℝ v w := by
  rw [HS.inner_eq_sum]
  simp only [dotProduct, Fintype.sum_prod_type, Complex.re_sum, Pi.star_apply]

/-- Pull a balanced-matrix energy certificate back to the real Hermitian
carrier used by the native-word transfer. -/
theorem native_energy {W : Type} [Fintype W] [DecidableEq W] (h : ℕ)
    (M : Op (Idx h (Basis W))) (k γ : ℝ)
    (hM : γ • (1 : Op _) - k • haar h ≤ 1 - M)
    (v w : KMomentSpace W h) (hv : v ∈ (haarInvariant (W:=W) h)ᗮ)
    (hw : M *ᵥ (fun x => HS.toMatrix v x.1 x.2) = fun x => HS.toMatrix w x.1 x.2) :
    γ * ‖v‖^2 ≤ inner ℝ v (v-w) := by
  let V := fun x : Idx h (Basis W) => HS.toMatrix v x.1 x.2
  have hp := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hM)).dotProduct_mulVec_nonneg V
  have hz : haar h *ᵥ V = 0 := haar_kills_orthogonal h v hv
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hz, smul_zero,
    sub_zero, dotProduct_sub, dotProduct_smul] at hp
  have he := (Complex.nonneg_iff.mp hp).1
  dsimp only [V] at he
  rw [hw] at he
  simp only [Complex.sub_re, Complex.smul_re, smul_eq_mul, real_pairing,
    real_inner_self_eq_norm_sq] at he
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith

/-- Use the very same pair of wire labels in the comparison word and in the
tensor split of the published chain. -/
def placeComparison (e : Bool ↪ W) : ComparisonGate Bool → ComparisonGate W
  | .id => .id
  | .h q => .h (e q)
  | .t q => .t (e q)
  | .tinv q => .tinv (e q)
  | .cx p => .cx ⟨(e p.val.1,e p.val.2), fun h => p.property (e.injective h)⟩
  | .cxinv p => .cxinv ⟨(e p.val.1,e p.val.2), fun h => p.property (e.injective h)⟩

private theorem letter_lift {K : Type} [Fintype K] [DecidableEq K]
    (φ : W ≃ Bool ⊕ K) (g : NativeLetter Bool) :
    (liftNativeLetter (Function.Embedding.inl.trans φ.symm.toEmbedding) g).matrix =
      lift (wireSplitBasisEquiv φ) g.matrix := by
  let E := wireSplitBasisEquiv φ
  have hh := nativeListMatrix_lift_equiv φ [g]
  simp only [liftNativeWord, List.map_cons, List.map_nil, nativeListMatrix,
    Decoding.placedWordMatrix, one_mul] at hh
  ext x y
  have ht := congrFun (congrFun hh (E x)) (E y)
  simpa only [lift, Matrix.submatrix_apply, E, Equiv.symm_apply_apply] using ht

theorem comparison_lift {K : Type} [Fintype K] [DecidableEq K]
    (φ : W ≃ Bool ⊕ K) (g : ComparisonGate Bool) :
    (placeComparison (Function.Embedding.inl.trans φ.symm.toEmbedding) g).matrix =
      lift (wireSplitBasisEquiv φ) g.matrix := by
  have adj (A : Op Site) : (lift (wireSplitBasisEquiv φ) A)ᴴ =
      lift (wireSplitBasisEquiv φ) Aᴴ := by
    simp [lift, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_submatrix]
  cases g with
  | id => exact (lift_one _).symm
  | h q => exact letter_lift φ (.single .h q)
  | t q => exact letter_lift φ (.single .t q)
  | tinv q => exact (congrArg Matrix.conjTranspose (letter_lift φ (.single .t q))).trans (adj _)
  | cx p => exact letter_lift φ (.cx p)
  | cxinv p => exact (congrArg Matrix.conjTranspose (letter_lift φ (.cx p))).trans (adj _)

def edgeGate {n : ℕ} (order : W ≃ Fin (n+2)) (i : Fin (n+1)) (g : ComparisonGate Bool) :=
  placeComparison (Function.Embedding.inl.trans (edgeSplit order i).symm.toEmbedding) g

private theorem lift_sum {I J K T : Type} [Fintype T] [DecidableEq K]
    (e : I ≃ J × K) (A : T → Op J) :
    lift e (∑ j, A j) = ∑ j, lift e (A j) := by
  ext x y
  simp [lift, Matrix.sum_apply, Finset.sum_mul]

theorem edge_action {J : Type} [Fintype J] [Nonempty J] {n : ℕ}
    (order : W ≃ Fin (n+2)) (h : ℕ) (g : J → ComparisonGate Bool)
    (z : J → ℂ) (hz : ∀ j, ‖z j‖ = 1) (v : KMomentSpace W h) :
    edgeAverage order (gateAverage h (fun j => z j • (g j).matrix)) *ᵥ
      (fun x => HS.toMatrix v x.1 x.2) = fun x =>
      HS.toMatrix (∑ p : Fin (n+1) × J, (FiniteLaw.uniform _).mass p •
        kComparisonAction h (edgeGate order p.1 (g p.2)) v) x.1 x.2 := by
  let V := fun x : Idx h (Basis W) => HS.toMatrix v x.1 x.2
  have hv (i : Fin (n+1)) (j : J) :
      lift (splitCopies h (edge order i)) (balanced h (z j • (g j).matrix)) *ᵥ V =
        fun x => HS.toMatrix (kComparisonAction h (edgeGate order i (g j)) v) x.1 x.2 := by
    rw [← balanced_lift]
    have hm : lift (edge order i) (z j • (g j).matrix) =
        z j • (edgeGate order i (g j)).matrix := by
      rw [edgeGate, comparison_lift]
      simp [edge, lift, Matrix.smul_kronecker, Matrix.submatrix_smul]
    rw [hm, balanced_mulVec h _ (smul_isEncoding _ (hz j) _ (edgeGate order i (g j)).isometry) v,
      kCopyAction_smul h (z j) (hz j) _ (edgeGate order i (g j)).isometry]
    rfl
  change _ *ᵥ V = _
  simp only [edgeAverage, gateAverage, lift_smul, lift_sum, Matrix.smul_mulVec,
    Matrix.sum_mulVec, hv]
  funext x
  simp only [Pi.smul_apply, Finset.sum_apply, FiniteLaw.uniform, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv_rev,
    Fintype.sum_prod_type, NativeMomentPurity.toMatrix_sum, HS.toMatrix_smul,
    Matrix.sum_apply, Matrix.smul_apply, Finset.smul_sum, smul_smul]
  simp only [mul_comm ((n:ℝ)+1)⁻¹ (Fintype.card J : ℝ)⁻¹]

/-- Return from the two published statements to the precise native gap
consumer. The local algebraic tests and density are required only on Bool,
once for all chain widths, orders and moment orders. -/
theorem native_comparison_gap {J : Type} [Fintype J] [Nonempty J]
    (g : J → ComparisonGate Bool) (z : J → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    (invG : J ≃ J) (published5 : bhhThm5Qubits) (published128 : bhhPublished128)
    (G : J → Matrix.unitaryGroup Site ℂ) (he : ∀ j, (G j).val = z j • (g j).matrix)
    (hinj : Function.Injective G) (hdet : ∀ j, (G j).val.det = 1)
    (halg : ∀ j a b, IsAlgebraic ℚ ((G j).val a b))
    (hi : ∀ j, (G j).valᴴ = (G (invG j)).val)
    (hdense : ∀ U : Matrix.specialUnitaryGroup Site ℂ,
      U.val ∈ (Submonoid.closure (Set.range (fun j => (G j).val))).topologicalClosure) :
    ∃ k : ℝ, 0 < k ∧ ∀ (W : Type) [Fintype W] [DecidableEq W] (n h : ℕ)
      (order : W ≃ Fin (n+2)), 0 < h → ∀ v ∈ (haarInvariant (W:=W) h)ᗮ,
      (k / denominator 2 (n+2) h)*‖v‖^2 ≤
        inner ℝ v (v-∑ p : Fin (n+1) × J, (FiniteLaw.uniform _).mass p •
          kComparisonAction h (edgeGate order p.1 (g p.2)) v) := by
  obtain ⟨k,hk,hkG⟩ := published_adjacent_energy G invG hi published5
    (published128 J G hinj hdet halg (fun j => ⟨invG j,(hi j).symm⟩) hdense)
  refine ⟨k,hk,?_⟩
  intro W _ _ n h order hh v hv
  apply native_energy h _ k _ (hkG W n h order hh) v _ hv
  simpa only [he] using edge_action order h g z hz v

/-- The order within each five-letter block agrees with the cyclotomic checker. -/
abbrev LetterIndex := Unit ⊕ (Bool × Fin 5)

def localGate : LetterIndex → ComparisonGate Bool
  | .inl _ => .id
  | .inr (q,t) =>
    let p : {p : Bool × Bool // p.1 ≠ p.2} := ⟨(q,!q),by cases q <;> decide⟩
    ![ComparisonGate.h q, .t q, .tinv q, .cx p, .cxinv p] t

def root16 : ℂ := Complex.exp ((Real.pi/8:ℝ) * Complex.I)
def localPhase : LetterIndex → ℂ
  | .inl _ => 1
  | .inr (_,t) => root16 ^ (![0,15,1,2,14] t : ℕ)

theorem localPhase_norm (j : LetterIndex) : ‖localPhase j‖ = 1 := by
  cases j with
  | inl => simp [localPhase]
  | inr p =>
    rcases p with ⟨q,t⟩
    simp [localPhase, root16, Complex.norm_exp]

def localUnitary (j : LetterIndex) : Matrix.unitaryGroup Site ℂ :=
  ⟨localPhase j • (localGate j).matrix, Matrix.mem_unitaryGroup_iff'.mpr
      (smul_isEncoding _ (localPhase_norm j) _ (localGate j).isometry)⟩

def inverseIndex : LetterIndex ≃ LetterIndex :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.swap (1 : Fin 5) 2).trans (Equiv.swap (3 : Fin 5) 4)))

/-- The only gate-specific inputs are exact tests on eleven four-by-four
matrices, a native generator and the finite central phases. -/
theorem selected_comparison_gap (published5 : bhhThm5Qubits) (published128 : bhhPublished128)
    (hinj : Function.Injective localUnitary) (hdet : ∀ j, (localUnitary j).val.det = 1)
    (halg : ∀ j a b, IsAlgebraic ℚ ((localUnitary j).val a b))
    (hi : ∀ j, (localUnitary j).valᴴ = (localUnitary (inverseIndex j)).val)
    (letters : ∀ g : NativeLetter Bool, ∃ p : Phase,
      scalar p • g.matrix ∈ Submonoid.closure (Set.range (fun j => (localUnitary j).val)))
    (central : ∀ p : Phase, scalar p ^ 4 = 1 →
      scalar p⁻¹ • (1 : Op Site) ∈ Submonoid.closure (Set.range (fun j => (localUnitary j).val))) :
    ∃ k : ℝ, 0 < k ∧ ∀ (W : Type) [Fintype W] [DecidableEq W] (n h : ℕ)
      (order : W ≃ Fin (n+2)), 0 < h → ∀ v ∈ (haarInvariant (W:=W) h)ᗮ,
      (k / denominator 2 (n+2) h)*‖v‖^2 ≤
        inner ℝ v (v-∑ p : Fin (n+1) × LetterIndex, (FiniteLaw.uniform _).mass p •
          kComparisonAction h (edgeGate order p.1 (localGate p.2)) v) :=
  native_comparison_gap localGate localPhase localPhase_norm inverseIndex published5 published128
    localUnitary (fun _ => rfl) hinj hdet halg hi
    (normalized_local_dense _ hdet letters central)

end PhysicalAction

#print axioms published_adjacent_energy
#print axioms norm_to_energy
#print axioms qubit_constant
#print axioms native_energy
#print axioms comparison_lift
#print axioms selected_comparison_gap
#print axioms normalized_local_dense
#print axioms native_comparison_gap
#print axioms edge_action
#print axioms edge_energy
#print axioms balanced_lift
#print axioms balanced_mulVec
#print axioms haar_kills_orthogonal
end SixBirdsBH.Limits.Hiddenness.AdjacentHaarComparison
