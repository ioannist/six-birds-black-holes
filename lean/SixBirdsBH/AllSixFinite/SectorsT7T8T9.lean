import SixBirdsBH.AllSixFinite.Schedule
import SixBirdsBH.Limits.NativeBudgetReturn
import SixBirdsBH.Decoding.T8
import SixBirdsBH.Singularity.Finite
import SixBirdsBH.Singularity.Localization.Frame
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section
open scoped BigOperators Matrix Kronecker
open SixBirdsQGGR SixBirdsBH.Evaporation
open SixBirdsBH.Limits.NativeBudgetReturn (adjoint_isometry density_encode_adjoint_cancel)

namespace SixBirdsBH.AllSixFinite

/-- Move the physical L,A register to the first factor of the clock-one chart. -/
def formationReadChart :
    (Basis (Fin 5) × Basis (Fin 0)) ≃
      (PairBasis × PUnit) × (PairBasis × (DiaryBasis × PUnit)) :=
  (blockChart classicalEnvironment).trans
    { toFun := fun x => (x.2.1,(x.1,x.2.2))
      invFun := fun x => (x.2.1,(x.1,x.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem formation_clock_one (d : Bool) (f : FormationFlag) :
    ((classicalState d f 1).reindex formationReadChart).marginalRight =
      formationPair (noReference (formationInput f)) := by
  unfold formationReadChart
  rw [← density_reindex_trans, classical_early_factorization]
  apply density_ext
  ext i j
  change (∑ z : PairBasis × (DiaryBasis × PUnit), bellCB.matrix z.1 z.1 *
    ((formationPair (noReference (formationInput f))).matrix i j *
      (diaryEvolution (noReference (diaryInput d)) 1).matrix z.2 z.2)) = _
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_assoc, ← Finset.mul_sum]
  change (∑ b : PairBasis, (bellCB.matrix b b * _) *
    Matrix.trace (diaryEvolution (noReference (diaryInput d)) 1).matrix) = _
  rw [(diaryEvolution (noReference (diaryInput d)) 1).trace_one]
  simp only [mul_one, ← Finset.sum_mul]
  change Matrix.trace bellCB.matrix * _ = _
  rw [bellCB.trace_one, one_mul]

def formationDecode : CMatrix (PairBasis × PUnit) (PairBasis × PUnit) :=
  (pairOperator ⊗ₖ (1 : CMatrix PUnit PUnit))ᴴ

private theorem formationEncode_isometry :
    IsEncoding (pairOperator ⊗ₖ (1 : CMatrix PUnit PUnit)) :=
  local_product_isometry _ _ pairOperator_isometry (by simp [IsEncoding])

theorem formationDecode_isometry : IsEncoding formationDecode :=
  adjoint_isometry _ formationEncode_isometry

def decodedClockOneFormation (d : Bool) (f : FormationFlag) : Density PairBasis :=
  ((((classicalState d f 1).reindex formationReadChart).marginalRight).encode
    formationDecode formationDecode_isometry).marginalRight

theorem t7_actual_formation_decode (d : Bool) (f : FormationFlag) :
    decodedClockOneFormation d f = basisState (formationFlagEquiv f) := by
  unfold decodedClockOneFormation
  rw [formation_clock_one]
  unfold formationPair formationDecode
  rw [density_encode_adjoint_cancel]
  apply density_ext
  ext i j
  change (∑ _ : PUnit, (formationInput f).matrix i j) = _
  simp [formationInput, formationFlagEquiv]

/-- The two columns in the upper block are unchanged. In the lower block
the target bit is flipped. The column chart is the decoded physical L,A. -/
def collisionLabel (f : FormationFlag) : Qubit :=
  if Bool.xor f.1 f.2 then 1 else 0

def interiorVX : CMatrix Qubit PairBasis :=
  fun i j => if i = collisionLabel (formationFlagEquiv.symm j) then 1 else 0

def interiorLow : CMatrix PairBasis Qubit :=
  fun j i => if j = formationFlagEquiv (false, decide (i = 1)) then 1 else 0

/-- Controlled-X keeps the input control and flips its target in precisely
the lower two columns of the decoded L,A chart. -/
theorem t7_controlled_x_block (a b i : Qubit) :
    interiorVX i (pairQubits.symm (a,b)) = cxMatrix (a,i) (a,b) := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> rfl

private theorem sum_pair_basis {M : Type*} [AddCommMonoid M] (g : PairBasis → M) :
    (∑ x : PairBasis, g x) = g (formationFlagEquiv (false,false)) +
      g (formationFlagEquiv (true,false)) +
      (g (formationFlagEquiv (false,true)) + g (formationFlagEquiv (true,true))) := by
  rw [← Equiv.sum_comp formationFlagEquiv, Fintype.sum_prod_type]
  simp [add_comm, add_left_comm]

theorem t7_low_transport : interiorVX * interiorLow = 1 ∧ IsEncoding interiorLow := by
  constructor
  · ext a b
    rw [Matrix.mul_apply, sum_pair_basis]
    fin_cases a <;> fin_cases b <;>
      norm_num [interiorVX, interiorLow, collisionLabel, Matrix.one_apply,
        formationFlagEquiv.apply_eq_iff_eq]
  · change interiorLowᴴ * interiorLow = 1
    ext a b
    rw [Matrix.mul_apply, sum_pair_basis]
    fin_cases a <;> fin_cases b <;>
      norm_num [Matrix.conjTranspose_apply, interiorLow, Matrix.one_apply,
        formationFlagEquiv.apply_eq_iff_eq]

theorem t7_wrong_global_transport :
    interiorVX * (1 : CMatrix PairBasis PairBasis) * interiorVXᴴ =
      (2 : ℂ) • (1 : CMatrix Qubit Qubit) := by
  rw [Matrix.mul_one]
  ext a b
  rw [Matrix.mul_apply, sum_pair_basis]
  fin_cases a <;> fin_cases b <;>
    norm_num [interiorVX, collisionLabel, Matrix.conjTranspose_apply, Matrix.one_apply]

theorem t7_rank_nullity :
    interiorVX.rank = 2 ∧ Module.finrank ℂ (LinearMap.ker interiorVX.mulVecLin) = 2 := by
  have hrank : interiorVX.rank = 2 := by
    have hu := Matrix.rank_mul_le_left interiorVX interiorLow
    rw [t7_low_transport.1, Matrix.rank_one] at hu
    have hl := Matrix.rank_le_card_height interiorVX
    change 2 ≤ _ at hu
    change _ ≤ 2 at hl
    omega
  refine ⟨hrank,?_⟩
  have h := interiorVX.mulVecLin.finrank_range_add_finrank_ker
  change interiorVX.rank + _ = _ at h
  rw [hrank, Module.finrank_fintype_fun_eq_card] at h
  have hc : Fintype.card PairBasis = 4 := by decide
  omega

/-- The raw map acts on the entire source-linked decoded formation density. -/
def interiorReturned (d : Bool) (f : FormationFlag) : CMatrix Qubit Qubit :=
  interiorVX * (decodedClockOneFormation d f).matrix * interiorVXᴴ

theorem t7_actual_collision_readout (d : Bool) (f : FormationFlag) :
    interiorReturned d f = (basisState (collisionLabel f)).matrix := by
  unfold interiorReturned
  rw [t7_actual_formation_decode]
  ext i j
  have he (k l : PairBasis) :
      (basisState (formationFlagEquiv f) : Density PairBasis).matrix k l =
        if l = formationFlagEquiv f then (if k = formationFlagEquiv f then 1 else 0) else 0 := by
    simp [basisState, Density.pure, Matrix.vecMulVec]
  have hi (l : PairBasis) :
      (interiorVX * (basisState (formationFlagEquiv f)).matrix) i l =
        if l = formationFlagEquiv f then interiorVX i (formationFlagEquiv f) else 0 := by
    rw [Matrix.mul_apply]
    by_cases h : l = formationFlagEquiv f <;> simp [he, h, mul_ite]
  simp only [Matrix.mul_apply, hi, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Matrix.conjTranspose_apply]
  by_cases a : i = collisionLabel f <;> by_cases b : j = collisionLabel f <;>
    simp [interiorVX, basisState, Density.pure, Matrix.vecMulVec, a, b]

theorem t7_orthogonal_basis_collisions (d : Bool) :
    interiorReturned d (false,false) = interiorReturned d (true,true) ∧
    interiorReturned d (false,true) = interiorReturned d (true,false) ∧
    Disjoint ({formationFlagEquiv (false,false)} : Set PairBasis) {formationFlagEquiv (true,true)} ∧
    Disjoint ({formationFlagEquiv (false,true)} : Set PairBasis) {formationFlagEquiv (true,false)} := by
  simp only [t7_actual_collision_readout]
  refine ⟨rfl,rfl,?_,?_⟩ <;> simp

private def labelKet (f : FormationFlag) : PairBasis → ℂ :=
  fun i => if i = formationFlagEquiv f then 1 else 0

theorem t7_normalized_orthogonal_inputs (f g : FormationFlag) :
    (∑ i : PairBasis, star (labelKet f i) * labelKet g i) =
      if f = g then 1 else 0 := by
  simp only [labelKet, apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Equiv.apply_eq_iff_eq]

theorem t7_low_exact_operator_transport (M : CMatrix Qubit Qubit) :
    interiorVX * (interiorLow * M * interiorLowᴴ) * interiorVXᴴ = M := by
  calc
    _ = (interiorVX * interiorLow) * M * (interiorVX * interiorLow)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = M := by rw [t7_low_transport.1, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

def interiorProbe (d : Bool) (f : FormationFlag) : ℝ :=
  ((decodedClockOneFormation d f).matrix (formationFlagEquiv (false,false))
    (formationFlagEquiv (false,false))).re

theorem t7_actual_probe (d : Bool) (f : FormationFlag) :
    interiorProbe d f = if f = (false,false) then 1 else 0 := by
  unfold interiorProbe
  rw [t7_actual_formation_decode]
  by_cases h : f = (false,false)
  · subst f
    simp [basisState, Density.pure, Matrix.vecMulVec]
  · have hh (e : formationFlagEquiv (false,false) = formationFlagEquiv f) : False :=
      h (formationFlagEquiv.injective e.symm)
    simp [basisState, Density.pure, Matrix.vecMulVec, h, Ne.symm h]

def collisionRadius (d : Bool) (c : ℝ) : ℝ :=
  max |interiorProbe d (false,false) - c| |interiorProbe d (true,true) - c|

theorem t7_exact_minimax_radii (d : Bool) :
    max |interiorProbe d (false,false) - 1| |interiorProbe d (false,false) - 1| = 0 ∧
    collisionRadius d 0 = 1 ∧ collisionRadius d 1 = 1 ∧
    collisionRadius d (1/2) = 1/2 ∧ ∀ c, (1/2 : ℝ) ≤ collisionRadius d c := by
  simp only [collisionRadius, t7_actual_probe, if_true, Bool.true_eq_false,
    Prod.mk.injEq, false_and, if_false]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun c => ?_⟩
  have h₁ := le_max_left |(1 : ℝ) - c| |0 - c|
  have h₂ := le_max_right |(1 : ℝ) - c| |0 - c|
  have h₃ := le_abs_self ((1 : ℝ) - c)
  have h₄ := neg_le_abs (0 - c : ℝ)
  linarith

/-- The actual D coordinate, independent of formation, isolated from the
clock-three exterior. The chart traces every other wire and the environment. -/
def clockThreeDiary (ρ : Density (Basis (Fin 5) × Basis (Fin 0))) : Density (DiaryBasis × PUnit) :=
  (ρ.reindex ((spectatorChart classicalEnvironment).trans (Equiv.prodComm _ _))).marginalRight

private theorem diary_source_at (d : Bool) (f : FormationFlag) (t : Fin 6) :
    clockThreeDiary (classicalState d f t) =
      diaryEvolution (noReference (diaryInput d)) t := by
  unfold clockThreeDiary
  rw [← density_reindex_trans, classical_state_blocks]
  apply density_ext
  ext i j
  change (∑ z, (spectatorEvolution (noReference (formationInput f)) t).matrix z z *
    (diaryEvolution (noReference (diaryInput d)) t).matrix i j) = _
  rw [← Finset.sum_mul]
  change Matrix.trace (spectatorEvolution (noReference (formationInput f)) t).matrix * _ = _
  rw [(spectatorEvolution (noReference (formationInput f)) t).trace_one, one_mul]

theorem t8_diary_clock_three (d : Bool) (f : FormationFlag) :
    clockThreeDiary (classicalState d f 3) =
      diaryEvolution (noReference (diaryInput d)) 3 := diary_source_at d f 3

theorem t8_diary_persists_to_four (d : Bool) (f : FormationFlag) :
    clockThreeDiary (classicalState d f 4) = clockThreeDiary (classicalState d f 3) := by
  rw [diary_source_at, diary_source_at]
  rfl

def diaryMarkerDecoder : CMatrix (DiaryBasis × PUnit) (DiaryBasis × PUnit) :=
  (diaryOperator 3 ⊗ₖ (1 : CMatrix PUnit PUnit))ᴴ

theorem diaryMarkerDecoder_isometry : IsEncoding diaryMarkerDecoder :=
  adjoint_isometry _ (local_product_isometry _ _
    (diaryOperator_isometry 3) (by simp [IsEncoding]))

def markerWord (d : Bool) : DiaryBasis × PUnit := (flagWord (diaryFlags d), PUnit.unit)

theorem t8_diary_actual_decoder (d : Bool) (f : FormationFlag) :
    (clockThreeDiary (classicalState d f 3)).encode diaryMarkerDecoder
      diaryMarkerDecoder_isometry = basisState (markerWord d) := by
  rw [t8_diary_clock_three]
  unfold diaryEvolution diaryMarkerDecoder
  rw [density_encode_adjoint_cancel]
  rw [noReference, diaryInput, basisState_reindex]
  rfl

theorem t8_marker_store_minimum {C : Type} [Fintype C]
    (store : DiaryBasis × PUnit → C) (read : C → Bool)
    (hread : ∀ d, read (store (markerWord d)) = d) : 2 ≤ Fintype.card C := by
  have hi : Function.Injective (store ∘ markerWord) := by
    intro a b h
    simpa [Function.comp_def, hread] using congrArg read h
  simpa using Fintype.card_le_of_injective (store ∘ markerWord) hi

theorem t8_marker_store_attained :
    ∃ (store : DiaryBasis × PUnit → Bool) (read : Bool → Bool),
      ∀ d, read (store (markerWord d)) = d :=
  ⟨fun z => decide (z.1 0 = 1), id, fun d => by cases d <;> rfl⟩

/-- The later read consumes the charged carrier alone. Its demanded bit
is the one certified by the actual clock-four source. -/
theorem t8_attained_later_marker (d : Bool) (f : FormationFlag) :
    let store (z : DiaryBasis × PUnit.{1}) : Bool := decide (z.1 0 = 1)
    let read (c : Bool) := c
    read (store (markerWord d)) = d ∧
      (clockThreeDiary (classicalState d f 4)).encode diaryMarkerDecoder
        diaryMarkerDecoder_isometry = basisState (markerWord d) := by
  dsimp only
  rw [t8_diary_persists_to_four, t8_diary_actual_decoder]
  exact ⟨by cases d <;> rfl,rfl⟩

theorem t8_diary_in_exterior_at_three :
    ∃ r : Radiation order 3, r.val = wD := ⟨⟨wD,by decide⟩,rfl⟩

/-- Z on the recovered diary puts all mass on its marker. The later
read consumes only the stored marker returned by this chart. -/
theorem t8_diary_marker_born (d : Bool) (f : FormationFlag) (m : DiaryBasis × PUnit.{1}) :
    (((clockThreeDiary (classicalState d f 3)).encode diaryMarkerDecoder
      diaryMarkerDecoder_isometry).matrix m m).re = if m = markerWord d then 1 else 0 := by
  rw [t8_diary_actual_decoder]
  by_cases h : m = markerWord d <;> simp [basisState, Density.pure, Matrix.vecMulVec,h]

open SixBirdsBH.Decoding.SurrogatePackaging
  SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion in
theorem t8_actual_spt6 :
    let N : ℚ := Fintype.card Bool - 1
    let s := SixBirdsBH.Decoding.T8.threeSlice N (by change 0 ≤ (2 : ℚ) - 1; norm_num)
    s.dist 0 2 = 8/3 ∧ (additive s).dist 0 2 = 2 ∧ (bottleneck s).dist 0 2 = 1 := by
  dsimp only
  have hN : ((Fintype.card Bool : ℚ) - 1) = 1 := by norm_num
  generalize_proofs hp
  revert hp
  rw [hN]
  intro hp
  obtain ⟨hb, ha, hr⟩ := SixBirdsBH.Decoding.T8.three_slice_endpoint 1 (by norm_num)
  exact ⟨by simpa using hr,by simpa using ha,hb⟩
 
open SixBirdsBH.Decoding.SurrogatePackaging
  SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion in
theorem t8_actual_spt6_perturbation (e : Dissimilarity (Fin 3)) (κ : ℚ) (hκ : 0 ≤ κ)
    (h : UniformBound (SixBirdsBH.Decoding.T8.threeSlice 1 (by norm_num)) e κ) :
    |2 - (additive e).dist 0 2| ≤ 2*κ ∧ |1 - (bottleneck e).dist 0 2| ≤ κ := by
  obtain ⟨hb,ha⟩ := SixBirdsBH.Decoding.T8.three_slice_stability 1 (by norm_num) e hκ h
  exact ⟨by simpa using ha,hb⟩

/-- Both directed two-wire gates have the same support requirement. -/
theorem t9_active_pair_iff (t : ℕ) :
    (∃ (b a : Hole order t), b.val = wB ∧ a.val = wA ∧ b ≠ a) ↔ t ≤ 3 := by
  constructor
  · rintro ⟨b,a,hb,_,_⟩
    have h := b.property
    change t ≤ (order b.val).val at h
    rw [hb] at h
    exact h
  · intro h
    refine ⟨⟨wB,h⟩,⟨wA,by change t ≤ 4; omega⟩,rfl,rfl,?_⟩
    exact fun e => (by decide : wB ≠ wA) (congrArg Subtype.val e)

theorem t9_pair_permanent_expiry (t : ℕ) (ht : 4 ≤ t) :
    ¬ ∃ (b a : Hole order t), b.val = wB ∧ a.val = wA ∧ b ≠ a :=
  fun h => (by omega : ¬ t ≤ 3) ((t9_active_pair_iff t).mp h)

open SixBirdsBH.Singularity.Localization

abbrev LocalizationCell := Qubit × Qubit
abbrev LocalizationSite := LocalizationCell × DiaryBasis

private def xReadAmplitude (cell : LocalizationCell) : ℂ :=
  ∑ l : Qubit, (SingleClifford.h.matrix hadamardCoefficient) cell.1 l *
    formationBellAmplitude (false,false) (pairQubits.symm (l,cell.2))

private theorem coefficient_real : star hadamardCoefficient = hadamardCoefficient := by
  simp [hadamardCoefficient]

private theorem xReadAmplitude_entry (c : LocalizationCell) :
    xReadAmplitude c = if c.1 = 1 ∧ c.2 = 1 then (-1/2 : ℂ) else 1/2 := by
  have hh : hadamardCoefficient * hadamardCoefficient = (1/2 : ℂ) := by
    simpa only [coefficient_real] using hadamardCoefficient_norm
  have hf (l a : Qubit) :
      formationBellAmplitude (false,false) (pairQubits.symm (l,a)) =
        if l = a then hadamardCoefficient else 0 := by
    fin_cases l <;> fin_cases a <;> rfl
  rcases c with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [xReadAmplitude, hf, Qubit, Fin.sum_univ_succ, SingleClifford.matrix, hh]

private theorem xReadAmplitude_norm (c : LocalizationCell) :
    Complex.normSq (xReadAmplitude c) = 1/4 := by
  rw [xReadAmplitude_entry]
  split <;> norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im]

/-- Rows are (X_L,Z_A,D). Columns are the two actual clock-one routes with
formation 00, and retain the same H_D as the physical schedule. -/
def localizationFrame : CMatrix LocalizationSite DiaryBasis :=
  fun i d => xReadAmplitude i.1 * diaryOperator 1 i.2 d

def localizationCells (c : LocalizationCell) : Finset LocalizationSite :=
  Finset.univ.map ⟨fun d => (c,d), fun _ _ h => congrArg Prod.snd h⟩

private theorem cell_card (c : LocalizationCell) : (localizationCells c).card = 2 := by
  simp [localizationCells, DiaryBasis, Qubit]

private theorem localization_frame_iso : localizationFrameᴴ * localizationFrame = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h (c : LocalizationCell) (d : DiaryBasis) :
      localizationFrameᴴ i (c,d) * localizationFrame (c,d) j =
        (1/4 : ℂ) * ((diaryOperator 1)ᴴ i d * diaryOperator 1 d j) := by
    change star (xReadAmplitude c * diaryOperator 1 d i) *
      (xReadAmplitude c * diaryOperator 1 d j) = _
    rw [star_mul]
    have hn : star (xReadAmplitude c) * xReadAmplitude c = (1/4 : ℂ) := by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, xReadAmplitude_norm]
      norm_num
    calc
      _ = (star (xReadAmplitude c) * xReadAmplitude c) *
        (star (diaryOperator 1 d i) * diaryOperator 1 d j) := by ring
      _ = _ := by rw [hn]; rfl
  simp_rw [h]
  set M := (diaryOperator 1)ᴴ * diaryOperator 1
  have hM : M = 1 := diaryOperator_isometry 1
  have hs : (∑ d : DiaryBasis, (1/4:ℂ) * ((diaryOperator 1)ᴴ i d * diaryOperator 1 d j)) =
      (1/4 : ℂ) * M i j := by rw [← Finset.mul_sum]; rfl
  simp_rw [hs]
  rw [hM]
  have hc : Fintype.card LocalizationCell = 4 := by decide
  rw [Finset.sum_const, Finset.card_univ, hc]
  simp

private theorem localization_ratio (v : LocalizationSite → ℂ) (hv : v ∈ frameSpace localizationFrame)
    (hne : v ≠ 0) (c : LocalizationCell) : cellRatio (localizationCells c) v = 1/4 := by
  obtain ⟨x, rfl⟩ := hv
  let y := (diaryOperator 1).mulVec x
  have h (z : LocalizationSite) :
      localizationFrame.mulVecLin x z = xReadAmplitude z.1 * y z.2 := by
    change (∑ k, (xReadAmplitude z.1 * diaryOperator 1 z.2 k) * x k) = _
    unfold y Matrix.mulVec dotProduct
    simp_rw [mul_assoc, ← Finset.mul_sum]
  have hp (z : LocalizationSite) :
      Complex.normSq (localizationFrame.mulVecLin x z) =
        (1/4 : ℝ) * Complex.normSq (y z.2) := by rw [h, Complex.normSq_mul, xReadAmplitude_norm]
  let N := ∑ d, Complex.normSq (y d)
  have he : energy (localizationFrame.mulVecLin x) = N := by
    unfold energy
    simp only [hp]
    rw [Fintype.sum_prod_type (α₁ := LocalizationCell) (α₂ := DiaryBasis)]
    simp_rw [← Finset.mul_sum]
    change (1/4 : ℝ) * (∑ _ : LocalizationCell, N) = N
    have hc : Fintype.card LocalizationCell = 4 := by decide
    rw [Finset.sum_const, Finset.card_univ, hc]
    simp
  have hc : cellEnergy (localizationCells c) (localizationFrame.mulVecLin x) = (1/4 : ℝ) * N := by
    simp only [cellEnergy, hp, localizationCells, Finset.sum_map, Function.Embedding.coeFn_mk,
      ← Finset.mul_sum]
    rfl
  have hn := energy_pos hne
  rw [he] at hn
  rw [cellRatio, he, hc, mul_div_cancel_right₀ _ (ne_of_gt hn)]

theorem t9_every_localization_cell (v : LocalizationSite → ℂ) (hv : v ∈ frameSpace localizationFrame)
    (hn : energy v = 1) (c : LocalizationCell) :
    cellEnergy (localizationCells c) v = 1/4 := by
  have hne : v ≠ 0 := by
    rintro rfl
    norm_num [energy] at hn
  simpa only [cellRatio, hn, div_one] using localization_ratio v hv hne c

private theorem localization_trace_diagonal (i : LocalizationSite) :
    ((frameProjector localizationFrame) i i).re = 1/4 := by
  unfold frameProjector
  rw [Matrix.mul_apply, Complex.re_sum]
  change (∑ d : DiaryBasis, (localizationFrame i d * star (localizationFrame i d)).re) = _
  simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, localizationFrame,
    Complex.normSq_mul, xReadAmplitude_norm, ← Finset.mul_sum]
  have hu : diaryOperator 1 * (diaryOperator 1)ᴴ = 1 :=
    mul_eq_one_comm.mp (diaryOperator_isometry 1)
  have he := congrArg (fun M : CMatrix DiaryBasis DiaryBasis => (M i.2 i.2).re) hu
  change (∑ j, diaryOperator 1 i.2 j * star (diaryOperator 1 i.2 j)).re = _ at he
  simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Matrix.one_apply_eq, Complex.one_re] at he
  rw [he, mul_one]

theorem t9_localization_exact :
    Fintype.card LocalizationCell = 4 ∧ (∀ c, (localizationCells c).card = 2) ∧
    Module.finrank ℂ (frameSpace localizationFrame) = 2 ∧
    localizationIndex (frameSpace localizationFrame) localizationCells = 1/4 ∧
    cellTraceCapacity localizationFrame localizationCells = 1/2 ∧ (1/2 : ℝ) < 1 := by
  have hr : Fintype.card DiaryBasis = 2 := by decide
  refine ⟨by decide, cell_card, (frame_dimension _ localization_frame_iso).trans hr, ?_, ?_, by norm_num⟩
  · apply le_antisymm
    · apply csSup_le (localization_candidates_nonempty _ _)
      rintro x (rfl | ⟨v,hv,hne,c,rfl⟩)
      · norm_num
      · rw [localization_ratio v hv hne c]
    · let u : DiaryBasis → ℂ := fun _ => 1
      let v := localizationFrame.mulVecLin u
      have hv : v ∈ frameSpace localizationFrame := ⟨u,rfl⟩
      have hne : v ≠ 0 := by
        intro he
        have hu : u = 0 := frame_injective _ localization_frame_iso
          (he.trans (map_zero _).symm)
        have h0 := congrFun hu (zeroWord (Fin 1))
        change (1:ℂ) = 0 at h0
        norm_num at h0
      apply le_csSup (localization_candidates_bounded _ _)
      exact Or.inr ⟨v,hv,hne,(0,0),(localization_ratio v hv hne (0,0)).symm⟩
  · have hs (c : LocalizationCell) :
        (∑ i ∈ localizationCells c, ((frameProjector localizationFrame) i i).re) = 1/2 := by
      simp only [localization_trace_diagonal, Finset.sum_const, cell_card]
      norm_num
    apply le_antisymm
    · unfold cellTraceCapacity
      apply csSup_le (show (traceCandidates localizationFrame localizationCells).Nonempty from ⟨0,Or.inl rfl⟩)
      rintro x (rfl | ⟨c,rfl⟩)
      · norm_num
      · rw [hs]
    · apply le_csSup (trace_candidates_bounded _ localization_frame_iso _)
      exact Or.inr ⟨(0,0),(hs (0,0)).symm⟩

theorem t9_symmetric_capacity_exact :
    symmetricCapacity localizationFrame 4 = 1/2 ∧ symmetricCapacity localizationFrame 4 < 1 := by
  have hc : Fintype.card DiaryBasis = 2 := by decide
  have hs : Fintype.card LocalizationSite = 8 := by decide
  have he : symmetricCapacity localizationFrame 4 = 1/2 := by
    norm_num [symmetricCapacity, localization_trace_diagonal, hc, hs]
  rw [he]
  norm_num

private def t9SiteChart :
    (PairBasis × (PairBasis × PUnit.{1}) × (DiaryBasis × PUnit.{1})) ≃
      LocalizationSite × (PairBasis × PUnit.{1} × PUnit.{1}) where
  toFun x := ((pairQubits x.2.1.1,x.2.2.1),(x.1,x.2.1.2,x.2.2.2))
  invFun x := (x.2.1,((pairQubits.symm x.1.1,x.2.2.1),(x.1.2,x.2.2.2)))
  left_inv x := by simp
  right_inv x := by simp

/-- The actual L,A,D marginal at clock 1. Its chart preserves the
computational L,A,D order before rotating L into the X basis. -/
def localizationInput (d : Bool) : Density LocalizationSite :=
  (((classicalState d (false,false) 1).reindex (blockChart classicalEnvironment)).reindex
      t9SiteChart).marginalRight

private def xReadOperator : CMatrix LocalizationSite LocalizationSite :=
  ((SingleClifford.h.matrix hadamardCoefficient) ⊗ₖ (1 : CMatrix Qubit Qubit)) ⊗ₖ
    (1 : CMatrix DiaryBasis DiaryBasis)

private theorem xReadOperator_iso : IsEncoding xReadOperator := by
  have hh : IsEncoding (SingleClifford.h.matrix hadamardCoefficient) := by
    change (SingleClifford.h.matrix hadamardCoefficient)ᴴ *
      SingleClifford.h.matrix hadamardCoefficient = 1
    ext i j
    have hc : hadamardCoefficient * hadamardCoefficient = (1/2 : ℂ) := by
      simpa only [coefficient_real] using hadamardCoefficient_norm
    fin_cases i <;> fin_cases j <;> norm_num [SingleClifford.matrix, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, Qubit, Fin.sum_univ_succ,
      show (starRingEnd ℂ) hadamardCoefficient = hadamardCoefficient from coefficient_real,hc]
  exact local_product_isometry _ _
    (local_product_isometry _ _ hh (by simp [IsEncoding])) (by simp [IsEncoding])

def localizationReadout (d : Bool) : Density LocalizationSite :=
  (localizationInput d).encode xReadOperator xReadOperator_iso

private def beforeXRoute (d : Bool) (x : LocalizationSite) : ℂ :=
  formationBellAmplitude (false,false) (pairQubits.symm x.1) *
    diaryOperator 1 x.2 (flagWord (diaryFlags d))

private theorem diary_clock_one_entry (d : Bool) (x y : DiaryBasis) :
    (diaryEvolution (noReference (diaryInput d)) 1).matrix (x,PUnit.unit) (y,PUnit.unit) =
      diaryOperator 1 x (flagWord (diaryFlags d)) *
        star (diaryOperator 1 y (flagWord (diaryFlags d))) := by
  unfold diaryEvolution noReference diaryInput
  rw [basisState_reindex, SixBirdsBH.Examples.basis_encoded_matrix]
  change (diaryOperator 1 x _ * (1 : CMatrix PUnit.{1} PUnit.{1}) PUnit.unit PUnit.unit) *
    star (diaryOperator 1 y _ * (1 : CMatrix PUnit.{1} PUnit.{1}) PUnit.unit PUnit.unit) = _
  rw [Matrix.one_apply_eq, mul_one, mul_one]
  rfl

private theorem before_X_source (d : Bool) :
    (localizationInput d).matrix = Matrix.vecMulVec (beforeXRoute d) (star (beforeXRoute d)) := by
  unfold localizationInput
  rw [classical_early_factorization]
  ext x y
  let G := formationPair (noReference (formationInput (false,false)))
  let D := diaryEvolution (noReference (diaryInput d)) 1
  change (∑ z : PairBasis × PUnit.{1} × PUnit.{1}, bellCB.matrix z.1 z.1 *
      (G.matrix (pairQubits.symm x.1,z.2.1) (pairQubits.symm y.1,z.2.1) *
        D.matrix (x.2,z.2.2) (y.2,z.2.2))) = _
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := PUnit.{1}) (α₂ := PUnit.{1}),
    Fintype.sum_unique (ι := PUnit.{1})]
  rw [← Finset.sum_mul]
  change Matrix.trace bellCB.matrix * (G.matrix _ _ * D.matrix _ _) = _
  rw [bellCB.trace_one, one_mul, formation_pair_conditioned_entry, diary_clock_one_entry]
  change _ = beforeXRoute d x * star (beforeXRoute d y)
  rw [beforeXRoute, beforeXRoute, star_mul]
  ring

private theorem x_read_route (d : Bool) :
    xReadOperator *ᵥ beforeXRoute d = fun i => localizationFrame i (flagWord (diaryFlags d)) := by
  funext ⟨⟨l,a⟩,s⟩
  change (∑ i : LocalizationSite, xReadOperator ((l,a),s) i * beforeXRoute d i) = _
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  have he (m b : Qubit) (t : DiaryBasis) :
      xReadOperator ((l,a),s) ((m,b),t) * beforeXRoute d ((m,b),t) =
        if a = b then if s = t then
          (SingleClifford.h.matrix hadamardCoefficient) l m *
            formationBellAmplitude (false,false) (pairQubits.symm (m,a)) *
            diaryOperator 1 s (flagWord (diaryFlags d))
        else 0 else 0 := by
    by_cases h : a = b <;> by_cases k : s = t <;>
      simp [xReadOperator, h,k,beforeXRoute, mul_assoc]
  simp_rw [he]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.sum_mul]
  rfl

theorem t9_actual_localization_columns (d : Bool) :
    (localizationReadout d).matrix =
      Matrix.vecMulVec (fun i => localizationFrame i (flagWord (diaryFlags d)))
        (star (fun i => localizationFrame i (flagWord (diaryFlags d)))) := by
  unfold localizationReadout
  change xReadOperator * (localizationInput d).matrix * xReadOperatorᴴ = _
  rw [before_X_source, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  have hr : star (beforeXRoute d) ᵥ* xReadOperatorᴴ =
      star (xReadOperator *ᵥ beforeXRoute d) := by
    funext j
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_mul, mul_comm]
  rw [hr, x_read_route]

/-- Seed availability and lack of an emitting producer are recorded on
the actual wire-support carrier. Each directed gate needs both A and B. -/
def latePairRules : SelfCarried.Rules (Fin 5 ⊕ Bool) Bool where
  premises _ := {Sum.inl wA, Sum.inl wB}
  output b := Sum.inr b
  realizer _ := Sum.inl wB

theorem t9_nonrenewable_wire_siphon :
    latePairRules.Siphon {Sum.inl wB} ∧ latePairRules.RealizedSiphon {Sum.inl wB} :=
  SixBirdsBH.Singularity.nonrenewable_singleton_siphon latePairRules (Sum.inl wB)
    (fun _ => Sum.inr_ne_inl)

theorem t9_wire_B_lifetime :
    (∀ t : ℕ, (∃ b : Hole order t, b.val = wB) ↔ t < 4) ∧
    (∀ t : ℕ, (∃ (b a : Hole order t), b.val = wB ∧ a.val = wA ∧ b ≠ a) ↔ t < 4) := by
  refine ⟨fun t => ?_, fun t => (t9_active_pair_iff t).trans (by omega)⟩
  constructor
  · rintro ⟨b,hb⟩
    have h := b.property
    change t ≤ b.val.val at h
    rw [hb] at h
    change t ≤ 3 at h
    omega
  · intro ht
    exact ⟨⟨wB, by change t ≤ 3; omega⟩,rfl⟩

end SixBirdsBH.AllSixFinite
