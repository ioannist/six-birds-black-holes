import SixBirdsBH.Closure.Exact.Law
import SixBirdsBH.Horizon.SharedNative
import SixBirdsBH.Thermodynamics.Midpoint
import SixBirdsBH.SoftHair.MemoryReturn
import SixBirdsBH.Interior.NonIsometric
import SixBirdsBH.Singularity.TheoryReturn
import SixBirdsBH.Limits.NativeWordSource
import SixBirdsBH.Access.BellMarginal
import Mathlib.NumberTheory.Real.Irrational

/-! Obstructions on the closed finite carrier. Marginal densities, supported
successors, and native words use the original schedule semantics. -/
noncomputable section
open scoped BigOperators Matrix Kronecker Topology ComplexOrder

namespace SixBirdsBH.AllSixFinite
open SixBirdsQGGR Evaporation Prediction Information Architecture Recovery Horizon Access

private theorem purity_eq_of_bits_eq {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ρ : Density I} {σ : Density J}
    (h : renyiTwoBits ρ = renyiTwoBits σ) : purity ρ = purity σ := by
  rw [renyiTwoBits_eq_purity, renyiTwoBits_eq_purity] at h
  change -Real.log (purity ρ) / Real.log 2 = -Real.log (purity σ) / Real.log 2 at h
  have hn := ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hl := (div_left_inj' hn).mp h
  exact Real.strictMonoOn_log.injOn (purity_pos ρ) (purity_pos σ) (neg_injective hl)

/-- Equality in the dimension bound forces the complete normalized identity. -/
theorem density_eq_maximallyMixed_of_purity {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] (ρ : Density I)
    (h : purity ρ = (Fintype.card I : ℝ)⁻¹) : ρ = maximallyMixed I := by
  let d : ℝ := Fintype.card I
  have hd : d ≠ 0 := (ne_of_gt (density_card_pos ρ))
  have hzero : frobeniusSq (d • ρ.matrix - 1) = 0 := by
    rw [density_scaled_defect]
    change d ^ 2 * purity ρ - 2 * d + d = 0
    rw [show purity ρ = d⁻¹ from h]
    field_simp
    ring
  have hs := sub_eq_zero.mp ((frobeniusSq_eq_zero_iff _).mp hzero)
  apply density_ext
  calc
    ρ.matrix = d⁻¹ • (d • ρ.matrix) := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
    _ = d⁻¹ • 1 := congrArg (fun M => d⁻¹ • M) hs
    _ = (maximallyMixed I).matrix := by
      ext i j
      by_cases hij : i = j <;> simp [maximallyMixed, hij, d]

theorem density_eq_maximallyMixed_of_bits {I : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] (ρ : Density I)
    (h : renyiTwoBits ρ = Real.log (Fintype.card I) / Real.log 2) :
    ρ = maximallyMixed I := by
  apply density_eq_maximallyMixed_of_purity
  rw [← maximallyMixed_purity I]
  exact purity_eq_of_bits_eq (h.trans (maximallyMixed_entropy I).symm)

private theorem hasPureKet_of_bits_zero {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) (h : renyiTwoBits ρ = 0) : HasPureKet ρ := by
  classical
  let eigen := ρ.positive.isHermitian.eigenvalues
  have htrace : ∑ i, eigen i = 1 := density_eigenvalues_sum_one ρ
  have hpurity : purity ρ = 1 := by
    rw [renyiTwoBits_eq_purity] at h
    change -Real.log (purity ρ) / Real.log 2 = 0 at h
    have hl := (div_eq_zero_iff.mp h).resolve_right (ne_of_gt (Real.log_pos (by norm_num)))
    have he : Real.log (purity ρ) = Real.log 1 := by simp [neg_eq_zero.mp hl]
    exact Real.strictMonoOn_log.injOn (purity_pos ρ) (by norm_num) he
  have hsq : ∑ i, (eigen i)^2 = 1 := (purity_spectral ρ).symm.trans hpurity
  have hrange (i : I) := density_eigenvalues_mem_unit ρ i
  have hsum : ∑ i, (eigen i - (eigen i)^2) = 0 := by
    rw [Finset.sum_sub_distrib, htrace, hsq, sub_self]
  have hterm (i : I) : eigen i - (eigen i)^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => by
        have hj := hrange j
        nlinarith [mul_nonneg hj.1 (sub_nonneg.mpr hj.2)])).mp hsum i (Finset.mem_univ _)
  have he (i : I) : eigen i = 0 ∨ eigen i = 1 := by
    have hi := hterm i
    exact (mul_eq_zero.mp (show eigen i * (1 - eigen i) = 0 by linarith)).imp id
      (fun hj => by linarith)
  obtain ⟨i,hi⟩ : ∃ i, eigen i = 1 := by
    by_contra! hnone
    have hz (i : I) := (he i).resolve_right (hnone i)
    simp [hz] at htrace
  have hoff (j : I) (hji : j ≠ i) : eigen j = 0 := by
    have hrest := Finset.sum_erase_add (Finset.univ : Finset I) eigen (Finset.mem_univ i)
    rw [hi, htrace] at hrest
    have hz : (∑ x ∈ (Finset.univ : Finset I).erase i, eigen x) = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => (hrange x).1)).mp hz j (Finset.mem_erase.mpr ⟨hji,Finset.mem_univ j⟩)
  let U : CMatrix I I := ρ.positive.isHermitian.eigenvectorUnitary
  have hU : IsEncoding U := Unitary.coe_star_mul_self ρ.positive.isHermitian.eigenvectorUnitary
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ eigen : I → ℂ) = (basisState i).matrix := by
    ext a b
    by_cases hab : a = b
    · subst b
      by_cases ha : a = i
      · subst a
        simp [basisState, Density.pure, Matrix.vecMulVec, hi]
      · simp [basisState, Density.pure, Matrix.vecMulVec, ha, hoff a ha]
    · by_cases ha : a = i
      · subst a
        simp [basisState, Density.pure, Matrix.vecMulVec, hab, Ne.symm hab]
      · simp [basisState, Density.pure, Matrix.vecMulVec, hab, ha]
  have hc : ρ = (basisState i).encode U hU := by
    apply density_ext
    change ρ.matrix = U * (basisState i).matrix * Uᴴ
    rw [← hdiag]
    have hs := ρ.positive.isHermitian.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hs
  rw [hc]
  exact (basisState_hasPureKet i).encode U hU

section ClassicalPage
variable {P X : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  {n : ℕ} {order : P ≃ Fin n} (S : LegalSchedule order)
  (ρ : X → Density (Basis P × Basis Empty))

/-- The two physical ports with the empty environment removed from the chart. -/
def classicalPhysicalCut (t : EvaporationClock n) (x : X) :
    Density (Basis (Radiation order t.val) × Basis (Hole order t.val)) :=
  (S.atCut (ρ x) t.val).reindex
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodUnique _ (Basis Empty)))

omit [Fintype X] [DecidableEq X] in
private theorem classicalPhysicalCut_bits (t : EvaporationClock n) (x : X) :
    renyiTwoBits (classicalPhysicalCut S ρ t x).marginalRight = S.entropy (ρ x) t.val := by
  rw [S.entropy_of_le _ _ (by have := t.isLt; omega)]
  unfold classicalPhysicalCut
  rw [density_marginal_reindex_prod, renyiTwoBits_reindex]

omit [Fintype X] [DecidableEq X] in
private theorem classicalPhysicalCut_pure (t : EvaporationClock n) (x : X)
    (hp : HasPureKet (ρ x)) : HasPureKet (classicalPhysicalCut S ρ t x) :=
  ((S.state_hasPureKet hp _).reindex (LegalSchedule.chart order _)).reindex _

omit [Fintype X] [DecidableEq X] in
/-- On the closed physical carrier, raw terminal entropy zero supplies
the pure-ket premise for the same conditioned input. -/
theorem hasPureKet_of_closed_terminal_entropy_zero
    (x : X) (h : S.entropy (ρ x) n = 0) : HasPureKet (ρ x) := by
  have hphys := hasPureKet_of_bits_zero (ρ x).marginalRight ((S.entropy_terminal (ρ x)).symm.trans h)
  let b : Basis Empty := default
  have he : ρ x = (ρ x).marginalRight.tensor (basisState b) := by
    apply density_ext
    ext ⟨a,u⟩ ⟨c,v⟩
    have hu : u = b := Subsingleton.elim _ _
    have hv : v = b := Subsingleton.elim _ _
    subst u
    subst v
    change (ρ x).matrix (a,b) (c,b) =
      (∑ d : Basis Empty, (ρ x).matrix (a,d) (c,d)) * (basisState b).matrix b b
    rw [Fintype.sum_eq_single b (fun d hd => False.elim (hd (Subsingleton.elim _ _)))]
    simp [basisState, Density.pure, Matrix.vecMulVec]
  rw [he]
  exact hphys.tensor (basisState_hasPureKet b)

/-- Full support gives the integer island height in the original floor grid at every positive clock. -/
theorem full_support_gamma_grid (μ : FiniteLaw (EvaporationClock n × X)) (m : ℕ)
    (hg : Closure.Exact.Law.Gamma S ρ μ m) (hμ : ∀ h, 0 < μ.mass h)
    (t : EvaporationClock n) (x : X) (ht : 0 < t.val) :
    (entropyIndex n (S.entropy (ρ x) t.val)).val = min t.val (n - t.val + m) := by
  let p : EvaporationClock n := ⟨t.val - 1, by have := t.isLt; omega⟩
  have hpn : p.val < n := by dsimp [p]; have := t.isLt; omega
  have hn : nextClock p = t := by
    apply Fin.ext
    rw [nextClock_emission p hpn]
    dsimp [p]
    omega
  have hp : p ≠ terminalClock n := by
    intro he
    have := congrArg Fin.val he
    change p.val = n at this
    omega
  have hs := Closure.Exact.Law.supported_successor S ρ μ m hg (p,x) (hμ (p,x))
  change Closure.Translation.EntropyLaw.observation S ρ (nextClock p,x) =
    islandNext m (p,entropyIndex n (S.entropy (ρ x) p.val)) at hs
  rw [hn, islandNext, if_neg hp] at hs
  calc
    _ = (islandEntropy n m p).val := congrArg (fun y : GridState n => y.2.val) hs
    _ = _ := by
      rw [island_emission_value p hpn, show p.val + 1 = t.val by dsimp [p]; omega]

/-- At the classical shift, full support and the floor-grid return force
saturation of the smaller-side entropy of every original pure catalog entry. -/
theorem full_support_gamma_entropy (μ : FiniteLaw (EvaporationClock n × X))
    (hg : Closure.Exact.Law.Gamma S ρ μ 0) (hμ : ∀ h, 0 < μ.mass h)
    (hp : ∀ x, HasPureKet (ρ x)) (t : EvaporationClock n) (x : X) :
    S.entropy (ρ x) t.val = (min t.val (n - t.val) : ℕ) := by
  have ht : t.val ≤ n := by have := t.isLt; omega
  by_cases h0 : t.val = 0
  · simp [h0, S.entropy_initial_zero]
  have hg' := full_support_gamma_grid S ρ μ 0 hg hμ t x (Nat.pos_of_ne_zero h0)
  simp only [Nat.add_zero] at hg'
  change min ⌊S.entropy (ρ x) t.val⌋₊ n = min t.val (n - t.val) at hg'
  have hl : (min t.val (n - t.val) : ℕ) ≤ ⌊S.entropy (ρ x) t.val⌋₊ :=
    hg'.symm ▸ min_le_left _ _
  apply le_antisymm _ ((Nat.le_floor_iff (S.entropy_nonneg _ _)).mp hl)
  rw [Nat.cast_min]
  apply le_min (S.entropy_le_radiation _ _ ht)
  simpa [Nat.cast_sub ht] using S.entropy_le_complement (ρ x) (hp x) t.val ht

omit [Fintype X] [DecidableEq X] in
/-- Saturation returns the entire smaller marginal, with either side allowed
when the physical cut is balanced. -/
theorem classical_cut_maximally_mixed (t : EvaporationClock n) (x : X)
    (hp : HasPureKet (ρ x))
    (h : S.entropy (ρ x) t.val = (min t.val (n - t.val) : ℕ)) :
    (t.val ≤ n - t.val →
      (classicalPhysicalCut S ρ t x).marginalRight = maximallyMixed _) ∧
    (n - t.val ≤ t.val →
      ((classicalPhysicalCut S ρ t x).reindex (Equiv.prodComm _ _)).marginalRight =
        maximallyMixed _) := by
  have ht : t.val ≤ n := by have := t.isLt; omega
  have he := (classicalPhysicalCut_bits S ρ t x).trans h
  constructor
  · intro hs
    apply density_eq_maximallyMixed_of_bits
    calc
      _ = (t.val : ℝ) := by simpa only [Nat.min_eq_left hs] using he
      _ = renyiTwoBits (maximallyMixed (Basis (Radiation order t.val))) := by
        rw [maximallyMixed_qubits_entropy, radiation_card order _ ht]
      _ = _ := maximallyMixed_entropy _
  · intro hs
    apply density_eq_maximallyMixed_of_bits
    calc
      _ = ((n - t.val : ℕ) : ℝ) := by
        rw [← (classicalPhysicalCut_pure S ρ t x hp).marginal_entropy]
        simpa only [Nat.min_eq_right hs] using he
      _ = renyiTwoBits (maximallyMixed (Basis (Hole order t.val))) := by
        rw [maximallyMixed_qubits_entropy, hole_card]
      _ = _ := maximallyMixed_entropy _

omit [Fintype X] [DecidableEq X] in
/-- Two perfect sector readers would distinguish the same pair on each side.
Even allowing arbitrary fixed matrix effects, the smaller side forbids it. -/
theorem no_classical_shared_center (t : EvaporationClock n) (x y : X)
    (hx : HasPureKet (ρ x)) (hy : HasPureKet (ρ y))
    (hxe : S.entropy (ρ x) t.val = (min t.val (n - t.val) : ℕ))
    (hye : S.entropy (ρ y) t.val = (min t.val (n - t.val) : ℕ))
    (R : CMatrix (Basis (Radiation order t.val)) (Basis (Radiation order t.val)))
    (B : CMatrix (Basis (Hole order t.val)) (Basis (Hole order t.val))) :
    ¬ ((Matrix.trace (R * (classicalPhysicalCut S ρ t x).marginalRight.matrix)).re = 1 ∧
      (Matrix.trace (R * (classicalPhysicalCut S ρ t y).marginalRight.matrix)).re = 0 ∧
      (Matrix.trace (B * ((classicalPhysicalCut S ρ t x).reindex
        (Equiv.prodComm _ _)).marginalRight.matrix)).re = 1 ∧
      (Matrix.trace (B * ((classicalPhysicalCut S ρ t y).reindex
        (Equiv.prodComm _ _)).marginalRight.matrix)).re = 0) := by
  rintro ⟨hrx,hry,hbx,hby⟩
  have hmx := classical_cut_maximally_mixed S ρ t x hx hxe
  have hmy := classical_cut_maximally_mixed S ρ t y hy hye
  rcases le_total t.val (n - t.val) with ht | ht
  · rw [hmx.1 ht] at hrx
    rw [hmy.1 ht] at hry
    exact one_ne_zero (hrx.symm.trans hry)
  · rw [hmx.2 ht] at hbx
    rw [hmy.2 ht] at hby
    exact one_ne_zero (hbx.symm.trans hby)

/-- The full-support exact law fixes the entire smaller density for every
catalog entry at every clock. -/
theorem full_support_gamma_cut_maximally_mixed (μ : FiniteLaw (EvaporationClock n × X))
    (hg : Closure.Exact.Law.Gamma S ρ μ 0) (hμ : ∀ h, 0 < μ.mass h)
    (hp : ∀ x, HasPureKet (ρ x)) (t : EvaporationClock n) :
    (t.val ≤ n - t.val → ∀ x,
      (classicalPhysicalCut S ρ t x).marginalRight = maximallyMixed _) ∧
    (n - t.val ≤ t.val → ∀ x,
      ((classicalPhysicalCut S ρ t x).reindex (Equiv.prodComm _ _)).marginalRight = maximallyMixed _) := by
  have hm (x : X) := classical_cut_maximally_mixed S ρ t x (hp x)
    (full_support_gamma_entropy S ρ μ hg hμ hp t x)
  exact ⟨fun ht x => (hm x).1 ht, fun ht x => (hm x).2 ht⟩

section NativeCenter
variable {K : Type} [Fintype K] [DecidableEq K]
  {I E : K → Type} [∀ k, Fintype (I k)] [∀ k, DecidableEq (I k)]
  [∀ k, Fintype (E k)] [∀ k, DecidableEq (E k)]

/-- A factorwise chart identifies the actual cut with the full SharedNative
catalog return. Two reached native sectors contradict full-support Gamma. -/
theorem full_support_gamma_excludes_shared_native
    (μ : FiniteLaw (EvaporationClock n × X)) (hg : Closure.Exact.Law.Gamma S ρ μ 0)
    (hμ : ∀ h, 0 < μ.mass h) (hp : ∀ x, HasPureKet (ρ x))
    (t : EvaporationClock n) (e₀ : ∀ k, E k) (label : X → SharedInterior I)
    (eR : Basis (Radiation order t.val) ≃ Basis (SharedExterior E))
    (eB : Basis (Hole order t.val) ≃ Basis (SharedInterior I))
    (hchart : ∀ x, (classicalPhysicalCut S ρ t x).reindex
      ((Equiv.prodCongr eR eB).trans (Equiv.prodComm _ _)) =
      (sharedFixedExteriorCatalog I E e₀ (label x)).encode
        (sharedNativeProductEncoding I E) (shared_native_product_isometry I E)) :
    ∀ x y, (label x).1 = (label y).1 := by
  intro x y
  let cut := classicalPhysicalCut S ρ t
  have hrs (z : X) : ((cut z).marginalRight).reindex eR =
      basisState (oneHotBasis (sharedNativeSector I E e₀ (label z))) := by
    have hz := congrArg (fun τ : Density (Basis (SharedInterior I) × Basis (SharedExterior E)) =>
      (τ.reindex (Equiv.prodComm _ _)).marginalRight) (hchart z)
    simp only [density_reindex_trans] at hz
    rw [show ((Equiv.prodCongr eR eB).trans (Equiv.prodComm _ _)).trans (Equiv.prodComm _ _) =
      Equiv.prodCongr eR eB by ext q <;> rfl] at hz
    rw [density_marginal_reindex_prod, sharedFixedExteriorCatalog, shared_center_catalog_basis,
      shared_native_product_basis, basisState_reindex, ← basisState_tensor, density_tensor_marginal] at hz
    exact hz
  have hbs (z : X) : ((cut z).reindex (Equiv.prodComm _ _)).marginalRight.reindex eB =
      basisState (oneHotBasis (label z)) := by
    have hz := congrArg Density.marginalRight (hchart z)
    rw [show (Equiv.prodCongr eR eB).trans (Equiv.prodComm _ _) =
      (Equiv.prodComm _ _).trans (Equiv.prodCongr eB eR) by ext q <;> rfl,
      ← density_reindex_trans, density_marginal_reindex_prod, sharedFixedExteriorCatalog, shared_center_catalog_basis,
      shared_native_product_basis, ← basisState_tensor, density_tensor_marginal] at hz
    exact hz
  have hm (z : X) := classical_cut_maximally_mixed S ρ t z (hp z)
    (full_support_gamma_entropy S ρ μ hg hμ hp t z)
  rcases le_total t.val (n - t.val) with ht | ht
  · have he := (hm x).1 ht |>.trans ((hm y).1 ht).symm
    have hr := congrArg (fun τ => τ.reindex eR) he
    change ((cut x).marginalRight).reindex eR = ((cut y).marginalRight).reindex eR at hr
    rw [hrs x, hrs y] at hr
    exact (shared_native_sector_eq_iff I E e₀ _ _).mp
      (one_hot_basis_injective (basisState_injective hr))
  · have he := (hm x).2 ht |>.trans ((hm y).2 ht).symm
    have hr := congrArg (fun τ => τ.reindex eB) he
    change ((cut x).reindex (Equiv.prodComm _ _)).marginalRight.reindex eB =
      ((cut y).reindex (Equiv.prodComm _ _)).marginalRight.reindex eB at hr
    rw [hbs x, hbs y] at hr
    exact congrArg Sigma.fst (one_hot_basis_injective (basisState_injective hr))

end NativeCenter

end ClassicalPage

section EntropyDeficit
open scoped ComplexOrder
open Instruments

private theorem density_rank_purity {I : Type*} [Fintype I] [DecidableEq I] (ρ : Density I) :
    1 ≤ (ρ.matrix.rank : ℝ) * purity ρ := by
  classical
  let eigen := ρ.positive.isHermitian.eigenvalues
  let support := Finset.univ.filter (fun i => eigen i ≠ 0)
  have hc : support.card = ρ.matrix.rank := by
    rw [ρ.positive.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have h1 : (∑ i ∈ support, eigen i) = 1 := by
    rw [show support = _ from rfl, Finset.sum_filter, ← density_eigenvalues_sum_one ρ]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : eigen i = 0 <;> simp [h, eigen] at *
  have h2 : (∑ i ∈ support, (eigen i)^2) = purity ρ := by
    rw [show support = _ from rfl, Finset.sum_filter, purity_spectral]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : eigen i = 0 <;> simp [h, eigen] at *
  have h := sq_sum_le_card_mul_sum_sq (s := support) (f := eigen)
  rwa [hc, h1, h2, one_pow] at h

/-- Rényi-2 is bounded by the log of the actual matrix rank. -/
theorem renyi_two_bits_le_log_rank {I : Type*} [Fintype I] [DecidableEq I] (ρ : Density I) :
    renyiTwoBits ρ ≤ Real.log (ρ.matrix.rank : ℝ) / Real.log 2 := by
  have hb := density_rank_purity ρ
  have hp := purity_pos ρ
  have hpos : 0 < (ρ.matrix.rank : ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hp.le]
  have hpur : (ρ.matrix.rank : ℝ)⁻¹ ≤ purity ρ := by
    rw [← one_div]
    exact (div_le_iff₀ hpos).mpr (by simpa only [mul_comm] using hb)
  have hlog := Real.log_le_log (inv_pos.mpr hpos) hpur
  rw [Real.log_inv] at hlog
  rw [renyiTwoBits_eq_purity]
  change -Real.log (purity ρ) / Real.log 2 ≤ _
  exact div_le_div_of_nonneg_right (by linarith) (Real.log_pos (by norm_num)).le

/-- A perfectly read sector occupying at most half the Hilbert space costs
at least one full bit of Rényi-2 entropy. -/
theorem balanced_sector_entropy_deficit {W : Type*} [Fintype W] [DecidableEq W]
    (ρ : Density (Basis W)) (P : CMatrix (Basis W) (Basis W)) (hP : P.PosSemidef)
    (hproj : P * P = P) (hborn : (Matrix.trace (P * ρ.matrix)).re = 1)
    (hrank : 2 * P.rank ≤ 2 ^ Fintype.card W) :
    renyiTwoBits ρ ≤ (Fintype.card W : ℝ) - 1 := by
  have hs : P * ρ.matrix * P = ρ.matrix :=
    projective_certain_action (projectionPOVM P hP hproj)
      (projectionPOVM_projective P hP hproj) true ρ hborn
  have hr : ρ.matrix.rank ≤ P.rank := by
    rw [← hs]
    exact Matrix.rank_mul_le_right _ _
  have hp := purity_pos ρ
  have hb := density_rank_purity ρ
  have hpos : 0 < (ρ.matrix.rank : ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h hp.le]
  have hcard : (ρ.matrix.rank : ℝ) ≤ (2 : ℝ) ^ Fintype.card W / 2 := by
    have h' : (2 : ℝ) * P.rank ≤ 2 ^ Fintype.card W := by exact_mod_cast hrank
    have hr' : (ρ.matrix.rank : ℝ) ≤ P.rank := by exact_mod_cast hr
    linarith
  have hlog := Real.log_le_log hpos hcard
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at hlog
  refine (renyi_two_bits_le_log_rank ρ).trans ?_
  apply (div_le_iff₀ (Real.log_pos (by norm_num))).mpr
  linarith

/-- The same one-bit deficit on the physical smaller side bounds the
original radiation entropy, also when the hole is smaller. -/
theorem classical_cut_balanced_sector_deficit {W : Type} [Fintype W] [DecidableEq W]
    {n : ℕ} {order : W ≃ Fin n} (S : LegalSchedule order)
    (ρ : Density (Basis W × Basis Empty)) (t : EvaporationClock n) (hp : HasPureKet ρ)
    (hsector :
      let cut := classicalPhysicalCut S (fun _ : Unit => ρ) t ()
      let R := cut.marginalRight
      let B := (cut.reindex (Equiv.prodComm _ _)).marginalRight
      (t.val ≤ n - t.val ∧ ∃ P : CMatrix (Basis (Radiation order t.val)) (Basis (Radiation order t.val)),
        P.PosSemidef ∧ P * P = P ∧
        (Matrix.trace (P * R.matrix)).re = 1 ∧ 2 * P.rank ≤ 2 ^ t.val) ∨
      (n - t.val ≤ t.val ∧ ∃ P : CMatrix (Basis (Hole order t.val)) (Basis (Hole order t.val)),
        P.PosSemidef ∧ P * P = P ∧
        (Matrix.trace (P * B.matrix)).re = 1 ∧ 2 * P.rank ≤ 2 ^ (n - t.val))) :
    S.entropy ρ t.val ≤ ((min t.val (n - t.val) : ℕ) : ℝ) - 1 := by
  let cut := classicalPhysicalCut S (fun _ : Unit => ρ) t ()
  have he := classicalPhysicalCut_bits S (fun _ : Unit => ρ) t ()
  change renyiTwoBits cut.marginalRight = S.entropy ρ t.val at he
  rw [← he]
  rcases hsector with ⟨ht,P,hP,hproj,hborn,hrank⟩ | ⟨ht,P,hP,hproj,hborn,hrank⟩
  · have hcard := radiation_card order t.val (by have := t.isLt; omega)
    rw [Nat.min_eq_left ht]
    have h := balanced_sector_entropy_deficit cut.marginalRight P hP hproj hborn
      (by simpa only [hcard] using hrank)
    simpa only [hcard] using h
  · have hcard := hole_card order t.val
    rw [Nat.min_eq_right ht, (classicalPhysicalCut_pure S (fun _ : Unit => ρ) t () hp).marginal_entropy]
    have h := balanced_sector_entropy_deficit (cut.reindex (Equiv.prodComm _ _)).marginalRight
      P hP hproj hborn (by simpa only [hcard] using hrank)
    simpa only [hcard] using h

end EntropyDeficit

/-- A common closed unitary step retains the complete density. -/
theorem unitary_conjugation_injective {I : Type*} [Fintype I] [DecidableEq I]
    (V : CMatrix I I) (hV : IsEncoding V) (ρ₁ ρ₂ : CMatrix I I)
    (h : V * ρ₁ * Vᴴ = V * ρ₂ * Vᴴ) : ρ₁ = ρ₂ := by
  have h' := congrArg (fun M : CMatrix I I => Vᴴ * M * V) h
  change Vᴴ * V = 1 at hV
  simpa only [← Matrix.mul_assoc, hV, Matrix.one_mul, Matrix.mul_assoc ρ₁,
    Matrix.mul_assoc ρ₂, Matrix.mul_one] using h'

/-- The full terminal tomography used by MemoryReturn cannot merge two
distinct inputs to the common closed suffix. -/
theorem closed_suffix_law_eq_iff {P : Type} [Fintype P] [DecidableEq P]
    {n : ℕ} {order : P ≃ Fin n} (S : LegalSchedule order)
    (t r cap : ℕ) (ρ₁ ρ₂ : Density (Basis P)) :
    CodeLawEq cap 2 (advancePhysical S t r ρ₁) (advancePhysical S t r ρ₂) ↔ ρ₁ = ρ₂ := by
  rw [Access.depth_two_code_laws_iff_density]
  exact (advance_physical_injective S t r).eq_iff

/-- The shifted island curve on valid clocks cannot exhibit a strict valley. -/
theorem tropical_no_strict_valley (n m : ℕ) (t₁ t₂ t₃ : EvaporationClock n)
    (h₁ : t₁.val < t₂.val) (h₂ : t₂.val < t₃.val) :
    ¬ (min t₂.val (n - t₂.val + m) < min t₁.val (n - t₁.val + m) ∧
      min t₂.val (n - t₂.val + m) < min t₃.val (n - t₃.val + m)) := by
  have hi := min_le_left t₁.val (n - t₁.val + m)
  have hj := min_le_right t₃.val (n - t₃.val + m)
  have hm := Nat.add_le_add_right (Nat.sub_le_sub_left (le_of_lt h₂) n) m
  rw [lt_min_iff, lt_min_iff]
  rcases min_choice t₂.val (n - t₂.val + m) with h | h <;> rw [h] <;> omega

section Dissipation
open Thermodynamics

/-- Zero-input Cayley matrix of the original rational P37 port. -/
def p37Cayley : Matrix (Fin 2) (Fin 2) ℚ := !![11/29, -16/29; 16/29, 11/29]

theorem p37_cayley_gram :
    p37Cayleyᵀ * p37Cayley = (13/29 : ℚ) • (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [p37Cayley, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem p37_midpoint_equation (x : Fin 2 → ℚ) :
    p37Cayley *ᵥ x = x + PortControls.system.drift.mulVec ((x + p37Cayley *ᵥ x) / 2) +
      PortControls.system.B.mulVec (0 : Fin 1 → ℚ) := by
  ext i
  fin_cases i <;>
    norm_num [p37Cayley, PortControls.system, DissipativeSystem.drift, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec, Matrix.mul_apply,
      Matrix.one_apply, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply, Pi.div_apply, Pi.sub_apply, Matrix.vecHead, Matrix.vecTail] <;> ring

/-- The displayed matrix is the uniquely solved step of the live port. -/
theorem p37_cayley_is_zero_input_step (x : Fin 2 → ℚ) :
    midpointSolution PortControls.system.drift PortControls.system.B x 0 = p37Cayley *ᵥ x :=
  ((midpoint_equation_iff_solution _ _ PortControls.actual_denominator_invertible _ _ _).mp
    (p37_midpoint_equation x)).symm

theorem p37_zero_input_storage (x : Fin 2 → ℚ) :
    quadraticStorage PortControls.system.S (p37Cayley *ᵥ x) =
      (13/29) * quadraticStorage PortControls.system.S x := by
  change quadraticStorage (1 : Matrix (Fin 2) (Fin 2) ℚ) (p37Cayley *ᵥ x) =
    (13/29) * quadraticStorage (1 : Matrix (Fin 2) (Fin 2) ℚ) x
  simp only [quadraticStorage, Matrix.one_mulVec]
  have h := Matrix.dotProduct_mulVec (p37Cayley *ᵥ x) p37Cayley x
  rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, p37_cayley_gram,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct] at h
  rw [h, smul_eq_mul]
  ring

/-- A storage-preserving encoding cannot intertwine the physical
norm-preserving step with the actual P37 successor even at one nonzero state. -/
theorem p37_no_storage_isometric_intertwiner {I : Type*} [Fintype I] [DecidableEq I]
    (V : CMatrix I I) (hV : IsEncoding V) (encode : (Fin 2 → ℚ) → (I → ℂ))
    (hencode : ∀ x, star (encode x) ⬝ᵥ encode x =
      ((quadraticStorage PortControls.system.S x : ℚ) : ℂ))
    (x : Fin 2 → ℚ) (hx : x ≠ 0) :
    encode (midpointSolution PortControls.system.drift PortControls.system.B x 0) ≠
      V *ᵥ encode x := by
  intro hi
  rw [p37_cayley_is_zero_input_step] at hi
  have hn : star (V *ᵥ encode x) ⬝ᵥ (V *ᵥ encode x) = star (encode x) ⬝ᵥ encode x := by
    change Vᴴ * V = 1 at hV
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hV, Matrix.vecMul_one]
  rw [← hi, hencode, hencode, p37_zero_input_storage] at hn
  have hc : (13/29 : ℚ) * quadraticStorage PortControls.system.S x =
      quadraticStorage PortControls.system.S x := by exact_mod_cast hn
  have hp := PortControls.storage_positive x hx
  change 0 < dotProduct x (PortControls.system.S.mulVec x) at hp
  unfold quadraticStorage at hc
  linarith

end Dissipation

section Localization
open Singularity.Localization Filter

/-- A normalized mass distribution on finitely many cells has a cell at
least as heavy as the reciprocal of the number of cells. -/
theorem exists_cell_weight_ge_inv_card {C : Type*} [Fintype C] [Nonempty C]
    (w : C → ℝ) (hw : ∑ c, w c = 1) :
    ∃ c, (Fintype.card C : ℝ)⁻¹ ≤ w c := by
  classical
  by_contra! h
  have hc : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset C))
    Finset.univ_nonempty (fun c _ => h c)
  simp [hw, hc] at hh

/-- This Born weight bound also covers orthogonal cells in any basis.
A PVM is a special case of the complete finite measurement used here. -/
theorem fixed_wire_born_cell_floor {W C : Type*} [Fintype W] [DecidableEq W]
    [Fintype C] [Nonempty C] (ρ : Density (Basis W)) (M : FinitePOVM (Basis W) C)
    (hC : Fintype.card C ≤ 2 ^ Fintype.card W) :
    (0 : ℝ) < (2 ^ Fintype.card W : ℝ)⁻¹ ∧
    (2 ^ Fintype.card W : ℝ)⁻¹ ≤ (Fintype.card C : ℝ)⁻¹ ∧
    ∃ c, (Fintype.card C : ℝ)⁻¹ ≤ outcomeProbability M c ρ := by
  have hs : ∑ c, outcomeProbability M c ρ = 1 := by
    simp only [outcomeProbability, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul,
      M.complete, Matrix.one_mul, ρ.trace_one, Complex.one_re]
  refine ⟨by positivity, ?_, exists_cell_weight_ge_inv_card _ hs⟩
  apply inv_anti₀ (by exact_mod_cast Fintype.card_pos (α := C))
  exact_mod_cast hC

/-- Even with a varying complete measurement in an arbitrary basis, a
maximum cell weight on the fixed carrier cannot converge to zero. -/
theorem fixed_wire_no_vanishing_born_weights {W : Type*} [Fintype W] [DecidableEq W]
    {C : ℕ → Type} [∀ j, Fintype (C j)] [∀ j, Nonempty (C j)]
    (ρ : ℕ → Density (Basis W)) (M : ∀ j, FinitePOVM (Basis W) (C j))
    (hC : ∀ j, Fintype.card (C j) ≤ 2 ^ Fintype.card W)
    (η : ℕ → ℝ) (hη : ∀ j c, outcomeProbability (M j) c (ρ j) ≤ η j) :
    ¬ Tendsto η atTop (𝓝 0) := by
  intro hlim
  have hbound (j : ℕ) : (2 ^ Fintype.card W : ℝ)⁻¹ ≤ η j := by
    obtain ⟨_,hk,c,hc⟩ := fixed_wire_born_cell_floor (ρ j) (M j) (hC j)
    exact hk.trans (hc.trans (hη j c))
  have hz := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound
  exact (not_le_of_gt (by positivity : 0 < (2 ^ Fintype.card W : ℝ)⁻¹)) hz

/-- A live localization index on a fixed wire basis has a uniform positive
floor for every nonzero route space and every nonempty partition. -/
theorem fixed_wire_localization_floor {W C : Type*} [Fintype W] [DecidableEq W]
    [Fintype C] [DecidableEq C] [Nonempty C] (U : Submodule ℂ (Basis W → ℂ))
    (cell : Basis W → C) (hcell : Function.Surjective cell)
    (v : Basis W → ℂ) (hv : v ∈ U) (hne : v ≠ 0) :
    (0 : ℝ) < (2 ^ Fintype.card W : ℝ)⁻¹ ∧
    (2 ^ Fintype.card W : ℝ)⁻¹ ≤ (Fintype.card C : ℝ)⁻¹ ∧
    (Fintype.card C : ℝ)⁻¹ ≤ localizationIndex U (fun c => Finset.univ.filter (fun b => cell b = c)) := by
  classical
  let cells (c : C) := Finset.univ.filter (fun b => cell b = c)
  have hc : Fintype.card C ≤ 2 ^ Fintype.card W := by
    simpa [Basis, Qubit] using Fintype.card_le_of_surjective cell hcell
  have hp := energy_pos hne
  have hsum : ∑ c, cellRatio (cells c) v = 1 := by
    change (∑ c, cellEnergy (cells c) v / energy v) = 1
    rw [← Finset.sum_div]
    have he : ∑ c, cellEnergy (cells c) v = energy v := by
      exact Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
        (fun i (_ : i ∈ Finset.univ) => Finset.mem_univ (cell i)) _
    rw [he, div_self (ne_of_gt hp)]
  obtain ⟨c, hmax⟩ := exists_cell_weight_ge_inv_card _ hsum
  refine ⟨by positivity, ?_, hmax.trans (ratio_le_localization U cells v hv hne c)⟩
  apply inv_anti₀ (by exact_mod_cast Fintype.card_pos (α := C))
  exact_mod_cast hc

/-- Changing the physical partition or route subspace at every clock still
cannot yield the vanishing localization required by TheoryReturn. -/
theorem fixed_wire_no_vanishing_localization {W : Type*} [Fintype W] [DecidableEq W]
    {C : ℕ → Type} [∀ j, Fintype (C j)] [∀ j, DecidableEq (C j)] [∀ j, Nonempty (C j)]
    (U : ℕ → Submodule ℂ (Basis W → ℂ)) (cell : ∀ j, Basis W → C j)
    (hcell : ∀ j, Function.Surjective (cell j))
    (hU : ∀ j, ∃ v, v ∈ U j ∧ v ≠ 0) :
    ¬ Tendsto (fun j => localizationIndex (U j)
      (fun c => Finset.univ.filter (fun b => cell j b = c))) atTop (𝓝 0) := by
  classical
  intro hlim
  have hbound (j : ℕ) : (2 ^ Fintype.card W : ℝ)⁻¹ ≤ localizationIndex (U j)
      (fun c => Finset.univ.filter (fun b => cell j b = c)) := by
    obtain ⟨v,hv,hne⟩ := hU j
    have hh := fixed_wire_localization_floor (U j) (cell j) (hcell j) v hv hne
    exact hh.2.1.trans hh.2.2
  have hz := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound
  exact (not_le_of_gt (by positivity : 0 < (2 ^ Fintype.card W : ℝ)⁻¹)) hz

end Localization

section NativeSynthesis
open Decoding Limits.NativeWordSource

private theorem sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

/-- A real coordinate of a ring entry has this integral quadratic numerator
and power-of-two denominator. -/
private def quadraticDyadic : Subring ℝ where
  carrier := {x | ∃ a b : ℤ, ∃ k : ℕ, x = (a + b * Real.sqrt 2) / 2 ^ k}
  zero_mem' := ⟨0, 0, 0, by norm_num⟩
  one_mem' := ⟨1, 0, 0, by norm_num⟩
  add_mem' := by
    rintro _ _ ⟨a,b,k,rfl⟩ ⟨c,d,l,rfl⟩
    refine ⟨a * 2 ^ l + c * 2 ^ k, b * 2 ^ l + d * 2 ^ k, k + l, ?_⟩
    push_cast
    rw [pow_add]
    field_simp
    ring
  neg_mem' := by
    rintro _ ⟨a,b,k,rfl⟩
    refine ⟨-a,-b,k,?_⟩
    push_cast
    ring
  mul_mem' := by
    rintro _ _ ⟨a,b,k,rfl⟩ ⟨c,d,l,rfl⟩
    refine ⟨a * c + 2 * b * d, a * d + b * c, k + l, ?_⟩
    push_cast
    rw [pow_add, div_mul_div_comm]
    congr 1
    linear_combination ((b : ℝ) * (d : ℝ)) * sqrt_two_sq

private def nativeEntries : Subring ℂ where
  carrier := {z | z.re ∈ quadraticDyadic ∧ z.im ∈ quadraticDyadic}
  zero_mem' := ⟨quadraticDyadic.zero_mem, quadraticDyadic.zero_mem⟩
  one_mem' := ⟨quadraticDyadic.one_mem, quadraticDyadic.zero_mem⟩
  add_mem' := fun hx hy =>
    ⟨quadraticDyadic.add_mem hx.1 hy.1, quadraticDyadic.add_mem hx.2 hy.2⟩
  neg_mem' := fun hx => ⟨quadraticDyadic.neg_mem hx.1, quadraticDyadic.neg_mem hx.2⟩
  mul_mem' := fun hx hy =>
    ⟨quadraticDyadic.sub_mem (quadraticDyadic.mul_mem hx.1 hy.1)
      (quadraticDyadic.mul_mem hx.2 hy.2),
      quadraticDyadic.add_mem (quadraticDyadic.mul_mem hx.1 hy.2)
        (quadraticDyadic.mul_mem hx.2 hy.1)⟩

private theorem native_i : Complex.I ∈ nativeEntries :=
  ⟨quadraticDyadic.zero_mem, quadraticDyadic.one_mem⟩

private theorem native_hadamard : hadamardCoefficient ∈ nativeEntries := by
  have h : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    nlinarith [sqrt_two_sq]
  refine ⟨⟨0,1,1,?_⟩,?_⟩
  · norm_num [hadamardCoefficient]
  · simp [hadamardCoefficient, quadraticDyadic.zero_mem]

private theorem native_conj {z : ℂ} (hz : z ∈ nativeEntries) : star z ∈ nativeEntries :=
  ⟨hz.1, quadraticDyadic.neg_mem hz.2⟩

private theorem native_t_entry (i j : Qubit) : tMatrix i j ∈ nativeEntries := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact nativeEntries.zero_mem
    | exact nativeEntries.one_mem
    | exact nativeEntries.mul_mem native_hadamard (nativeEntries.add_mem nativeEntries.one_mem native_i)

private theorem native_one_gate (g : OneGate) (i j : Qubit) :
    g.matrix i j ∈ nativeEntries := by
  cases g
  case t => exact native_t_entry i j
  case tdg => exact native_conj (native_t_entry j i)
  all_goals
    fin_cases i <;> fin_cases j <;>
      first
      | exact nativeEntries.zero_mem
      | exact nativeEntries.one_mem
      | exact nativeEntries.neg_mem nativeEntries.one_mem
      | exact native_i
      | exact nativeEntries.neg_mem native_i
      | exact native_hadamard
      | exact nativeEntries.neg_mem native_hadamard

private theorem native_identity {I : Type*} [DecidableEq I] (i j : I) :
    (1 : CMatrix I I) i j ∈ nativeEntries := by
  rw [Matrix.one_apply]
  split
  · exact nativeEntries.one_mem
  · exact nativeEntries.zero_mem

private theorem native_cx (i j : Qubit × Qubit) : cxMatrix i j ∈ nativeEntries := by
  have h (p : Prop) [Decidable p] : (if p then (1 : ℂ) else 0) ∈ nativeEntries := by
    by_cases hp : p
    · simpa only [if_pos hp] using nativeEntries.one_mem
    · simpa only [if_neg hp] using nativeEntries.zero_mem
  exact h _

private theorem placed_gate_entry {W : Type*} [Fintype W] [DecidableEq W]
    (g : PlacedGate W) (i j : Basis W) : g.matrix i j ∈ nativeEntries := by
  cases g with
  | single g w =>
    unfold PlacedGate.matrix embedSingle relocate tensorOnSum
    exact nativeEntries.mul_mem (native_one_gate g _ _) (native_identity _ _)
  | cx p =>
    unfold PlacedGate.matrix CliffordGate.matrix relocate tensorOnSum cxWireMatrix
    exact nativeEntries.mul_mem (native_cx _ _) (native_identity _ _)

private theorem placed_list_entry {W : Type*} [Fintype W] [DecidableEq W]
    (w : List (PlacedGate W)) (i j : Basis W) : placedWordMatrix w i j ∈ nativeEntries := by
  induction w generalizing i j with
  | nil => exact native_identity i j
  | cons g w ih =>
    change (placedWordMatrix w * g.matrix) i j ∈ nativeEntries
    rw [Matrix.mul_apply]
    exact nativeEntries.sum_mem (fun b _ => nativeEntries.mul_mem (ih i b) (placed_gate_entry g b j))

/-- The excluded P41 rational probability has no integer dyadic numerator. -/
theorem nine_twenty_fifths_not_dyadic (a : ℤ) (k : ℕ) :
    (9 / 25 : ℝ) ≠ a / 2 ^ k := by
  intro h
  have h' : (9 : ℝ) * 2 ^ k = 25 * a := by
    have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp at h
    linarith
  have hi : (9 : ℤ) * 2 ^ k = 25 * a := by exact_mod_cast h'
  have hn : (9 : ℕ) * 2 ^ k = 25 * a.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_ofNat'] using congrArg Int.natAbs hi
  have hd : 5 ∣ (9 : ℕ) * 2 ^ k := by
    rw [hn]
    exact ⟨5 * a.natAbs, by ring⟩
  have prime : Nat.Prime 5 := by decide
  have hpow : 5 ∣ (2 : ℕ) ^ k := (prime.dvd_mul.mp hd).resolve_left (by decide)
  exact (by decide : ¬ 5 ∣ (2 : ℕ)) (prime.dvd_of_dvd_pow hpow)

/-- Allowing negative powers of two in the denominator still cannot give
the P41 probability. -/
theorem nine_twenty_fifths_not_integer_dyadic (a k : ℤ) :
    (9 / 25 : ℝ) ≠ a / (2 : ℝ) ^ k := by
  cases k with
  | ofNat k =>
    rw [show Int.ofNat k = (k : ℤ) from rfl, zpow_natCast]
    exact nine_twenty_fifths_not_dyadic a k
  | negSucc k =>
    intro h
    apply nine_twenty_fifths_not_dyadic (a * 2 ^ (k + 1)) 0
    simpa [zpow_negSucc, div_inv_eq_mul] using h

private theorem nine_twenty_fifths_not_quadratic_dyadic : (9 / 25 : ℝ) ∉ quadraticDyadic := by
  rintro ⟨a,b,k,h⟩
  by_cases hb : b = 0
  · exact nine_twenty_fifths_not_dyadic a k (by simpa [hb] using h)
  have hr : Real.sqrt 2 = ((9 * 2 ^ k - 25 * a : ℤ) : ℝ) / ((25 * b : ℤ) : ℝ) := by
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hk : (2 : ℝ) ^ k ≠ 0 := by positivity
    push_cast
    field_simp [hb'] at h ⊢
    linarith
  exact (irrational_iff_ne_rational _).mp irrational_sqrt_two _ _
    (mul_ne_zero (by norm_num) hb) hr

/-- Exact deterministic native synthesis from any basis input, with any
computational output event and any discarded wires, cannot give the literal
P41 entry. In particular, padding the input by fresh zeros is covered. -/
theorem placed_word_excludes_p41_probability {W : Type*} [Fintype W] [DecidableEq W]
    (w : List (PlacedGate W)) (input : Basis W) (event : Finset (Basis W)) :
    (∑ i ∈ event, Complex.normSq (placedWordMatrix w i input)) ≠
      Complex.normSq (Interior.NonIsometric.V 0 2) := by
  have hp : (∑ i ∈ event, Complex.normSq (placedWordMatrix w i input)) ∈ quadraticDyadic := by
    apply quadraticDyadic.sum_mem
    intro i _
    have hi := placed_list_entry w i input
    change (placedWordMatrix w i input).re ∈ quadraticDyadic ∧
      (placedWordMatrix w i input).im ∈ quadraticDyadic at hi
    exact quadraticDyadic.add_mem (quadraticDyadic.mul_mem hi.1 hi.1)
      (quadraticDyadic.mul_mem hi.2 hi.2)
  have hV : Complex.normSq (Interior.NonIsometric.V 0 2) = 9/25 := by
    change Complex.normSq (3 / 5 : ℂ) = _
    norm_num [Complex.normSq_apply, Complex.div_re, Complex.div_im]
  rw [hV]
  exact fun h => nine_twenty_fifths_not_quadratic_dyadic (h ▸ hp)

/-- The native H/S/T/CX alphabet used in NativeWordSource is included in
the deterministic placed-word obstruction. -/
theorem native_word_excludes_p41_probability {W : Type*} [Fintype W] [DecidableEq W]
    (w : List (NativeLetter W)) (input : Basis W) (event : Finset (Basis W)) :
    (∑ i ∈ event, Complex.normSq (nativeListMatrix w i input)) ≠
      Complex.normSq (Interior.NonIsometric.V 0 2) :=
  placed_word_excludes_p41_probability (w.map NativeLetter.toPlaced) input event

end NativeSynthesis

end SixBirdsBH.AllSixFinite
