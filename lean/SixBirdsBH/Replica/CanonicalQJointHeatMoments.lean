import SixBirdsBH.Replica.CanonicalQJointSpectral
import Mathlib.Data.List.FinRange

/-! Polynomial heat moments of the two banks on the synchronized source.
Each free slot is summed with the same bank choice on the native and
spectral sides. -/
noncomputable section
open MeasureTheory AddCircle
open scoped BigOperators

namespace SixBirdsBH.Replica

abbrev CanonicalQBankPair (T : ℝ) := AddCircle T × AddCircle T

def canonicalQBankPairMeasure {T : ℝ} [Fact (0 < T)] : Measure (CanonicalQBankPair T) :=
  (haarAddCircle : Measure (AddCircle T)).prod haarAddCircle

def canonicalQBankPairWeight {T : ℝ} [Fact (0 < T)] (lam r : ℝ) (p : CanonicalQBankPair T) : ℂ :=
  canonicalQCircleWeight lam p.1 * canonicalQCircleWeight lam p.2 *
    canonicalQCircleMehler lam r p.1 p.2

theorem canonical_q_bank_pair_weight_continuous {T : ℝ} [Fact (0 < T)] (lam r : ℝ)
    (hlam : 0 < lam) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    Continuous (canonicalQBankPairWeight (T := T) lam r) :=
  (((canonical_q_circle_weight_continuous lam hlam).comp continuous_fst).mul
    ((canonical_q_circle_weight_continuous lam hlam).comp continuous_snd)).mul
      (canonical_q_circle_mehler_continuous lam r hlam hr₀ hr₁)

private def bankColour (a : Fin 2) : Fin 3 := a.castSucc

private theorem bank_colour_ne_interaction (a : Fin 2) : bankColour a ≠ 2 := by
  fin_cases a <;> decide

private theorem bank_position_count {n k : ℕ} (C : Fin k → Fin 3) (positions : Fin n → Fin k)
    (l : Fin n → Fin 2) (hC : ∀ i, C (positions i) = bankColour (l i)) (b : Fin 2) :
    (replicaColourPositions C (List.ofFn positions) (bankColour b)).length = (List.ofFn l).count b := by
  have h (x : Fin 2) : (bankColour x == bankColour b) = (x == b) := by
    fin_cases x <;> fin_cases b <;> decide
  have hm : (List.ofFn positions).map C = (List.ofFn l).map bankColour := by
    simp only [List.map_ofFn,Function.comp_def,hC]
  rw [List.count_eq_length_filter]
  let F (a : Fin 3) : Bool := a == bankColour b
  change ((List.ofFn positions).filter (F ∘ C)).length = _
  rw [← List.length_map C,← List.filter_map,hm,List.filter_map,List.length_map]
  simp only [F,Function.comp_def,h]

private theorem mixed_moment_cast {k n c : ℕ} (Q : Fin c → Fin c → ℝ)
    (hk : k = n) (C : Fin n → Fin c) :
    synchronizedMixedMoment Q (fun i => C (Fin.cast hk i)) = synchronizedMixedMoment Q C := by
  cases hk
  rfl

private theorem trace_two_insertion_word {T : ℝ} [Fact (0 < T)] (lam d : ℝ)
    (hlam : 0 < lam) (hd : 0 < d) {m n : ℕ} (l : Fin m → Fin 2) (r : Fin n → Fin 2) :
    (canonicalHeatTrace lam d (synchronizedPolynomialWord
      (2 :: (List.ofFn (bankColour ∘ l) ++ 2 :: List.ofFn (bankColour ∘ r)))) : ℂ) =
      canonicalQBankSpectralMoment (T := T) lam ((canonicalHeatQ lam)^d)
        ((List.ofFn l).count 0) ((List.ofFn r).count 0) *
      canonicalQBankSpectralMoment (T := T) lam ((canonicalHeatQ lam)^d)
        ((List.ofFn l).count 1) ((List.ofFn r).count 1) := by
  let k := (m+(n+1))+1
  let Z : Fin k := (Fin.natAdd m (0 : Fin (n+1))).succ
  let L (i : Fin m) : Fin k := (i.castLE (Nat.le_add_right m (n+1))).succ
  let R (i : Fin n) : Fin k := (Fin.natAdd m i.succ).succ
  let C : Fin k → Fin 3 := Fin.cons 2 (Fin.append (bankColour ∘ l) (Fin.cons 2 (bankColour ∘ r)))
  have hpos : List.finRange k = 0 :: (List.ofFn L ++ Z :: List.ofFn R) := by
    change List.ofFn (id : Fin k → Fin k) = _
    rw [List.ofFn_succ,List.ofFn_add,List.ofFn_succ]
    rfl
  have hCL (i : Fin m) : C (L i) = bankColour (l i) := by simp [C,L]
  have hCR (i : Fin n) : C (R i) = bankColour (r i) := by simp [C,R]
  have hne {a : ℕ} (P : Fin a → Fin k) (w : Fin a → Fin 2)
      (hw : ∀ i, C (P i) = bankColour (w i)) : ∀ x ∈ List.ofFn P, C x ≠ 2 := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    rw [hw]
    exact bank_colour_ne_interaction _
  have hs := canonical_two_insertion_source_spectral (T := T) lam d hlam hd C 0 Z
    (List.ofFn L) (List.ofFn R) hpos (by simp [C]) (by simp [C,Z]) (hne L l hCL) (hne R r hCR)
  have he (b : Fin 2) : _ := bank_position_count C L l hCL b
  have hf (b : Fin 2) : _ := bank_position_count C R r hCR b
  rw [← show bankColour 0 = 0 by rfl,← show bankColour 1 = 1 by rfl,he,he,hf,hf] at hs
  have hw : List.ofFn C = 2 :: (List.ofFn (bankColour ∘ l) ++ 2 :: List.ofFn (bankColour ∘ r)) := by
    unfold C
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,List.ofFn_fin_append]
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
  rw [← hw,canonicalHeatTrace,synchronized_trace_word]
  rw [show (List.ofFn C).get = fun i => C (Fin.cast List.length_ofFn i) from
    funext (List.get_ofFn C),mixed_moment_cast]
  exact hs

def canonicalQBankTensorWeight {T : ℝ} [Fact (0 < T)] (lam r : ℝ)
    (z : CanonicalQBankPair T × CanonicalQBankPair T) : ℂ :=
  canonicalQBankPairWeight lam r z.1 * canonicalQBankPairWeight lam r z.2

private def chooseBank (x y : ℂ) (i : Fin 2) : ℂ := if i=0 then x else y

private theorem product_bank_choices {n : ℕ} (f : Fin 2 → ℂ) (l : Fin n → Fin 2) :
    orderedFactors (fun k => f (l k)) = f 0^((List.ofFn l).count 0) * f 1^((List.ofFn l).count 1) := by
  unfold orderedFactors
  change (List.ofFn (f ∘ l)).prod = _
  rw [← List.map_ofFn,Finset.prod_list_map_count]
  have h (b : Fin 2) (hb : b ∉ (List.ofFn l).toFinset) : f b^((List.ofFn l).count b) = 1 := by
    rw [List.count_eq_zero_of_not_mem (fun h => hb (List.mem_toFinset.mpr h)),pow_zero]
  rw [← Fin.prod_univ_two (fun b => f b^((List.ofFn l).count b))]
  exact Finset.prod_subset (Finset.subset_univ _) (fun b _ => h b)

/-- Sum every free slot of the original two-insertion word on the
product of the two one-bank spectral measures. -/
theorem canonical_two_insertion_power_spectral {T : ℝ} [Fact (0 < T)] (lam d : ℝ)
    (hlam : 0 < lam) (hd : 0 < d) (m n : ℕ) :
    let S : SynchronizedAlgebra 3 := FreeAlgebra.ι ℝ 0 + FreeAlgebra.ι ℝ 1
    let Y : SynchronizedAlgebra 3 := FreeAlgebra.ι ℝ 2
    (canonicalHeatTrace lam d (Y*S^m*Y*S^n) : ℂ) =
      ∫ z : CanonicalQBankPair T × CanonicalQBankPair T,
        canonicalQBankTensorWeight lam ((canonicalHeatQ lam)^d) z *
          (canonicalQBankCoordinate lam z.1.1 + canonicalQBankCoordinate lam z.2.1)^m *
          (canonicalQBankCoordinate lam z.1.2 + canonicalQBankCoordinate lam z.2.2)^n
        ∂((canonicalQBankPairMeasure (T := T)).prod canonicalQBankPairMeasure) := by
  classical
  let A (b : Fin 2) : SynchronizedAlgebra 3 := FreeAlgebra.ι ℝ (bankColour b)
  let S := A 0 + A 1
  let Y : SynchronizedAlgebra 3 := FreeAlgebra.ι ℝ 2
  let τ := canonicalHeatTrace lam d
  let X := CanonicalQBankPair T
  let μ : Measure X := canonicalQBankPairMeasure
  letI : IsFiniteMeasure μ := by unfold μ canonicalQBankPairMeasure; infer_instance
  let W := canonicalQBankTensorWeight (T := T) lam ((canonicalHeatQ lam)^d)
  let u := canonicalQBankCoordinate (T := T) lam
  let L (z : X × X) := chooseBank (u z.1.1) (u z.2.1)
  let R (z : X × X) := chooseBank (u z.1.2) (u z.2.2)
  let f (l : Fin m → Fin 2) (r : Fin n → Fin 2) (z : X × X) :=
    W z * orderedFactors (fun k => L z (l k)) * orderedFactors (fun k => R z (r k))
  have hq : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hW₀ := canonical_q_bank_pair_weight_continuous (T := T) lam ((canonicalHeatQ lam)^d) hlam
    (Real.rpow_nonneg (Real.exp_pos _).le _) (Real.rpow_lt_one (Real.exp_pos _).le hq hd)
  have hW : Continuous W := (hW₀.comp continuous_fst).mul (hW₀.comp continuous_snd)
  have hu : Continuous u := canonical_q_bank_coordinate_continuous lam
  have hf (l : Fin m → Fin 2) (r : Fin n → Fin 2) : Integrable (f l r) (μ.prod μ) := by
    have hL (i : Fin 2) : Continuous (fun z : X × X => L z i) := by
      by_cases hi : i=0
      · simpa only [L,chooseBank,if_pos hi] using hu.comp (continuous_fst.comp continuous_fst)
      · simpa only [L,chooseBank,if_neg hi] using hu.comp (continuous_fst.comp continuous_snd)
    have hR (i : Fin 2) : Continuous (fun z : X × X => R z i) := by
      by_cases hi : i=0
      · simpa only [R,chooseBank,if_pos hi] using hu.comp (continuous_snd.comp continuous_fst)
      · simpa only [R,chooseBank,if_neg hi] using hu.comp (continuous_snd.comp continuous_snd)
    have hc : Continuous (f l r) := by
      unfold f orderedFactors
      simp_rw [List.prod_ofFn]
      exact (hW.mul (continuous_finset_prod _ (fun i _ => hL (l i)))).mul
        (continuous_finset_prod _ (fun i _ => hR (r i)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hword (l : Fin m → Fin 2) (r : Fin n → Fin 2) :
      (τ (Y*orderedFactors (fun k => A (l k))*Y*orderedFactors (fun k => A (r k))) : ℂ) =
        ∫ z, f l r z ∂μ.prod μ := by
    have hw : Y*orderedFactors (fun k => A (l k))*Y*orderedFactors (fun k => A (r k)) =
        synchronizedPolynomialWord (2 :: (List.ofFn (bankColour ∘ l) ++ 2 :: List.ofFn (bankColour ∘ r))) := by
      simp [synchronizedPolynomialWord,orderedFactors,List.map_append,List.prod_append,List.map_ofFn,
        A,Y,Function.comp_def,mul_assoc]
    rw [hw,trace_two_insertion_word (T := T) lam d hlam hd]
    unfold canonicalQBankSpectralMoment
    rw [← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards [] with z
    change _ = W z * orderedFactors (fun k => L z (l k)) * orderedFactors (fun k => R z (r k))
    rw [product_bank_choices (L z) l,product_bank_choices (R z) r]
    simp only [L,R,chooseBank,if_true,if_neg (by decide : (1 : Fin 2) ≠ 0),W,
      canonicalQBankTensorWeight,canonicalQBankPairWeight,u]
    ring
  have hp (k : ℕ) : S^k = ∑ l : Fin k → Fin 2, orderedFactors (fun i => A (l i)) := by
    rw [← product_of_position_sums (fun (_ : Fin k) => A),Fin.sum_univ_two]
    simp [orderedFactors,S]
  change (τ (Y*S^m*Y*S^n) : ℂ) = _
  have hexpand : Y*S^m*Y*S^n = ∑ l : Fin m → Fin 2, ∑ r : Fin n → Fin 2,
      Y*orderedFactors (fun k => A (l k))*Y*orderedFactors (fun k => A (r k)) := by
    rw [hp m,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,hp n]
    simp only [Finset.mul_sum]
  rw [hexpand]
  simp only [map_sum,Complex.ofReal_sum,hword]
  have hsum_int : (∑ l, ∑ r, ∫ z, f l r z ∂μ.prod μ) =
      ∫ z, ∑ l, ∑ r, f l r z ∂μ.prod μ := calc
    _ = ∑ l, ∫ z, ∑ r, f l r z ∂μ.prod μ := by
      apply Finset.sum_congr rfl
      intro l _
      exact (integral_finset_sum _ (f := f l) (fun r _ => hf l r)).symm
    _ = _ := (integral_finset_sum _ (fun l _ => integrable_finset_sum _ (fun r _ => hf l r))).symm
  rw [hsum_int]
  apply integral_congr_ae
  filter_upwards [] with z
  have hsum (k : ℕ) (g : Fin 2 → ℂ) :
      (∑ l : Fin k → Fin 2, orderedFactors (fun i => g (l i))) = (g 0 + g 1)^k := by
    rw [← product_of_position_sums (fun (_ : Fin k) => g),Fin.sum_univ_two]
    simp [orderedFactors]
  simp only [f,← Finset.mul_sum,← Finset.sum_mul]
  rw [hsum m (L z),hsum n (R z)]
  rfl

#print axioms trace_two_insertion_word
#print axioms canonical_q_bank_pair_weight_continuous
#print axioms canonical_two_insertion_power_spectral

end SixBirdsBH.Replica
