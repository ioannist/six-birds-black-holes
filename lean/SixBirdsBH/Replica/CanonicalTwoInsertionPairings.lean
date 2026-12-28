import SixBirdsBH.Replica.CanonicalHeatSource
import SixBirdsBH.Replica.SynchronizedWeightedScan

/-! At the common two-insertion cut the two banks retain their own
pairings, and the same interaction chord crosses through both banks. -/
noncomputable section
open Finset
open scoped BigOperators

namespace SixBirdsBH.Replica

def canonicalBankChordWeight {k : ℕ} (q r : ℝ) (Y : Fin k × Fin k)
    (P : Finset (Fin k × Fin k)) : ℝ :=
  (∏ e ∈ P, ∏ f ∈ P, if replicaOrientedCrossing e f then q else 1) *
    ∏ e ∈ P, if replicaOrientedCrossing e Y ∨ replicaOrientedCrossing Y e then r else 1

private theorem crossing_partition {k : ℕ} (Q : Fin 3 → Fin 3 → ℝ)
    (S : Finset (Fin k × Fin k)) (C : Fin k → Fin 3) :
    (∏ e ∈ S, ∏ f ∈ S, if replicaOrientedCrossing e f then Q (C e.1) (C f.1) else 1) =
    ∏ i : Fin 3, ∏ j : Fin 3,
      ∏ e ∈ S.filter (fun e => C e.1 = i), ∏ f ∈ S.filter (fun f => C f.1 = j),
        if replicaOrientedCrossing e f then Q i j else 1 := by
  let w (e f : Fin k × Fin k) := if replicaOrientedCrossing e f then Q (C e.1) (C f.1) else 1
  change (∏ e ∈ S, ∏ f ∈ S, w e f) = _
  rw [← prod_fiberwise S (fun e => C e.1) (fun e => ∏ f ∈ S, w e f)]
  apply prod_congr rfl
  intro i _
  simp_rw [← prod_fiberwise S (fun f => C f.1) (fun f => w _ f)]
  rw [prod_comm]
  apply prod_congr rfl
  intro j _
  apply prod_congr rfl
  intro e he
  apply prod_congr rfl
  intro f hf
  simp [w,(mem_filter.mp he).2,(mem_filter.mp hf).2]

theorem canonical_two_insertion_cross_weight {k : ℕ} (lam d : ℝ)
    (S : Finset (Fin k × Fin k)) (C : Fin k → Fin 3) (Y : Fin k × Fin k)
    (hY : S.filter (fun e => C e.1 = 2) = {Y}) :
    (∏ e ∈ S, ∏ f ∈ S,
      if replicaOrientedCrossing e f then canonicalHeatCrossing lam d (C e.1) (C f.1) else 1) =
    canonicalBankChordWeight (canonicalHeatQ lam) ((canonicalHeatQ lam)^d) Y
      (S.filter fun e => C e.1 = 0) *
    canonicalBankChordWeight (canonicalHeatQ lam) ((canonicalHeatQ lam)^d) Y
      (S.filter fun e => C e.1 = 1) := by
  let q := canonicalHeatQ lam
  let r := q^d
  let P (i : Fin 3) := S.filter fun e => C e.1 = i
  have hm (T : Finset (Fin k × Fin k)) :
      (∏ e ∈ T, if replicaOrientedCrossing e Y then r else 1) *
        (∏ e ∈ T, if replicaOrientedCrossing Y e then r else 1) =
      ∏ e ∈ T, if replicaOrientedCrossing e Y ∨ replicaOrientedCrossing Y e then r else 1 := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro e _
    by_cases h : replicaOrientedCrossing e Y
    · have h' : ¬replicaOrientedCrossing Y e := fun hc => lt_asymm h.1 hc.1
      simp [h,h']
    · simp [h]
  have hId : ¬replicaOrientedCrossing Y Y := fun h => lt_irrefl _ h.1
  rw [crossing_partition]
  change (∏ i : Fin 3, ∏ j : Fin 3, ∏ e ∈ P i, ∏ f ∈ P j,
      if replicaOrientedCrossing e f then canonicalHeatCrossing lam d i j else 1) = _
  have hP : P 2 = {Y} := hY
  simp only [Fin.prod_univ_three, hP, Finset.prod_singleton]
  simp [canonicalHeatCrossing,hId,show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide,show (0 : Fin 3) ≠ 1 by decide,
    show (1 : Fin 3) ≠ 0 by decide]
  change _ = canonicalBankChordWeight q r Y (P 0)*canonicalBankChordWeight q r Y (P 1)
  unfold canonicalBankChordWeight
  rw [← hm,← hm]
  ac_rfl

private abbrev OrderedPairing {α : Type*} (l : List α) :=
  {p // p ∈ replicaPairings l}

private instance {α : Type*} [DecidableEq α] (l : List α) : Fintype (OrderedPairing l) :=
  Fintype.ofFinset (replicaPairings l).toFinset (fun _ => List.mem_toFinset)

private theorem ordered_pairing_sum {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (f : List (α × α) → ℝ) :
    ((replicaPairings l).map f).sum = ∑ p : OrderedPairing l, f p.val := by
  rw [← List.sum_toFinset _ (replica_pairings_nodup l hl)]
  exact Finset.sum_subtype _ (fun _ => List.mem_toFinset) f

def canonicalBankChordSum {k : ℕ} (q r : ℝ) (Y : Fin k × Fin k) (l : List (Fin k)) : ℝ :=
  ((replicaPairings l).map (fun p => canonicalBankChordWeight q r Y p.toFinset)).sum

theorem canonical_two_insertion_opening_pairings {k : ℕ} (lam d : ℝ) (C : Fin k → Fin 3)
    (l : List (Fin k)) (hl : l.Pairwise (· < ·)) (Y : Fin k × Fin k)
    (hY : replicaColourPositions C l 2 = [Y.1,Y.2]) :
    ((replicaPairings l).map (replicaPairingColourWeight (canonicalHeatCrossing lam d) C)).sum =
      canonicalBankChordSum (canonicalHeatQ lam) ((canonicalHeatQ lam)^d) Y (replicaColourPositions C l 0) *
      canonicalBankChordSum (canonicalHeatQ lam) ((canonicalHeatQ lam)^d) Y (replicaColourPositions C l 1) := by
  classical
  let L (i : Fin 3) := replicaColourPositions C l i
  let good (p : List (Fin k × Fin k)) := ∀ e ∈ p, C e.1 = C e.2
  let G := {p // p ∈ replicaPairings l ∧ good p}
  have hG (x : List (Fin k × Fin k)) : x ∈ (replicaPairings l).toFinset.filter good ↔
      x ∈ replicaPairings l ∧ good x := by simp
  letI : Fintype G := Fintype.ofFinset ((replicaPairings l).toFinset.filter good) hG
  let Q := canonicalHeatCrossing lam d
  let w (p : List (Fin k × Fin k)) := ∏ e ∈ p.toFinset, ∏ f ∈ p.toFinset,
    if replicaOrientedCrossing e f then Q (C e.1) (C f.1) else 1
  have hsum : ((replicaPairings l).map (replicaPairingColourWeight Q C)).sum = ∑ p : G, w p.val := by
    have hW (p : List (Fin k × Fin k)) : replicaPairingColourWeight Q C p =
        (if good p then w p else 0) := by
      by_cases hh : ∀ e ∈ p, C e.1 = C e.2
      · simp only [replicaPairingColourWeight,good,w,if_pos hh,replicaPairingCrossWeight]
      · simp only [replicaPairingColourWeight,good,if_neg hh]
    have hmap : (replicaPairings l).map (replicaPairingColourWeight Q C) =
        (replicaPairings l).map (fun p => if good p then w p else 0) :=
      List.map_congr_left (fun p _ => hW p)
    rw [hmap]
    rw [← List.sum_toFinset _ (replica_pairings_nodup l (hl.imp fun h => ne_of_lt h)), ← Finset.sum_filter]
    exact Finset.sum_subtype _ hG w
  let q := canonicalHeatQ lam
  let r := q^d
  let e := replicaColourPairingEquiv C l hl
  let v (i : Fin 3) (p : OrderedPairing (L i)) : ℝ :=
    if i = 2 then 1 else canonicalBankChordWeight q r Y p.val.toFinset
  have hv (p : G) : w p.val = ∏ i : Fin 3, v i (e p i) := by
    have hF (i : Fin 3) : (e p i).val.toFinset = p.val.toFinset.filter (fun f => C f.1 = i) := by
      change (replicaColourPairingEquiv C l hl p i).val.toFinset = _
      simp [List.toFinset_filter]
    have ht : (e p 2).val = [Y] := by
      have hE : replicaPairings [Y.1,Y.2] = [[Y]] := by
        rw [replicaPairings]
        simp [List.ofFn_succ,replicaPairings]
      have hmem (p₀ : List (Fin k × Fin k)) : p₀ ∈ replicaPairings (L 2) ↔ p₀ ∈ [[Y]] := by
        change p₀ ∈ replicaPairings (replicaColourPositions C l 2) ↔ _
        rw [hY,hE]
      exact List.mem_singleton.mp ((hmem _).mp (e p 2).property)
    have hS : p.val.toFinset.filter (fun f => C f.1 = 2) = {Y} := by
      rw [← hF,ht]
      simp
    unfold w
    rw [canonical_two_insertion_cross_weight lam d _ C Y hS, Fin.prod_univ_three]
    simp [v,hF,q,r]
  rw [hsum,Fintype.sum_equiv e (fun p => w p.val) (fun f => ∏ i, v i (f i)) hv, ← Fintype.prod_sum]
  rw [Fin.prod_univ_three]
  have hN (i : Fin 3) : (L i).Nodup := (hl.imp fun h => ne_of_lt h).filter _
  have hbase : ((replicaPairings (L 2)).map (fun _ => (1 : ℝ))).sum = 1 := by
    change ((replicaPairings (replicaColourPositions C l 2)).map (fun _ => (1 : ℝ))).sum = 1
    rw [hY,replicaPairings]
    simp [List.ofFn_succ,replicaPairings]
  have hv2 : ∑ j : OrderedPairing (L 2), v 2 j = 1 := by
    simp only [v, if_pos rfl]
    exact (ordered_pairing_sum (L 2) (hN 2) (fun _ => 1)).symm.trans hbase
  rw [hv2,mul_one]
  simp only [v,show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide,if_false]
  unfold canonicalBankChordSum
  rw [ordered_pairing_sum _ (hN 0), ordered_pairing_sum _ (hN 1)]

theorem synchronized_mixed_moment_opening_sum {k c : ℕ} (Q : Fin c → Fin c → ℝ)
    (C : Fin k → Fin c) : synchronizedMixedMoment Q C =
      ((replicaPairings (List.finRange k)).map (replicaPairingColourWeight Q C)).sum := by
  classical
  let l := List.finRange k
  let good (p : List (Fin k × Fin k)) := ∀ e ∈ p, C e.1 = C e.2
  let w (p : List (Fin k × Fin k)) := replicaPairingCrossWeight Q C p
  have hmatch (p : SynchronizedPairing k) : synchronizedPairMatches p C ↔ good p.val := by
    rw [synchronized_pair_matches_iff]
    constructor
    · intro h e he
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
      exact h i
    · intro h i
      exact h _ (List.get_mem _ _)
  unfold synchronizedMixedMoment
  simp_rw [synchronized_crossing_product_endpoints,hmatch]
  change (List.map (fun p => if good p.val then w p.val else 0) (replicaPairings l).attach).sum = _
  have he : ((replicaPairings l).attach.map (fun p => if good p.val then w p.val else 0)) =
      (replicaPairings l).map (fun p => if good p then w p else 0) := by
    simpa only [List.unattach_attach] using
      (List.map_subtype (l := (replicaPairings l).attach)
        (f := fun p => if good p.val then w p.val else 0)
        (g := fun p => if good p then w p else 0) (fun _ _ => rfl))
  rw [he]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  by_cases hh : ∀ e ∈ p, C e.1 = C e.2
  · simp only [replicaPairingColourWeight,good,w,if_pos hh]
  · simp only [replicaPairingColourWeight,good,if_neg hh]

/-- The two-insertion source moment factors into the two bank pairing
sums with the identical marked chord in each sum. The two interaction
positions are never independently paired. -/
theorem canonical_two_insertion_source_pairings {k : ℕ} (lam d : ℝ) (C : Fin k → Fin 3)
    (Y : Fin k × Fin k) (hY : replicaColourPositions C (List.finRange k) 2 = [Y.1,Y.2]) :
    synchronizedMixedMoment (canonicalHeatCrossing lam d) C =
      canonicalBankChordSum (canonicalHeatQ lam) ((canonicalHeatQ lam)^d) Y
        (replicaColourPositions C (List.finRange k) 0) *
      canonicalBankChordSum (canonicalHeatQ lam) ((canonicalHeatQ lam)^d) Y
        (replicaColourPositions C (List.finRange k) 1) := by
  rw [synchronized_mixed_moment_opening_sum,
    canonical_two_insertion_opening_pairings lam d C _ (replica_finRange_pairwise_lt k) Y hY]

#print axioms canonical_two_insertion_cross_weight
#print axioms canonical_two_insertion_opening_pairings
#print axioms synchronized_mixed_moment_opening_sum
#print axioms canonical_two_insertion_source_pairings

end SixBirdsBH.Replica
