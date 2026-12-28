import SixBirdsBH.Replica.CanonicalTwoInsertionPairings
import SixBirdsBH.Replica.CanonicalQBankScan

/-! The finite-q transfer on each bank is the original coloured word's
same-bank pairing sum, with both shared interaction slots retained. -/
noncomputable section

namespace SixBirdsBH.Replica

theorem canonical_bank_chord_sum_eq_transfer {k : ℕ} (lam d : ℝ) (C : Fin k → Fin 3)
    (A : Fin 3) (hA : A ≠ 2) (y z : Fin k) (left right : List (Fin k))
    (hy : C y = 2) (hz : C z = 2)
    (hLeft : ∀ a ∈ left, C a ≠ 2) (hRight : ∀ a ∈ right, C a ≠ 2)
    (hord : (y :: (left ++ z :: right)).Pairwise (· < ·)) :
    canonicalBankChordSum (canonicalHeatQ lam) ((canonicalHeatQ lam)^d) (y,z)
      (replicaColourPositions C (y :: (left ++ z :: right)) A) =
      canonicalQBankTwoPoint (canonicalHeatQ lam) ((canonicalHeatQ lam)^d)
        (replicaColourPositions C left A).length (replicaColourPositions C right A).length := by
  let l := y :: (left ++ z :: right)
  let L := replicaColourPositions C left A
  let R := replicaColourPositions C right A
  let bank := y :: (L ++ z :: R)
  let Q := canonicalHeatCrossing lam d
  have hL : ∀ x ∈ L, C x = A := fun x h => beq_iff_eq.mp (List.mem_filter.mp h).2
  have hR : ∀ x ∈ R, C x = A := fun x h => beq_iff_eq.mp (List.mem_filter.mp h).2
  have ha (xs : List (Fin k)) (h : ∀ x ∈ xs, C x ≠ 2) :
      xs.filter (fun x => decide (C x=A ∨ C x=2)) = replicaColourPositions C xs A := by
    apply List.filter_congr
    intro x hx
    by_cases he : C x=A <;> simp [he,h x hx]
  have hbank : bank = l.filter (fun x => decide (C x=A ∨ C x=2)) := by
    unfold bank l L R
    rw [List.filter_cons,List.filter_append,ha left hLeft,List.filter_cons,ha right hRight]
    simp [hy,hz]
  have hsort : bank.Pairwise (· < ·) := hbank ▸ hord.filter _
  have hf (xs : List (Fin k)) (h : ∀ x ∈ xs, C x=A) :
      xs.filter (fun x => C x == (2 : Fin 3)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have hm := List.mem_filter.mp hx
    exact hA ((h x hm.1).symm.trans (beq_iff_eq.mp hm.2))
  have hY : replicaColourPositions C bank 2 = [y,z] := by
    simp [replicaColourPositions,bank,List.filter_append,hy,hz,hf L hL,hf R hR]
  have hAeq : replicaColourPositions C bank A = replicaColourPositions C l A := by
    rw [hbank,replicaColourPositions,replicaColourPositions,List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases h : C x=A <;> simp [h]
  have hEmpty (j : Fin 3) (hji : j ≠ A) (hjY : j ≠ 2) : replicaColourPositions C bank j = [] := by
    rw [hbank]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have hm := List.mem_filter.mp hx
    have he := beq_iff_eq.mp hm.2
    have hk := of_decide_eq_true (List.mem_filter.mp hm.1).2
    rcases hk with h | h
    · exact hji (he.symm.trans h)
    · exact hjY (he.symm.trans h)
  have hMap (xs : List (Fin k)) (h : ∀ x ∈ xs, C x=A) : xs.map C = List.replicate xs.length A := by
    rw [← List.map_const']
    exact List.map_congr_left h
  have hW : ((replicaPairings bank).map (replicaPairingColourWeight Q C)).sum =
      canonicalQBankTwoPoint (canonicalHeatQ lam) ((canonicalHeatQ lam)^d) L.length R.length := by
    rw [replica_opening_sum_eq_scan Q C bank hsort]
    rw [replica_scan_moment_eq_colour_rec Q C [] bank (by simp) hsort (by simp)]
    have he : bank.map C = 2 :: (List.replicate L.length A ++ 2 :: List.replicate R.length A) := by
      simp [bank,List.map_append,hy,hz,hMap L hL,hMap R hR]
    rw [he]
    simpa [Q,canonicalHeatCrossing,hA,show (2 : Fin 3) ≠ A from hA.symm] using
      (canonical_q_scan_two_insertions Q A 2 hA L.length R.length)
  have hP := canonical_two_insertion_opening_pairings lam d C bank hsort (y,z) hY
  rw [hW] at hP
  have hempty : canonicalBankChordSum (canonicalHeatQ lam) ((canonicalHeatQ lam)^d) (y,z) [] = 1 := by
    simp [canonicalBankChordSum,replicaPairings,canonicalBankChordWeight]
  fin_cases A
  · have he : replicaColourPositions C bank 0 = replicaColourPositions C l 0 := hAeq
    rw [he,hEmpty 1 (by decide) (by decide),hempty,mul_one] at hP
    exact hP.symm
  · have he : replicaColourPositions C bank 1 = replicaColourPositions C l 1 := hAeq
    rw [he,hEmpty 0 (by decide) (by decide),hempty,one_mul] at hP
    exact hP.symm
  · exact (hA rfl).elim

/-- Both transfer factors evaluate one synchronized moment. The two banks
use the counts in the same intervals between the original interaction slots. -/
theorem canonical_two_insertion_source_transfer {k : ℕ} (lam d : ℝ) (C : Fin k → Fin 3)
    (y z : Fin k) (left right : List (Fin k))
    (hpositions : List.finRange k = y :: (left ++ z :: right))
    (hy : C y = 2) (hz : C z = 2)
    (hLeft : ∀ a ∈ left, C a ≠ 2) (hRight : ∀ a ∈ right, C a ≠ 2) :
    synchronizedMixedMoment (canonicalHeatCrossing lam d) C =
      canonicalQBankTwoPoint (canonicalHeatQ lam) ((canonicalHeatQ lam)^d)
        (replicaColourPositions C left 0).length (replicaColourPositions C right 0).length *
      canonicalQBankTwoPoint (canonicalHeatQ lam) ((canonicalHeatQ lam)^d)
        (replicaColourPositions C left 1).length (replicaColourPositions C right 1).length := by
  have hnoY (xs : List (Fin k)) (h : ∀ a ∈ xs, C a ≠ 2) :
      replicaColourPositions C xs 2 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨hm,hc⟩ := List.mem_filter.mp hx
    exact h x hm (beq_iff_eq.mp hc)
  have hY : replicaColourPositions C (List.finRange k) 2 = [(y,z).1,(y,z).2] := by
    rw [hpositions]
    simp [replicaColourPositions,hy,hz,List.filter_append,
      show left.filter (fun x => C x == 2) = [] from hnoY left hLeft,
      show right.filter (fun x => C x == 2) = [] from hnoY right hRight]
  have hs : (y :: (left ++ z :: right)).Pairwise (· < ·) :=
    hpositions ▸ replica_finRange_pairwise_lt k
  rw [canonical_two_insertion_source_pairings lam d C (y,z) hY,hpositions]
  rw [canonical_bank_chord_sum_eq_transfer lam d C 0 (by decide) y z left right hy hz hLeft hRight hs,
    canonical_bank_chord_sum_eq_transfer lam d C 1 (by decide) y z left right hy hz hLeft hRight hs]

#print axioms canonical_bank_chord_sum_eq_transfer
#print axioms canonical_two_insertion_source_transfer

end SixBirdsBH.Replica
