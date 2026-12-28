import SixBirdsBH.Replica.PhysicalGaussianMoments
import Mathlib.MeasureTheory.Integral.Pi

/-! A pairing recurrence for the original independent Gaussian bank.
The positions that have the same label are kept as distinct terms. -/
noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace SixBirdsBH.Replica

def gaussianWordMoment {I : Type*} [Fintype I] (v : I → ℝ≥0) (l : List I) : ℝ :=
  ∫ g : I → ℝ, (l.map g).prod ∂Measure.pi (fun i => gaussianReal 0 (v i))

private theorem gaussian_word_moment_product {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ≥0) (l : List I) :
    gaussianWordMoment v l = ∏ i, ∫ x : ℝ, x^(l.count i) ∂gaussianReal 0 (v i) := by
  have h (g : I → ℝ) : (l.map g).prod = ∏ i, g i^(l.count i) := by
    rw [Finset.prod_list_map_count]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [List.count_eq_zero_of_not_mem (fun h => hi (List.mem_toFinset.mpr h)), pow_zero]
  unfold gaussianWordMoment
  simp_rw [h]
  exact integral_fintype_prod_eq_prod (fun i (x : ℝ) => x^(l.count i))

private theorem count_cons_get_eraseIdx {I : Type*} [DecidableEq I] (l : List I)
    (j : Fin l.length) (a : I) :
    (l.get j :: l.eraseIdx j.val).count a = l.count a := by
  induction l with
  | nil => exact Fin.elim0 j
  | cons b l ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · have h := ih j
      have hget : (b :: l).get j.succ = l.get j := rfl
      simp only [hget, List.count_cons, Fin.val_succ, List.eraseIdx_cons_succ] at h ⊢
      omega

private theorem count_occurrence_positions {I : Type*} [DecidableEq I] (l : List I) (a : I) :
    (∑ j : Fin l.length, if l.get j = a then (1 : ℕ) else 0) = l.count a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    change (∑ j : Fin (l.length+1), if (b :: l).get j = a then (1 : ℕ) else 0) = _
    rw [Fin.sum_univ_succ]
    have hget (j : Fin l.length) : (b :: l).get j.succ = l.get j := rfl
    simp only [List.get_cons_zero, hget, ih, List.count_cons, beq_iff_eq]
    omega

theorem gaussian_word_pairing_step {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ≥0) (a : I) (l : List I) :
    gaussianWordMoment v (a :: l) =
      ∑ j : Fin l.length,
        if l.get j = a then (v a : ℝ) * gaussianWordMoment v (l.eraseIdx j.val) else 0 := by
  let M (i : I) (r : ℕ) := ∫ x : ℝ, x^r ∂gaussianReal 0 (v i)
  let R := ∏ i ∈ Finset.univ.erase a, M i (l.count i)
  have isolate (p : List I) :
      gaussianWordMoment v p = M a (p.count a) * ∏ i ∈ Finset.univ.erase a, M i (p.count i) := by
    rw [gaussian_word_moment_product, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have hc : gaussianWordMoment v (a :: l) = M a (l.count a+1) * R := by
    rw [isolate, List.count_cons_self]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hne := (Finset.mem_erase.mp hi).1
    rw [List.count_cons_of_ne hne.symm]
  have hr (j : Fin l.length) (hja : l.get j = a) :
      gaussianWordMoment v (l.eraseIdx j.val) = M a (l.count a-1) * R := by
    rw [isolate]
    have he (i : I) := count_cons_get_eraseIdx l j i
    have ha := count_cons_get_eraseIdx l j a
    rw [hja, List.count_cons_self] at ha
    rw [show (l.eraseIdx j.val).count a = l.count a-1 by omega]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := (Finset.mem_erase.mp hi).1
    have h := he i
    rw [hja, List.count_cons_of_ne hi'.symm] at h
    rw [h]
  have hsum : (∑ j : Fin l.length, if l.get j = a then (v a : ℝ) * gaussianWordMoment v (l.eraseIdx j.val) else 0) =
      (l.count a : ℝ) * ((v a : ℝ) * (M a (l.count a-1) * R)) := by
    calc
      _ = ∑ j : Fin l.length, ((if l.get j = a then (1 : ℕ) else 0) : ℝ) *
          ((v a : ℝ) * (M a (l.count a-1) * R)) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : l.get j = a
        · rw [if_pos h, if_pos h, hr j h, Nat.cast_one, one_mul]
        · rw [if_neg h, if_neg h, zero_mul]
      _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast count_occurrence_positions l a
  rw [hc, hsum]
  rcases h : l.count a with _ | r
  · have hz : M a 1 = 0 := centered_gaussian_odd_moment _ 0
    simp [hz]
  · have hh : M a (r+2) = (r+1 : ℝ)*(v a : ℝ)*M a r :=
      centered_gaussian_moment_recurrence _ _
    simp only [Nat.succ_sub_one, Nat.cast_succ]
    rw [hh]
    ring

#print axioms gaussian_word_pairing_step

/-- Every matching is listed with its multiplicity. Recursion chooses
one partner of the first remaining position and retains the list order
of all the other positions. -/
def replicaPairings {X : Type*} (l : List X) : List (List (X × X)) :=
  match l with
  | [] => [[]]
  | a :: l => (List.ofFn (fun j : Fin l.length =>
      (replicaPairings (l.eraseIdx j.val)).map (fun p => (a,l.get j) :: p))).flatten
termination_by l.length
decreasing_by exact (List.length_eraseIdx_le _ _).trans_lt (by simp)

theorem replica_pairing_perm {X : Type*} (l : List X) (p : List (X × X)) (hp : p ∈ replicaPairings l) :
    (p.flatMap (fun q => [q.1,q.2])).Perm l := by
  cases he : l with
  | nil =>
    rw [he] at hp
    rw [replicaPairings] at hp
    rcases List.mem_singleton.mp hp with rfl
    simp
  | cons a l =>
    rw [he] at hp
    rw [replicaPairings] at hp
    obtain ⟨_, hs, hp⟩ := List.mem_flatten.mp hp
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have h := replica_pairing_perm (l.eraseIdx j.val) q hq
    change (a :: l.get j :: q.flatMap (fun q => [q.1,q.2])).Perm (a :: l)
    exact List.Perm.cons _ ((h.cons _).trans (List.getElem_cons_eraseIdx_perm j.isLt))
termination_by l.length
decreasing_by
  try rw [he]
  exact Nat.lt_succ_of_le (List.length_eraseIdx_le _ _)

theorem replica_pairing_count {X : Type*} (k : ℕ) (l : List X) (hl : l.length = 2*k) :
    (replicaPairings l).length = Nat.doubleFactorial (2*k-1) := by
  induction k generalizing l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (by simpa using hl)
    simp [he, replicaPairings]
  | succ k ih =>
    cases l with
    | nil => simp at hl
    | cons a l =>
      have hlen : l.length = 2*k+1 := by simp only [List.length_cons] at hl; omega
      rw [replicaPairings, List.length_flatten, List.map_ofFn, List.sum_ofFn]
      have h (j : Fin l.length) : (l.eraseIdx j.val).length = 2*k := by
        rw [List.length_eraseIdx_of_lt j.isLt, hlen]
        omega
      simp only [Function.comp_apply, List.length_map, fun j => ih _ (h j), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hlen]
      rw [show 2*(k+1)-1=2*k+1 by omega, Nat.doubleFactorial_add_one]
      rfl

def gaussianPairWeight {I : Type*} [DecidableEq I] (v : I → ℝ≥0) (p : List (I × I)) : ℝ :=
  (p.map fun q => if q.1=q.2 then (v q.1 : ℝ) else 0).prod

theorem gaussian_word_all_pairings {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ≥0) (l : List I) :
    gaussianWordMoment v l = ((replicaPairings l).map (gaussianPairWeight v)).sum := by
  cases he : l with
  | nil => simp [gaussianWordMoment, replicaPairings, gaussianPairWeight]
  | cons a l =>
    rw [gaussian_word_pairing_step, replicaPairings, List.map_flatten, List.sum_flatten]
    simp only [List.map_ofFn, List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro j _
    have h := gaussian_word_all_pairings v (l.eraseIdx j.val)
    change (if l.get j = a then (v a : ℝ) * gaussianWordMoment v (l.eraseIdx j.val) else 0) =
      (((replicaPairings (l.eraseIdx j.val)).map (fun p => (a,l.get j) :: p)).map
        (gaussianPairWeight v)).sum
    rw [List.map_map]
    have hw (p : List (I × I)) : gaussianPairWeight v ((a,l.get j) :: p) =
        (if l.get j = a then (v a : ℝ) else 0) * gaussianPairWeight v p := by
      simp [gaussianPairWeight, eq_comm]
    simp_rw [Function.comp_def, hw, List.sum_map_mul_left, ← h]
    split_ifs <;> simp
termination_by l.length
decreasing_by
  try rw [he]
  exact Nat.lt_succ_of_le (List.length_eraseIdx_le _ _)

#print axioms replica_pairing_perm
#print axioms replica_pairing_count
#print axioms gaussian_word_all_pairings

/-- Changing the value assigned to a position leaves the enumerated
positional pairings and their multiplicities intact. -/
theorem replica_pairings_map {X Y : Type*} (f : X → Y) (l : List X) :
    replicaPairings (l.map f) = (replicaPairings l).map (List.map (Prod.map f f)) := by
  cases he : l with
  | nil => simp [replicaPairings]
  | cons a l =>
    rw [List.map_cons, replicaPairings, replicaPairings, List.map_flatten]
    congr 1
    rw [List.map_ofFn]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_ofFn, Function.comp_apply, List.length_map, Fin.val_cast,
        List.get_eq_getElem, List.getElem_map]
      have h := replica_pairings_map f (l.eraseIdx i)
      simp only [← List.eraseIdx_map] at h
      rw [h, List.map_map, List.map_map]
      rfl
termination_by l.length
decreasing_by
  try rw [he]
  exact Nat.lt_succ_of_le (List.length_eraseIdx_le _ _)

theorem gaussian_word_positional_pairings {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℝ≥0) {k : ℕ} (w : Fin k → I) :
    gaussianWordMoment v (List.ofFn w) =
      ((replicaPairings (List.finRange k)).map
        (fun p => gaussianPairWeight v (p.map (Prod.map w w)))).sum := by
  rw [gaussian_word_all_pairings, List.ofFn_eq_map, replica_pairings_map, List.map_map]
  rfl

#print axioms replica_pairings_map
#print axioms gaussian_word_positional_pairings

private def pairingEndpoint {k : ℕ} (p : List (Fin k × Fin k)) :
    Fin p.length × Bool → Fin k :=
  fun (i, b) => if b then (p.get i).2 else (p.get i).1

def replicaPairingEndpoints {k : ℕ} (p : List (Fin k × Fin k))
    (hp : p ∈ replicaPairings (List.finRange k)) : (Fin p.length × Bool) ≃ Fin k := by
  have h := replica_pairing_perm _ _ hp
  apply Equiv.ofBijective (pairingEndpoint p)
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro j
    have hj : j ∈ p.flatMap (fun q => [q.1,q.2]) := h.mem_iff.mpr (by simp)
    obtain ⟨q,hq,hj⟩ := List.mem_flatMap.mp hj
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hq
    rw [← hi] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with hj | hj
    · exact ⟨(i,false),hj.symm⟩
    · exact ⟨(i,true),hj.symm⟩
  · have hl := h.length_eq
    rw [List.length_flatMap, List.length_finRange] at hl
    have hsum (l : List (Fin k × Fin k)) : (l.map (fun _ => (2 : ℕ))).sum = l.length * 2 := by
      induction l with
      | nil => simp
      | cons q l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    change (p.map (fun _ => (2 : ℕ))).sum = k at hl
    simpa [hsum] using hl

theorem replica_pairing_endpoints_false {k : ℕ} (p : List (Fin k × Fin k))
    (hp : p ∈ replicaPairings (List.finRange k)) (i : Fin p.length) :
    replicaPairingEndpoints p hp (i,false) = (p.get i).1 := rfl

theorem replica_pairing_endpoints_true {k : ℕ} (p : List (Fin k × Fin k))
    (hp : p ∈ replicaPairings (List.finRange k)) (i : Fin p.length) :
    replicaPairingEndpoints p hp (i,true) = (p.get i).2 := rfl

theorem replica_pairing_size {k d : ℕ} (p : List (Fin k × Fin k))
    (hp : p ∈ replicaPairings (List.finRange k)) (hk : k = 2*d) : p.length = d := by
  have h := Fintype.card_congr (replicaPairingEndpoints p hp)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h
  omega

/-- In the Wick expansion each covariance identifies its two source
labels. After that identification the allocation of labels to pairs is
an unrestricted finite product, with one variance factor per pair. -/
theorem gaussian_pairing_sum {I : Type*} [Fintype I] [DecidableEq I] {k : ℕ}
    (v : I → ℝ≥0) (p : List (Fin k × Fin k)) (hp : p ∈ replicaPairings (List.finRange k))
    (F : (Fin k → I) → ℂ) :
    (∑ w, (gaussianPairWeight v (p.map (Prod.map w w)) : ℂ) * F w) =
      ∑ a : Fin p.length → I, (∏ i, (v (a i) : ℂ)) *
        F (fun j => a ((replicaPairingEndpoints p hp).symm j).1) := by
  classical
  let e := replicaPairingEndpoints p hp
  let lift (a : Fin p.length → I) (j : Fin k) := a (e.symm j).1
  have hleft (a : Fin p.length → I) (i : Fin p.length) : lift a (p.get i).1 = a i := by
    change a (e.symm (e (i,false))).1 = _
    rw [e.symm_apply_apply]
  have hright (a : Fin p.length → I) (i : Fin p.length) : lift a (p.get i).2 = a i := by
    change a (e.symm (e (i,true))).1 = _
    rw [e.symm_apply_apply]
  have hprod (w : Fin k → I) :
      (gaussianPairWeight v (p.map (Prod.map w w)) : ℂ) =
        ∏ i : Fin p.length, if w (p.get i).1 = w (p.get i).2 then (v (w (p.get i).1) : ℂ) else 0 := by
    unfold gaussianPairWeight
    rw [List.map_map, ← List.ofFn_getElem_eq_map, List.prod_ofFn, Complex.ofReal_prod]
    apply Finset.prod_congr rfl
    intro i _
    change Complex.ofReal (if w (p.get i).1 = w (p.get i).2 then (v (w (p.get i).1) : ℝ) else 0) = _
    split <;> simp_all
  have hi : Function.Injective lift := by
    intro a b hab
    funext i
    simpa only [hleft] using congrFun hab (p.get i).1
  have hz (w : Fin k → I) (hw : w ∉ (Finset.univ.image lift)) :
      (gaussianPairWeight v (p.map (Prod.map w w)) : ℂ) * F w = 0 := by
    have hn : ∃ i : Fin p.length, w (p.get i).1 ≠ w (p.get i).2 := by
      by_contra! h
      apply hw
      refine Finset.mem_image.mpr ⟨fun i => w (p.get i).1, Finset.mem_univ _, ?_⟩
      funext j
      obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective j
      cases b
      · rw [show e (i,false) = (p.get i).1 by rfl]
        exact hleft (fun q => w (p.get q).1) i
      · rw [show e (i,true) = (p.get i).2 by rfl]
        exact (hright (fun q => w (p.get q).1) i).trans (h i)
    obtain ⟨i,hi⟩ := hn
    rw [hprod, Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image lift)) (fun w _ hw => hz w hw),
    Finset.sum_image (fun _ _ _ _ h => hi h)]
  apply Finset.sum_congr rfl
  intro a _
  simp only [hprod, hleft, hright, if_true, lift, e]

#print axioms gaussian_pairing_sum

end SixBirdsBH.Replica
