import SixBirdsBH.Replica.SynchronizedReplicaSpin
import SixBirdsBH.Replica.PhysicalReplicaPolynomial
import Mathlib.Data.Fintype.CardEmbedding

/-! The positional Wick comparison for the joint signed spin source. -/
noncomputable section
open Matrix Finset MeasureTheory ProbabilityTheory SixBirdsBH.Evaporation Filter
open scoped BigOperators Matrix NNReal Topology

namespace SixBirdsBH.Replica

abbrev SynchronizedPairing (k : ℕ) :=
  {p // p ∈ replicaPairings (List.finRange k)}

def synchronizedPairAt {k : ℕ} (p : SynchronizedPairing k) (j : Fin k) : Fin p.val.length :=
  ((replicaPairingEndpoints p.val p.property).symm j).1

def synchronizedPairColour {k c : ℕ} (p : SynchronizedPairing k) (colours : Fin k → Fin c)
    (i : Fin p.val.length) : Fin c :=
  colours (replicaPairingEndpoints p.val p.property (i,false))

def synchronizedPairMatches {k c : ℕ} (p : SynchronizedPairing k) (colours : Fin k → Fin c) : Prop :=
  ∀ j, synchronizedPairColour p colours (synchronizedPairAt p j) = colours j

instance {k c : ℕ} (p : SynchronizedPairing k) (C : Fin k → Fin c) :
    Decidable (synchronizedPairMatches p C) := by
  unfold synchronizedPairMatches
  infer_instance

theorem synchronized_pair_at_endpoint {k : ℕ} (p : SynchronizedPairing k)
    (i : Fin p.val.length) (b : Bool) :
    synchronizedPairAt p (replicaPairingEndpoints p.val p.property (i,b)) = i := by
  simp [synchronizedPairAt]

theorem synchronized_pair_matches_iff {k c : ℕ} (p : SynchronizedPairing k) (C : Fin k → Fin c) :
    synchronizedPairMatches p C ↔ ∀ i : Fin p.val.length,
      C (p.val.get i).1 = C (p.val.get i).2 := by
  constructor
  · intro hm i
    have h := hm (replicaPairingEndpoints p.val p.property (i,true))
    rw [synchronized_pair_at_endpoint] at h
    simpa [synchronizedPairColour,replica_pairing_endpoints_false,replica_pairing_endpoints_true] using h
  · intro hm j
    let e := replicaPairingEndpoints p.val p.property
    cases hpair : e.symm j with
    | mk i b =>
      have h : e (i,b) = j := by rw [← hpair,Equiv.apply_symm_apply]
      change (replicaPairingEndpoints p.val p.property) (i,b) = j at h
      rw [← h, synchronized_pair_at_endpoint]
      cases b
      · rfl
      · simpa [synchronizedPairColour,e,replica_pairing_endpoints_false,replica_pairing_endpoints_true]
          using hm i

def synchronizedMixedMoment {k c : ℕ} (Q : Fin c → Fin c → ℝ) (C : Fin k → Fin c) : ℝ :=
  ((replicaPairings (List.finRange k)).attach.map fun p =>
    if synchronizedPairMatches p C then
      ∏ e ∈ synchronizedCrossings (List.ofFn (synchronizedPairAt p)),
        Q (synchronizedPairColour p C e.1) (synchronizedPairColour p C e.2)
    else 0).sum

private def synchronizedSpinColour {c n : ℕ} (w : Fin (c*n)) : Fin c :=
  (finProdFinEquiv.symm w).1

def synchronizedSpinWeights {c n : ℕ} (Q : Fin c → Fin c → ℝ)
    (s : Fin (c*n) × Fin (c*n) → Bool) : ℝ :=
  ∏ p, synchronizedSignWeight (Q (synchronizedSpinColour p.1) (synchronizedSpinColour p.2)) (s p)

def synchronizedSpinNormalizedTrace {c n : ℕ} (Q : Fin c → Fin c → ℝ)
    (l : List (Fin (c*n))) : ℝ :=
  ∑ s : Fin (c*n) × Fin (c*n) → Bool, synchronizedSpinWeights Q s *
    (synchronizedSpinWord (fun i j => s (i,j)) l).trace.re /
      (Fintype.card (Basis (Fin (c*n))) : ℝ)

def synchronizedSpinPairAllocation {k c n : ℕ} (p : SynchronizedPairing k) (C : Fin k → Fin c)
    (a : Fin p.val.length → Fin n) (i : Fin p.val.length) : Fin (c*n) :=
  finProdFinEquiv (synchronizedPairColour p C i,a i)

theorem synchronized_count_ofFn {α : Type*} [DecidableEq α] {k : ℕ} (f : Fin k → α) (a : α) :
    (List.ofFn f).count a = ∑ j : Fin k, if f j = a then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.count_cons,Fin.sum_univ_succ,ih]
    simp only [beq_iff_eq]
    omega

theorem synchronized_pair_matched_even {k c : ℕ} (p : SynchronizedPairing k)
    (C : Fin k → Fin c) (h : synchronizedPairMatches p C) (a : Fin c) :
    Even ((List.ofFn C).count a) := by
  let e := replicaPairingEndpoints p.val p.property
  have hc : ∀ i, C (e (i,true)) = C (e (i,false)) := by
    intro i
    simpa [e,replica_pairing_endpoints_false,replica_pairing_endpoints_true] using
      ((synchronized_pair_matches_iff p C).mp h i).symm
  rw [synchronized_count_ofFn, ← e.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool,hc]
  rw [Finset.sum_add_distrib]
  exact ⟨_,rfl⟩

/-- Each paired label occurs exactly twice before the spin relabelling. -/
theorem synchronized_pair_label_count {k : ℕ} (p : SynchronizedPairing k) (i : Fin p.val.length) :
    (List.ofFn (synchronizedPairAt p)).count i = 2 := by
  rw [synchronized_count_ofFn]
  rw [← (replicaPairingEndpoints p.val p.property).sum_comp]
  simp only [synchronized_pair_at_endpoint,Fintype.sum_prod_type, Fintype.sum_bool]
  simp [Finset.sum_add_distrib]

/-- Every distinct allocation already has the desired mixed-colour
moment, with the original pairing endpoints. -/
theorem synchronized_spin_good_allocation {k c n : ℕ} (p : SynchronizedPairing k)
    (Q : Fin c → Fin c → ℝ) (hQ : ∀ a b, Q a b = Q b a) (C : Fin k → Fin c)
    (a : Fin p.val.length → Fin n) (ha : Function.Injective a) :
    synchronizedSpinNormalizedTrace Q
      (List.ofFn (synchronizedSpinPairAllocation p C a ∘ synchronizedPairAt p)) =
        ∏ e ∈ synchronizedCrossings (List.ofFn (synchronizedPairAt p)),
          Q (synchronizedPairColour p C e.1) (synchronizedPairColour p C e.2) := by
  let f := synchronizedSpinPairAllocation p C a
  have hf : Function.Injective f := by
    intro i j h
    exact ha (congrArg Prod.snd (finProdFinEquiv.injective h))
  have hcount (i : Fin (c*n)) : ((List.ofFn (synchronizedPairAt p)).map f).count i = 0 ∨
      ((List.ofFn (synchronizedPairAt p)).map f).count i = 2 := by
    by_cases hm : i ∈ (List.ofFn (synchronizedPairAt p)).map f
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
      exact Or.inr ((List.count_map_of_injective _ f hf j).trans (synchronized_pair_label_count p j))
    · exact Or.inl (List.count_eq_zero_of_not_mem hm)
  rw [← List.map_ofFn]
  unfold synchronizedSpinNormalizedTrace synchronizedSpinWeights
  rw [synchronized_spin_paired_trace_expectation _ _ hcount]
  simpa [f,synchronizedSpinPairAllocation,synchronizedSpinColour] using
    synchronized_crossing_product_map f hf (List.ofFn (synchronizedPairAt p)) (fun i j =>
      Q (synchronizedSpinColour i) (synchronizedSpinColour j)) (fun i j => hQ _ _)

def synchronizedSpinMonomial {c n : ℕ} (s : Fin (c*n) × Fin (c*n) → Bool)
    (a : Fin c) (w : Fin (c*n)) : Matrix (Basis (Fin (c*n))) (Basis (Fin (c*n))) ℂ :=
  if synchronizedSpinColour w = a then synchronizedSpinMatrix (fun i j => s (i,j)) w else 0

/-- Every field uses the same Gaussian draw and the same sign carrier.
Only the selected colour contributes to each field. -/
def synchronizedSpinField {c n : ℕ} (s : Fin (c*n) × Fin (c*n) → Bool)
    (g : Fin (c*n) → ℝ) (a : Fin c) : Matrix (Basis (Fin (c*n))) (Basis (Fin (c*n))) ℂ :=
  ∑ w, g w • synchronizedSpinMonomial s a w

def synchronizedSpinGaussian {c n : ℕ} : Measure (Fin (c*n) → ℝ) :=
  Measure.pi (fun _ => gaussianReal 0 ((n : ℝ≥0)⁻¹))

def synchronizedSpinGaussianMoment {k c n : ℕ} (Q : Fin c → Fin c → ℝ) (C : Fin k → Fin c) : ℝ :=
  ∑ s : Fin (c*n) × Fin (c*n) → Bool, synchronizedSpinWeights Q s *
    (∫ g, (orderedFactors (fun j => synchronizedSpinField s g (C j))).trace
      ∂(synchronizedSpinGaussian (c := c) (n := n))).re /
        (Fintype.card (Basis (Fin (c*n))) : ℝ)

private theorem synchronized_spin_allocation_trace {k c n : ℕ} (p : SynchronizedPairing k)
    (C : Fin k → Fin c) (s : Fin (c*n) × Fin (c*n) → Bool) (a : Fin p.val.length → Fin (c*n)) :
    (orderedFactors (fun j => synchronizedSpinMonomial s (C j) (a (synchronizedPairAt p j)))).trace =
      if ∀ j, synchronizedSpinColour (a (synchronizedPairAt p j)) = C j then
        (synchronizedSpinWord (fun i j => s (i,j)) (List.ofFn (a ∘ synchronizedPairAt p))).trace else 0 := by
  classical
  split_ifs with h
  · simp [orderedFactors,synchronizedSpinMonomial,h,synchronizedSpinWord,List.map_ofFn,Function.comp_def]
  · push_neg at h
    obtain ⟨j,hj⟩ := h
    have hzero : (0 : Matrix (Basis (Fin (c*n))) (Basis (Fin (c*n))) ℂ) ∈ List.ofFn
        (fun j => synchronizedSpinMonomial s (C j) (a (synchronizedPairAt p j))) :=
      List.mem_ofFn.mpr ⟨j,by simp [synchronizedSpinMonomial,hj]⟩
    rw [orderedFactors,List.prod_eq_zero hzero,Matrix.trace_zero]

private theorem synchronized_spin_allocation_colours {k c n : ℕ} (p : SynchronizedPairing k)
    (C : Fin k → Fin c) (a : Fin p.val.length → Fin (c*n)) :
    (∀ j, synchronizedSpinColour (a (synchronizedPairAt p j)) = C j) ↔
      synchronizedPairMatches p C ∧ ∀ i, synchronizedSpinColour (a i) = synchronizedPairColour p C i := by
  constructor
  · intro hm
    have hc (i : Fin p.val.length) :
        synchronizedSpinColour (a i) = synchronizedPairColour p C i := by
      simpa only [synchronized_pair_at_endpoint,synchronizedPairColour] using
        hm (replicaPairingEndpoints p.val p.property (i,false))
    exact ⟨fun j => (hc _).symm.trans (hm j),hc⟩
  · rintro ⟨hm,hc⟩ j
    exact (hc _).trans (hm j)

private theorem synchronized_spin_pair_sum {k c n : ℕ} (p : SynchronizedPairing k)
    (C : Fin k → Fin c) (s : Fin (c*n) × Fin (c*n) → Bool) :
    (∑ a : Fin p.val.length → Fin (c*n),
      (orderedFactors (fun j => synchronizedSpinMonomial s (C j) (a (synchronizedPairAt p j)))).trace) =
      if synchronizedPairMatches p C then
        ∑ a : Fin p.val.length → Fin n, (synchronizedSpinWord (fun i j => s (i,j))
          (List.ofFn (synchronizedSpinPairAllocation p C a ∘ synchronizedPairAt p))).trace
      else 0 := by
  classical
  simp_rw [synchronized_spin_allocation_trace,synchronized_spin_allocation_colours]
  by_cases hm : synchronizedPairMatches p C
  · simp only [hm,true_and,if_true]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (synchronizedSpinPairAllocation p C)
      (fun a i => (finProdFinEquiv.symm (a i)).2) ?_ ?_ ?_ ?_ ?_ |>.symm
    · intro a _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun i => ?_⟩
      exact congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (synchronizedPairColour p C i,a i))
    · simp
    · intro a _
      funext i
      simp [synchronizedSpinPairAllocation]
    · intro a ha
      have h := (Finset.mem_filter.mp ha).2
      funext i
      apply finProdFinEquiv.symm.injective
      simpa [synchronizedSpinPairAllocation,synchronizedSpinColour] using
        (Prod.ext (h i).symm rfl :
          (synchronizedPairColour p C i,(finProdFinEquiv.symm (a i)).2) = finProdFinEquiv.symm (a i))
    · intro a _
      rfl
  · simp [hm]

private theorem synchronized_weight_sum_list {I : Type*} [Fintype I] (w : I → ℝ)
    {X : Type*} (T : I → X → ℂ) (l : List X) :
    (∑ e : I, w e * ((l.map (T e)).sum).re) =
      (l.map (fun p => ∑ e : I, w e * (T e p).re)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Complex.add_re,mul_add,Finset.sum_add_distrib,ih]

/-- The finite normalized source moment as a sum over all actual
positional pairings, including every repeated-label allocation. -/
theorem synchronized_spin_gaussian_wick {k c n : ℕ} (Q : Fin c → Fin c → ℝ) (C : Fin k → Fin c) :
    synchronizedSpinGaussianMoment (n := n) Q C =
      ((replicaPairings (List.finRange k)).attach.map fun p =>
        if synchronizedPairMatches p C then
          ((n : ℝ)⁻¹)^p.val.length *
            ∑ a : Fin p.val.length → Fin n, synchronizedSpinNormalizedTrace Q
              (List.ofFn (synchronizedSpinPairAllocation p C a ∘ synchronizedPairAt p))
        else 0).sum := by
  classical
  have hw (s : Fin (c*n) × Fin (c*n) → Bool) :
      (∫ g, (orderedFactors (fun j => synchronizedSpinField s g (C j))).trace
        ∂(synchronizedSpinGaussian (c := c) (n := n))) =
        ((replicaPairings (List.finRange k)).attach.map fun p =>
          ((n : ℂ)⁻¹)^p.val.length *
            if synchronizedPairMatches p C then
              ∑ a : Fin p.val.length → Fin n, (synchronizedSpinWord (fun i j => s (i,j))
                (List.ofFn (synchronizedSpinPairAllocation p C a ∘ synchronizedPairAt p))).trace
            else 0).sum := by
    unfold synchronizedSpinField synchronizedSpinGaussian
    rw [gaussian_matrix_wick]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [NNReal.coe_inv, NNReal.coe_natCast, Complex.ofReal_inv, Complex.ofReal_natCast,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.mul_sum]
    congr 1
    exact synchronized_spin_pair_sum p C s
  unfold synchronizedSpinGaussianMoment
  simp_rw [hw,div_eq_mul_inv]
  rw [← Finset.sum_mul, synchronized_weight_sum_list, ← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro p _
  split_ifs with h
  · unfold synchronizedSpinNormalizedTrace
    let b := ((n : ℝ)⁻¹)^p.val.length
    let D : ℝ := Fintype.card (Basis (Fin (c*n)))
    let T (s : Fin (c*n) × Fin (c*n) → Bool) (a : Fin p.val.length → Fin n) :=
      (synchronizedSpinWord (fun i j => s (i,j))
        (List.ofFn (synchronizedSpinPairAllocation p C a ∘ synchronizedPairAt p))).trace
    have hr (z : ℂ) : (((n : ℂ)⁻¹)^p.val.length * z).re = b*z.re := by
      have hb : ((n : ℂ)⁻¹)^p.val.length = Complex.ofReal b := by simp [b]
      rw [hb,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change (∑ s, synchronizedSpinWeights Q s * (((n : ℂ)⁻¹)^p.val.length * ∑ a, T s a).re) * D⁻¹ =
      b * ∑ a, ∑ s, synchronizedSpinWeights Q s * (T s a).re / D
    simp only [hr,Complex.re_sum]
    rw [Finset.sum_comm (f := fun a s => synchronizedSpinWeights Q s * (T s a).re / D),
      Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.sum_div, ← Finset.mul_sum]
    ring
  · simp

theorem synchronized_spin_weights_sum {c n : ℕ} (Q : Fin c → Fin c → ℝ) :
    (∑ s : Fin (c*n) × Fin (c*n) → Bool, synchronizedSpinWeights Q s) = 1 := by
  simpa [synchronizedSpinWeights] using
    synchronized_sign_product_expectation (I := Fin (c*n) × Fin (c*n))
      (fun p => Q (synchronizedSpinColour p.1) (synchronizedSpinColour p.2)) ∅

theorem synchronized_spin_normalized_bound {c n : ℕ} (Q : Fin c → Fin c → ℝ)
    (hQ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1) (l : List (Fin (c*n))) :
    |synchronizedSpinNormalizedTrace Q l| ≤ 1 := by
  classical
  let w (s : Fin (c*n) × Fin (c*n) → Bool) := synchronizedSpinWeights Q s
  let D : ℝ := Fintype.card (Basis (Fin (c*n)))
  have hD : 0 < D := by
    letI : Nonempty (Basis (Fin (c*n))) := ⟨fun _ => 0⟩
    change 0 < (Fintype.card (Basis (Fin (c*n))) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Basis (Fin (c*n))))
  have hw (s) : 0 ≤ w s := Finset.prod_nonneg fun p _ =>
    synchronized_sign_weight_nonneg _ ⟨by linarith [(hQ (synchronizedSpinColour p.1)
      (synchronizedSpinColour p.2)).1],(hQ _ _).2⟩ (s p)
  let R (s : Fin (c*n) × Fin (c*n) → Bool) :=
    (synchronizedSpinWord (fun i j => s (i,j)) l).trace.re
  change |∑ s, w s * R s / D| ≤ 1
  calc
    _ ≤ ∑ s, |w s * R s / D| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, w s := by
      apply Finset.sum_le_sum
      intro s _
      rw [abs_div,abs_mul,abs_of_nonneg (hw s),abs_of_pos hD]
      apply (div_le_iff₀ hD).2
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
        (synchronized_spin_trace_bound _ l)) (hw s)
    _ = 1 := synchronized_spin_weights_sum Q

private theorem synchronized_injective_card (d n : ℕ) :
    (Finset.univ.filter fun a : Fin d → Fin n => Function.Injective a).card = n.descFactorial d := by
  classical
  let e : {a : Fin d → Fin n // Function.Injective a} ≃ (Fin d ↪ Fin n) :=
    ⟨fun a => ⟨a.val,a.property⟩,fun a => ⟨a,a.injective⟩,fun _ => rfl,fun _ => rfl⟩
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_embedding_eq]
  simp

theorem tendsto_normalized_descFactorial (d : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)^d * (n.descFactorial d : ℝ)) atTop (𝓝 1) := by
  have hInv : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hF (i : ℕ) : Tendsto (fun n : ℕ => 1-(i : ℝ)*(n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hInv.const_mul (i : ℝ))
  have hp := tendsto_finset_prod (Finset.range d) (fun i _ => hF i)
  simp only [Finset.prod_const_one] at hp
  apply hp.congr'
  filter_upwards [eventually_ge_atTop (max d 1)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hv : ((n : ℝ)⁻¹)^d = ∏ _i ∈ Finset.range d, (n : ℝ)⁻¹ := by simp
  rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod,hv, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Nat.cast_sub (by have hi' := Finset.mem_range.mp hi; omega)]
  field_simp [hn0]

private theorem synchronized_spin_pair_error {k c n : ℕ} (p : SynchronizedPairing k)
    (Q : Fin c → Fin c → ℝ) (hQ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ i j, Q i j = Q j i) (C : Fin k → Fin c) (hn : 0 < n) :
    let d := p.val.length
    let B := ∏ e ∈ synchronizedCrossings (List.ofFn (synchronizedPairAt p)),
      Q (synchronizedPairColour p C e.1) (synchronizedPairColour p C e.2)
    |((n : ℝ)⁻¹)^d * (∑ a : Fin d → Fin n, synchronizedSpinNormalizedTrace Q
        (List.ofFn (synchronizedSpinPairAllocation p C a ∘ synchronizedPairAt p))) - B| ≤
      2*(1-((n : ℝ)⁻¹)^d*(n.descFactorial d : ℝ)) := by
  classical
  let d := p.val.length
  let B := ∏ e ∈ synchronizedCrossings (List.ofFn (synchronizedPairAt p)),
    Q (synchronizedPairColour p C e.1) (synchronizedPairColour p C e.2)
  let T (a : Fin d → Fin n) := synchronizedSpinNormalizedTrace Q
    (List.ofFn (synchronizedSpinPairAllocation p C a ∘ synchronizedPairAt p))
  let v := ((n : ℝ)⁻¹)^d
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnv : v * (n : ℝ)^d = 1 := by
    dsimp [v]
    rw [← mul_pow, inv_mul_cancel₀ hn0, one_pow]
  have hB : |B| ≤ 1 := by
    have hnonneg : 0 ≤ B := Finset.prod_nonneg (fun _ _ => (hQ _ _).1)
    rw [abs_of_nonneg hnonneg]
    exact Finset.prod_le_one (fun _ _ => (hQ _ _).1) (fun _ _ => (hQ _ _).2)
  have hcard : ((univ.filter fun a : Fin d → Fin n => ¬Function.Injective a).card : ℝ) =
      (n : ℝ)^d - (n.descFactorial d : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin d → Fin n)))
      Function.Injective
    rw [synchronized_injective_card] at h
    have hcast := congrArg (fun m : ℕ => (m : ℝ)) h
    push_cast at hcast
    simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at hcast
    linarith
  have he : v * (∑ a : Fin d → Fin n, (T a - B)) = v*(∑ a : Fin d → Fin n, T a)-B := by
    simp only [Finset.sum_sub_distrib,mul_sub,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,← mul_assoc,hnv,one_mul]
  change |v*(∑ a : Fin d → Fin n, T a)-B| ≤ 2*(1-v*(n.descFactorial d : ℝ))
  rw [← he,abs_mul,abs_of_nonneg hv]
  calc
    _ ≤ v*(∑ a : Fin d → Fin n, |T a-B|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hv
    _ ≤ v*(∑ a : Fin d → Fin n, if ¬Function.Injective a then 2 else 0) := by
      apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hv
      intro a _
      by_cases ha : Function.Injective a
      · simp [ha,show T a = B from synchronized_spin_good_allocation p Q hs C a ha]
      · simp only [ha,not_false_eq_true,if_true]
        have ht : |T a| ≤ 1 := synchronized_spin_normalized_bound Q hQ _
        calc
          _ ≤ |T a| + |B| := abs_sub _ _
          _ ≤ 2 := by linarith
    _ = _ := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,hcard]
      nlinarith

/-- Fixed-word convergence of the full synchronized positive spin
source to the identical-colour Wick law, including all crossings. -/
theorem synchronized_spin_word_tendsto {k c : ℕ} (Q : Fin c → Fin c → ℝ)
    (hQ : ∀ i j, Q i j ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i j, Q i j = Q j i) (C : Fin k → Fin c) :
    Tendsto (fun n : ℕ => synchronizedSpinGaussianMoment (n := n) Q C) atTop
      (𝓝 (synchronizedMixedMoment Q C)) := by
  classical
  let T (n : ℕ) (p : SynchronizedPairing k) :=
    if synchronizedPairMatches p C then
      ((n : ℝ)⁻¹)^p.val.length *
        ∑ a : Fin p.val.length → Fin n, synchronizedSpinNormalizedTrace Q
          (List.ofFn (synchronizedSpinPairAllocation p C a ∘ synchronizedPairAt p))
    else 0
  let B (p : SynchronizedPairing k) :=
    if synchronizedPairMatches p C then
      ∏ e ∈ synchronizedCrossings (List.ofFn (synchronizedPairAt p)),
        Q (synchronizedPairColour p C e.1) (synchronizedPairColour p C e.2)
    else 0
  have h (p : SynchronizedPairing k) : Tendsto (T · p) atTop (𝓝 (B p)) := by
    by_cases hm : synchronizedPairMatches p C
    · apply tendsto_iff_norm_sub_tendsto_zero.mpr
      have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_normalized_descFactorial p.val.length)).const_mul 2
      simp only [sub_self,mul_zero] at hlim
      apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      simpa [T,B,hm,Real.norm_eq_abs] using synchronized_spin_pair_error p Q hQ hs C hn
    · simp [T,B,hm]
  have hsum (l : List (SynchronizedPairing k)) :
      Tendsto (fun n : ℕ => (l.map (T n)).sum) atTop (𝓝 (l.map B).sum) := by
    induction l with
    | nil => simp
    | cons p l ih => simpa using (h p).add ih
  simpa only [synchronized_spin_gaussian_wick,synchronizedMixedMoment,T,B] using
    hsum (replicaPairings (List.finRange k)).attach

#print axioms synchronized_pair_matches_iff
#print axioms synchronized_pair_label_count
#print axioms synchronized_spin_good_allocation
#print axioms synchronized_spin_gaussian_wick
#print axioms synchronized_spin_weights_sum
#print axioms synchronized_spin_normalized_bound
#print axioms synchronized_spin_word_tendsto

end SixBirdsBH.Replica
