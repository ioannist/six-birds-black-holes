import SixBirdsBH.Replica.PhysicalReplicaExponential

/-! One ordered slot admits all three original source banks. The
coefficient of a slot is charged once in the exponential series. -/
noncomputable section
open Matrix Finset MeasureTheory ProbabilityTheory SixBirdsBH.Evaporation
open scoped BigOperators NNReal

namespace SixBirdsBH.Replica

def physicalSYKSlotWord {n m r k : ℕ} (a b : Fin k → Fin r) (J Jhat : ℝ)
    (g : physicalSYKLabels n m → ℝ) :
    Matrix (Fin r → PhysicalSYKBasis n m) (Fin r → PhysicalSYKBasis n m) ℂ :=
  orderedFactors (fun j => ∑ w : physicalSYKLabels n m,
    physicalSYKCoefficients J Jhat g w • physicalSYKPlacedOperator (a j,b j,w))

private def slottedTrace {n m r k : ℕ} (a b : Fin k → Fin r)
    (p : List (Fin k × Fin k)) (hp : p ∈ replicaPairings (List.finRange k))
    (w : Fin p.length → physicalSYKLabels n m) : ℂ :=
  (orderedFactors (fun j =>
    physicalSYKPlacedOperator (a j,b j,w ((replicaPairingEndpoints p hp).symm j).1))).trace

private def slottedCovarianceTrace {n m r k : ℕ} (a b : Fin k → Fin r)
    (p : List (Fin k × Fin k)) (w : Fin p.length → physicalSYKLabels n m) : ℂ := by
  classical
  exact if ∀ i : Fin p.length, physicalPlacementColour (a (p.get i).1,b (p.get i).1,w i) =
      physicalPlacementColour (a (p.get i).2,b (p.get i).2,w i) then
    (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ) else 0

private theorem slotted_trace_good {n m r k : ℕ} (a b : Fin k → Fin r)
    (p : List (Fin k × Fin k)) (hp : p ∈ replicaPairings (List.finRange k))
    (w : Fin p.length → physicalSYKLabels n m)
    (hw : ∀ i j, i ≠ j → physicalSYKSupportsDisjoint (w i) (w j)) :
    slottedTrace a b p hp w = slottedCovarianceTrace a b p w := by
  classical
  let e := replicaPairingEndpoints p hp
  let P (j : Fin k) : PhysicalSYKPlacement n m r := (a j,b j,w (e.symm j).1)
  let Q (i : Fin p.length) : PhysicalSYKPlacement n m r × PhysicalSYKPlacement n m r :=
    ((a (p.get i).1,b (p.get i).1,w i),(a (p.get i).2,b (p.get i).2,w i))
  have hl (i : Fin p.length) : P (p.get i).1 = (Q i).1 := by
    change P (e (i,false)) = _
    simp only [P, e.symm_apply_apply]
    rfl
  have hr (i : Fin p.length) : P (p.get i).2 = (Q i).2 := by
    change P (e (i,true)) = _
    simp only [P, e.symm_apply_apply]
    rfl
  have hperm := (replica_pairing_perm _ _ hp).symm.map P
  rw [← List.ofFn_eq_map, List.map_flatMap] at hperm
  have hmap : List.ofFn Q = p.map (fun q => (P q.1,P q.2)) := by
    rw [← List.ofFn_getElem_eq_map]
    apply congrArg List.ofFn
    funext i
    exact Prod.ext (hl i).symm (hr i).symm
  have hQ : (List.ofFn P).Perm ((List.ofFn Q).flatMap (fun x => [x.1,x.2])) := by
    rw [hmap, List.flatMap_map]
    simpa only [List.map_cons, List.map_nil, Function.comp_apply] using hperm
  have hterm : slottedTrace a b p hp w = (physicalColourWord ((List.ofFn P).map physicalSYKPlacementFactor)).trace := by
    unfold slottedTrace orderedFactors physicalColourWord
    rw [List.map_map, List.map_ofFn]
    rfl
  rw [hterm]
  unfold slottedCovarianceTrace
  change _ = if ∀ i, physicalPlacementColour (Q i).1 = physicalPlacementColour (Q i).2 then _ else _
  split
  · rename_i h
    exact physical_syk_disjoint_matched_trace Q _ hQ (fun _ => rfl) hw h
  · rename_i h
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact physical_syk_disjoint_mismatch_trace Q _ hQ (fun _ => rfl) hw i hi

private theorem slotted_trace_norm {n m r k : ℕ} (a b : Fin k → Fin r)
    (p : List (Fin k × Fin k)) (hp : p ∈ replicaPairings (List.finRange k))
    (w : Fin p.length → physicalSYKLabels n m) :
    ‖slottedTrace a b p hp w‖ ≤ (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ) := by
  let e := replicaPairingEndpoints p hp
  let P (j : Fin k) : PhysicalSYKPlacement n m r := (a j,b j,w (e.symm j).1)
  let cols (j : Fin k) := physicalPlacementColour (P j)
  let label (j : Fin k) := w (e.symm j).1
  have h (j : Fin k) : physicalSYKColourMonomial (cols j) (label j) = physicalSYKPlacedOperator (P j) := by
    change physicalSYKColourMonomial (physicalPlacementColour (a j,b j,label j)) (label j) =
      physicalSYKPlacedOperator (a j,b j,label j)
    rcases label j with u | u | ⟨u,v⟩
    · exact physical_colour_left_independent_of_complement_slot (B := Basis (Fin m))
        (a j) (a j) (b j) (majoranaSupportMatrix u)
    · exact physical_colour_right_independent_of_observed_slot (A := Basis (Fin n))
        (b j) (a j) (b j) (majoranaSupportMatrix u)
    · rfl
  simpa only [h, cols, label, P, e, slottedTrace] using physical_syk_coloured_trace_norm_bound cols label

def physicalSYKSlotGaussianTrace {n m r k : ℕ} (a b : Fin k → Fin r) (J Jhat : ℝ) : ℂ :=
  ((replicaPairings (List.finRange k)).attach.map (fun p =>
    ∑ w : Fin p.val.length → physicalSYKLabels n m,
      (∏ i, (physicalSYKNonnegativeVariance J Jhat (w i) : ℂ)) *
        slottedCovarianceTrace a b p.val w)).sum

set_option maxHeartbeats 1000000 in
/-- The mean comparison on whole slots, with all source labels active
before the physical cut. There is one overlap budget per Wick pair. -/
theorem physical_syk_slot_mean_error {n m r d : ℕ} (hn : 0 < n) (hm : 0 < m)
    (a b : Fin (2*d) → Fin r) (J Jhat : ℝ) :
    let V := ∑ w : physicalSYKLabels n m, physicalSYKVariance J Jhat w
    ‖(∫ g, (physicalSYKSlotWord a b J Jhat g).trace ∂physicalSYKDraw n m) -
        physicalSYKSlotGaussianTrace (n := n) (m := m) a b J Jhat‖ ≤
      ((2*d-1).doubleFactorial : ℝ) * (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ) *
        (d : ℝ)^2 * (64 / ((2 * min n m : ℕ) : ℝ)) * V^d := by
  classical
  let D := (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ)
  let V := ∑ w : physicalSYKLabels n m, physicalSYKVariance J Jhat w
  let price := 32 / ((2 * min n m : ℕ) : ℝ)
  unfold physicalSYKSlotWord physicalSYKSlotGaussianTrace
  rw [physical_syk_gaussian_matrix_wick]
  have hl := replica_pairing_count d (List.finRange (2*d)) (by simp)
  have hb (p : List (Fin (2*d) × Fin (2*d))) (hp : p ∈ replicaPairings (List.finRange (2*d))) :
      let Z (w : Fin p.length → physicalSYKLabels n m) :=
        ∏ i, (physicalSYKNonnegativeVariance J Jhat (w i) : ℂ)
      ‖(∑ w, Z w * slottedTrace a b p hp w) - ∑ w, Z w * slottedCovarianceTrace a b p w‖ ≤
        2*D*(d : ℝ)^2*price*V^d := by
    dsimp only
    let F (w : Fin p.length → physicalSYKLabels n m) := slottedTrace a b p hp w
    let G (w : Fin p.length → physicalSYKLabels n m) := slottedCovarianceTrace a b p w
    have hnG (w : Fin p.length → physicalSYKLabels n m) : ‖G w‖ ≤ D := by
      unfold G slottedCovarianceTrace
      split
      · exact le_of_eq (Complex.norm_natCast _)
      · rw [norm_zero]; dsimp [D]; positivity
    have h := physical_syk_weighted_allocation_comparison hn hm J Jhat D (by dsimp [D]; positivity) F G
      (slotted_trace_norm a b p hp) hnG (slotted_trace_good a b p hp)
    exact h.trans_eq (by rw [replica_pairing_size p hp rfl])
  refine (list_norm_sum_map_sub_le _ _ _ _ (fun p _ => hb p.val p.property)).trans_eq ?_
  rw [List.length_attach, hl]
  dsimp only [D, V, price]
  ring

def physicalSYKSlotCovariance (n m : ℕ) {r : ℕ} (J Jhat : ℝ)
    (a b c d : Fin r) : ℝ≥0 := by
  classical
  exact ∑ w : physicalSYKLabels n m,
    if physicalPlacementColour (a,b,w) = physicalPlacementColour (c,d,w) then
      physicalSYKNonnegativeVariance J Jhat w else 0

theorem physical_syk_slot_gaussian_covariance_trace {n m r k : ℕ} (a b : Fin k → Fin r) (J Jhat : ℝ) :
    physicalSYKSlotGaussianTrace (n := n) (m := m) a b J Jhat =
      (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ) *
        ((replicaPairings (List.finRange k)).map (fun p =>
          ∏ i : Fin p.length,
            (physicalSYKSlotCovariance n m J Jhat (a (p.get i).1) (b (p.get i).1)
              (a (p.get i).2) (b (p.get i).2) : ℂ))).sum := by
  classical
  let D := (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ)
  let C (p : List (Fin k × Fin k)) := ∏ i : Fin p.length,
    (physicalSYKSlotCovariance n m J Jhat (a (p.get i).1) (b (p.get i).1) (a (p.get i).2) (b (p.get i).2) : ℂ)
  rw [physicalSYKSlotGaussianTrace, ← List.sum_map_mul_left]
  change _ = ((replicaPairings (List.finRange k)).map (fun p => D * C p)).sum
  rw [← List.attach_map_val (l := replicaPairings (List.finRange k)) (f := fun p => D * C p)]
  congr 1
  apply List.map_congr_left
  intro p _
  let S (i : Fin p.val.length) (w : physicalSYKLabels n m) :=
    physicalPlacementColour (a (p.val.get i).1,b (p.val.get i).1,w) =
      physicalPlacementColour (a (p.val.get i).2,b (p.val.get i).2,w)
  let g (i : Fin p.val.length) (w : physicalSYKLabels n m) : ℂ :=
    if S i w then (physicalSYKNonnegativeVariance J Jhat w : ℂ) else 0
  have hg (i : Fin p.val.length) : ∑ w, g i w =
      (physicalSYKSlotCovariance n m J Jhat (a (p.val.get i).1) (b (p.val.get i).1)
        (a (p.val.get i).2) (b (p.val.get i).2) : ℂ) := by
    unfold physicalSYKSlotCovariance
    push_cast
    apply Finset.sum_congr rfl
    intro w _
    change (if S i w then (physicalSYKNonnegativeVariance J Jhat w : ℂ) else 0) =
      ((if S i w then physicalSYKNonnegativeVariance J Jhat w else 0 : ℝ≥0) : ℂ)
    split <;> simp_all only [if_true, if_false, NNReal.coe_zero, Complex.ofReal_zero]
  have hpair (w : Fin p.val.length → physicalSYKLabels n m) :
      (∏ i, (physicalSYKNonnegativeVariance J Jhat (w i) : ℂ)) *
        slottedCovarianceTrace a b p.val w = D * ∏ i, g i (w i) := by
    unfold slottedCovarianceTrace
    change _ * (if ∀ i, S i (w i) then D else 0) = _
    by_cases h : ∀ i, S i (w i)
    · rw [if_pos h, mul_comm]
      simp only [g, if_pos (h _)]
    · rw [if_neg h, mul_zero]
      push_neg at h
      obtain ⟨i,hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (show g i (w i) = 0 by exact if_neg hi), mul_zero]
  simp_rw [hpair]
  rw [← Finset.mul_sum, ← Fintype.prod_sum]
  simp only [hg, C]

theorem physical_syk_slot_squared_fluctuation {n m r d : ℕ} (J Jhat Q : ℝ) (hQ : 0 ≤ Q)
    (hvariance : ∀ i : physicalSYKLabels n m, physicalSYKVariance J Jhat i ≤ Q)
    (a b : Fin (d+1) → Fin r) :
    let μ := physicalSYKDraw n m
    let V := ∑ w : physicalSYKLabels n m, physicalSYKVariance J Jhat w
    let M (g : physicalSYKLabels n m → ℝ) := (physicalSYKSlotWord a b J Jhat g).trace
    (∫ g, ‖M g - ∫ g', M g' ∂μ‖^2 ∂μ) ≤
      ((d+1 : ℕ) : ℝ)^2 * Q * (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℝ)^2 *
        ((2*d-1).doubleFactorial : ℝ) * V^d :=
  physical_syk_placement_word_squared_fluctuation J Jhat Q hQ hvariance (fun i => .inr (a i,b i))

def physicalSYKFirstBankVariance (n m : ℕ) (J Jhat : ℝ) : ℝ≥0 :=
  ∑ w : MajoranaSupport n 4, physicalSYKNonnegativeVariance (n := n) (m := m) J Jhat (.inl w)

def physicalSYKSecondBankVariance (n m : ℕ) (J Jhat : ℝ) : ℝ≥0 :=
  ∑ w : MajoranaSupport m 4, physicalSYKNonnegativeVariance (n := n) (m := m) J Jhat (.inr (.inl w))

def physicalSYKCouplingBankVariance (n m : ℕ) (J Jhat : ℝ) : ℝ≥0 :=
  ∑ w : MajoranaSupport n 2 × MajoranaSupport m 2,
    physicalSYKNonnegativeVariance (n := n) (m := m) J Jhat (.inr (.inr w))

theorem physical_syk_slot_covariance_three_banks (n m : ℕ) {r : ℕ} (J Jhat : ℝ)
    (a b c d : Fin r) :
    physicalSYKSlotCovariance n m J Jhat a b c d =
      (if a=c then physicalSYKFirstBankVariance n m J Jhat else 0) +
      (if b=d then physicalSYKSecondBankVariance n m J Jhat else 0) +
      (if a=c ∧ b=d then physicalSYKCouplingBankVariance n m J Jhat else 0) := by
  classical
  unfold physicalSYKSlotCovariance physicalSYKFirstBankVariance physicalSYKSecondBankVariance
    physicalSYKCouplingBankVariance
  simp only [Fintype.sum_sum_type, physicalPlacementColour, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
  by_cases ha : a=c <;> by_cases hb : b=d <;> simp [ha,hb,add_assoc]

theorem physical_syk_slot_odd_mean_zero {n m r k : ℕ} (hk : Odd k)
    (a b : Fin k → Fin r) (J Jhat : ℝ) :
    (∫ g, (physicalSYKSlotWord a b J Jhat g).trace ∂physicalSYKDraw n m) = 0 ∧
      physicalSYKSlotGaussianTrace (n := n) (m := m) a b J Jhat = 0 := by
  have h : replicaPairings (List.finRange k) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    have hc := Fintype.card_congr (replicaPairingEndpoints p hp)
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hc
    obtain ⟨z,hz⟩ := hk
    omega
  have ha : (replicaPairings (List.finRange k)).attach = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p _
    simpa [h] using p.property
  constructor
  · unfold physicalSYKSlotWord
    rw [physical_syk_gaussian_matrix_wick, ha]
    rfl
  · unfold physicalSYKSlotGaussianTrace
    rw [ha]
    rfl

def isSlotColour {r : ℕ} (a b : Fin r) : PhysicalGaussianColours r → Prop
  | .inl i => i = a
  | .inr (.inl j) => j = b
  | .inr (.inr (i,j)) => i = a ∧ j = b

instance {r : ℕ} (a b : Fin r) (c : PhysicalGaussianColours r) :
    Decidable (isSlotColour a b c) := by
  rcases c with i | j | ⟨i,j⟩ <;> unfold isSlotColour <;> infer_instance

/-- The scalar comparator uses the three existing Gaussian coordinates
incident to the slot, with shared coordinates kept when slots share an endpoint. -/
def physicalGaussianSlot {r : ℕ} (a b : Fin r) (g : PhysicalGaussianColours r → ℝ) : ℝ :=
  g (.inl a) + g (.inr (.inl b)) + g (.inr (.inr (a,b)))

set_option maxHeartbeats 1300000 in
theorem physical_syk_slot_gaussian_integral {n m r k : ℕ} (a b : Fin k → Fin r) (J Jhat : ℝ) :
    let b1 := physicalSYKFirstBankVariance n m J Jhat
    let b2 := physicalSYKSecondBankVariance n m J Jhat
    let bV := physicalSYKCouplingBankVariance n m J Jhat
    let ν := Measure.pi (fun i : PhysicalGaussianColours r =>
      gaussianReal 0 (physicalGaussianColourVariance b1 b2 bV i))
    physicalSYKSlotGaussianTrace (n := n) (m := m) a b J Jhat =
      (Fintype.card (Fin r → PhysicalSYKBasis n m) : ℂ) *
        (∫ g, (∏ j, (physicalGaussianSlot (a j) (b j) g : ℂ)) ∂ν) := by
  classical
  let b1 := physicalSYKFirstBankVariance n m J Jhat
  let b2 := physicalSYKSecondBankVariance n m J Jhat
  let bV := physicalSYKCouplingBankVariance n m J Jhat
  let V := physicalGaussianColourVariance (r := r) b1 b2 bV
  let M (j : Fin k) (c : PhysicalGaussianColours r) : Matrix Unit Unit ℂ :=
    fun _ _ => if isSlotColour (a j) (b j) c then 1 else 0
  have hM (j : Fin k) (g : PhysicalGaussianColours r → ℝ) :
      ∑ c, g c • M j c = (fun _ _ : Unit => (physicalGaussianSlot (a j) (b j) g : ℂ)) := by
    ext u v
    rw [Matrix.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [M, physicalGaussianSlot, isSlotColour, Matrix.smul_apply, Complex.real_smul,
      ite_and, add_assoc]
  have htrace (f : Fin k → Matrix Unit Unit ℂ) :
      (orderedFactors f).trace = ∏ j, f j () () := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_unique]
    unfold orderedFactors
    rw [← List.prod_ofFn]
    change (List.ofFn f).prod () () =
      (List.ofFn ((fun x : Matrix Unit Unit ℂ => x () ()) ∘ f)).prod
    rw [← List.map_ofFn]
    generalize List.ofFn f = l
    induction l with
    | nil => simp
    | cons h t ih =>
      simp only [List.prod_cons, List.map_cons, Matrix.mul_apply, Fintype.sum_unique]
      rw [ih]
  have hcov (j l : Fin k) :
      (∑ c, (V c : ℂ) * (if isSlotColour (a j) (b j) c then 1 else 0) *
          (if isSlotColour (a l) (b l) c then 1 else 0)) =
        (physicalSYKSlotCovariance n m J Jhat (a j) (b j) (a l) (b l) : ℂ) := by
    rw [physical_syk_slot_covariance_three_banks, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    simp only [V, isSlotColour, physicalGaussianColourVariance]
    by_cases ha : a j = a l <;> by_cases hb : b j = b l <;>
      simp [mul_ite, ite_and, ha, hb, eq_comm, b1, b2, bV, add_assoc]
  change _ = _ * (∫ g : PhysicalGaussianColours r → ℝ,
    (∏ j, (physicalGaussianSlot (a j) (b j) g : ℂ)) ∂Measure.pi (fun i => gaussianReal 0 (V i)))
  simp_rw [← show ∀ (g : PhysicalGaussianColours r → ℝ),
    (orderedFactors (fun j => ∑ c, g c • M j c)).trace =
      ∏ j, (physicalGaussianSlot (a j) (b j) g : ℂ) by
      intro g; simp only [htrace, hM]]
  rw [physical_syk_slot_gaussian_covariance_trace, gaussian_matrix_wick]
  congr 1
  rw [← List.attach_map_val]
  congr 1
  apply List.map_congr_left
  intro p _
  let e := replicaPairingEndpoints p.val p.property
  let f (i : Fin p.val.length) (c : PhysicalGaussianColours r) :=
    (V c : ℂ) * M (p.val.get i).1 c () () * M (p.val.get i).2 c () ()
  have hterm (w : Fin p.val.length → PhysicalGaussianColours r) :
      (∏ i, (V (w i) : ℂ)) * (orderedFactors (fun j => M j (w (e.symm j).1))).trace =
        ∏ i, f i (w i) := by
    rw [htrace, ← e.prod_comp, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    simp only [e.symm_apply_apply, Fintype.prod_bool]
    apply Finset.prod_congr rfl
    intro i _
    change (V (w i) : ℂ) * (M (p.val.get i).2 (w i) () () * M (p.val.get i).1 (w i) () ()) =
      (V (w i) : ℂ) * M (p.val.get i).1 (w i) () () * M (p.val.get i).2 (w i) () ()
    ring
  change (∏ i : Fin p.val.length, (_ : ℂ)) =
    ∑ w : Fin p.val.length → PhysicalGaussianColours r,
      (∏ i, (V (w i) : ℂ)) * (orderedFactors (fun j => M j (w (e.symm j).1))).trace
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun i _ => (hcov (p.val.get i).1 (p.val.get i).2).symm

#print axioms slotted_trace_good
#print axioms slotted_trace_norm
#print axioms physical_syk_slot_mean_error
#print axioms physical_syk_slot_gaussian_covariance_trace
#print axioms physical_syk_slot_squared_fluctuation
#print axioms physical_syk_slot_covariance_three_banks
#print axioms physical_syk_slot_odd_mean_zero
#print axioms physical_syk_slot_gaussian_integral

end SixBirdsBH.Replica
