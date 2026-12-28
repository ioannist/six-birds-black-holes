import SixBirdsBH.Replica.PhysicalReplicaColour
import SixBirdsBH.Replica.PhysicalGaussianPairing
import SixBirdsBH.Replica.PhysicalGaussianComparator

/-! The exact finite polynomial expansion of the placed Gaussian
fields. The same coefficient vector is shared across every position. -/
noncomputable section
open Matrix Finset MeasureTheory ProbabilityTheory SixBirdsBH.Evaporation
open scoped BigOperators Matrix NNReal

namespace SixBirdsBH.Replica

def physicalSYKNonnegativeVariance {n m : ℕ} (J Jhat : ℝ) (w : physicalSYKLabels n m) : ℝ≥0 :=
  ⟨physicalSYKVariance J Jhat w, by rcases w with s | s | ⟨s,t⟩ <;> unfold physicalSYKVariance <;> positivity⟩

def physicalSYKCoefficients {n m : ℕ} (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ) :
    physicalSYKLabels n m → ℝ := fun w => Real.sqrt (physicalSYKVariance J Jhat w) * g w

/-- This is the pushforward of the single physical draw, before any
replica or clock is specified. -/
theorem physical_syk_weighted_draw {n m : ℕ} (J Jhat : ℝ) :
    (physicalSYKDraw n m).map (physicalSYKCoefficients J Jhat) =
      Measure.pi (fun i => gaussianReal 0 (physicalSYKNonnegativeVariance J Jhat i)) := by
  unfold physicalSYKDraw physicalSYKCoefficients
  have hg (i : physicalSYKLabels n m) : AEMeasurable
      (fun x : ℝ => Real.sqrt (physicalSYKVariance J Jhat i) * x) (gaussianReal 0 1) :=
    (measurable_id.const_mul _).aemeasurable
  rw [Measure.pi_map_pi hg]
  congr 1
  funext i
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  exact Real.sq_sqrt (physicalSYKNonnegativeVariance J Jhat i).coe_nonneg

def orderedFactors {R : Type*} [Monoid R] {k : ℕ} (f : Fin k → R) : R :=
  (List.ofFn f).prod

theorem product_of_position_sums {I R : Type*} [Fintype I] [Semiring R] :
    ∀ {k : ℕ} (f : Fin k → I → R),
      orderedFactors (fun j => ∑ i, f j i) =
        ∑ w : Fin k → I, orderedFactors (fun j => f j (w j)) := by
  intro k
  induction k with
  | zero =>
    intro f
    letI : Unique (Fin 0 → I) := ⟨⟨Fin.elim0⟩, fun w => funext (fun j => Fin.elim0 j)⟩
    simp [orderedFactors]
  | succ k ih =>
    intro f
    have hsplit (p : Fin (k+1) → R) : orderedFactors p = p 0 * orderedFactors (p ∘ Fin.succ) := by
      simp [orderedFactors, List.ofFn_succ, Function.comp_def]
    rw [hsplit]
    change (∑ i, f 0 i) * orderedFactors (fun j => ∑ i, f j.succ i) = _
    rw [ih, Finset.sum_mul, ← (Fin.consEquiv (fun _ : Fin (k+1) => I)).sum_comp,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    change f 0 i * orderedFactors (fun j => f j.succ (w j)) =
      orderedFactors (fun j => f j (Fin.cons (α := fun _ => I) i w j))
    rw [hsplit]
    simp [Function.comp_def]

private theorem orderedFactors_real_smul {R : Type*} [Monoid R] [MulAction ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R] :
    ∀ {k : ℕ} (c : Fin k → ℝ) (f : Fin k → R),
      orderedFactors (fun j => c j • f j) = orderedFactors c • orderedFactors f := by
  intro k
  induction k with
  | zero => intro c f; simp [orderedFactors]
  | succ k ih =>
    intro c f
    simp only [orderedFactors, List.ofFn_succ, List.prod_cons]
    change (c 0 • f 0) * orderedFactors (fun j => c j.succ • f j.succ) =
      (c 0 * orderedFactors (c ∘ Fin.succ)) • (f 0 * orderedFactors (f ∘ Fin.succ))
    rw [ih, smul_mul_assoc, mul_smul_comm, smul_smul]
    rfl

theorem ordered_matrix_trace_expand_position {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]
    {k : ℕ} (f : Fin k → I → Matrix D D ℂ) (c : Fin k → I → ℝ) :
    (orderedFactors (fun j => ∑ i, c j i • f j i)).trace =
      ∑ w : Fin k → I, (orderedFactors (fun j => f j (w j))).trace * (∏ j, c j (w j) : ℝ) := by
  rw [product_of_position_sums, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [orderedFactors_real_smul, Matrix.trace_smul, Complex.real_smul, mul_comm]
  simp [orderedFactors, List.prod_ofFn]

theorem ordered_matrix_trace_expand {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]
    {k : ℕ} (f : Fin k → I → Matrix D D ℂ) (g : I → ℝ) :
    (orderedFactors (fun j => ∑ i, g i • f j i)).trace =
      ∑ w : Fin k → I, (orderedFactors (fun j => f j (w j))).trace *
        (((List.ofFn w).map g).prod : ℝ) := by
  simpa only [List.map_ofFn, List.prod_ofFn, Function.comp_apply] using
    ordered_matrix_trace_expand_position f (fun _ i => g i)

private theorem gaussian_word_integrable_complex {I : Type*} [Fintype I] (v : I → ℝ≥0)
    (l : List I) (z : ℂ) :
    Integrable (fun g : I → ℝ => z * ((l.map g).prod : ℝ))
      (Measure.pi (fun i => gaussianReal 0 (v i))) := by
  classical
  have hl (g : I → ℝ) : (l.map g).prod = ∏ i, g i^(l.count i) := by
    rw [Finset.prod_list_map_count]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    rw [List.count_eq_zero_of_not_mem (fun h => hi (List.mem_toFinset.mpr h)), pow_zero]
  simp_rw [hl, Complex.ofReal_prod, Complex.ofReal_pow]
  apply Integrable.const_mul
  exact Integrable.fintype_prod (f := fun i (x : ℝ) => ((x : ℂ)^(l.count i)))
    (fun i => by
      have h := centered_gaussian_power_integrable (v i) (l.count i)
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_pow] using (Complex.ofRealCLM.integrable_comp h))

private theorem gaussian_matrix_polynomial {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D]
    (v : I → ℝ≥0) (k : ℕ) (f : Fin k → I → Matrix D D ℂ) :
    (∫ g : I → ℝ, (orderedFactors (fun j => ∑ i, g i • f j i)).trace
      ∂Measure.pi (fun i => gaussianReal 0 (v i))) =
      ∑ w : Fin k → I, (gaussianWordMoment v (List.ofFn w) : ℂ) *
        (orderedFactors (fun j => f j (w j))).trace := by
  let T (w : Fin k → I) := (orderedFactors (fun j => f j (w j))).trace
  have he (g : I → ℝ) : (orderedFactors (fun j => ∑ i, g i • f j i)).trace =
      ∑ w : Fin k → I, T w * (((List.ofFn w).map g).prod : ℝ) := ordered_matrix_trace_expand f g
  simp_rw [he]
  rw [integral_finset_sum _ (fun w _ => gaussian_word_integrable_complex v (List.ofFn w) (T w))]
  apply Finset.sum_congr rfl
  intro w _
  rw [integral_const_mul, mul_comm]
  rw [integral_complex_ofReal (f := fun a => ((List.ofFn w).map a).prod)]
  rfl

private theorem continuous_orderedFactors {X R : Type*} [TopologicalSpace X] [TopologicalSpace R]
    [Monoid R] [ContinuousMul R] : ∀ {k : ℕ} (f : Fin k → X → R),
    (∀ i, Continuous (f i)) → Continuous (fun x => orderedFactors (fun i => f i x)) := by
  intro k
  induction k with
  | zero => intro f hf; simp [orderedFactors]; exact continuous_const
  | succ k ih =>
    intro f hf
    simp only [orderedFactors, List.ofFn_succ, List.prod_cons]
    exact (hf 0).mul (ih (fun i => f i.succ) (fun i => hf i.succ))

def physicalSYKColourPlacement {n m r : ℕ} (c : PhysicalGaussianColours r)
    (w : physicalSYKLabels n m) : Option (PhysicalSYKPlacement n m r) :=
  match c,w with
  | .inl a, .inl s => some (a,a,.inl s)
  | .inr (.inl b), .inr (.inl t) => some (b,b,.inr (.inl t))
  | .inr (.inr (a,b)), .inr (.inr (s,t)) => some (a,b,.inr (.inr (s,t)))
  | _, _ => none

def physicalSYKColourMonomial {n m r : ℕ} (c : PhysicalGaussianColours r)
    (w : physicalSYKLabels n m) :
    Matrix (Fin r → PhysicalSYKBasis n m) (Fin r → PhysicalSYKBasis n m) ℂ :=
  (physicalSYKColourPlacement c w).elim 0 physicalSYKPlacedOperator

def physicalSYKColourField {n m r : ℕ} (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ)
    (c : PhysicalGaussianColours r) :
    Matrix (Fin r → PhysicalSYKBasis n m) (Fin r → PhysicalSYKBasis n m) ℂ :=
  ∑ w, physicalSYKCoefficients J Jhat g w • physicalSYKColourMonomial c w

/-- A word position can use a single complete colour or admit the three
banks at the declared pair of physical endpoints. -/
abbrev PhysicalReplicaWordPlacement (r : ℕ) := PhysicalGaussianColours r ⊕ (Fin r × Fin r)

def physicalSYKWordMonomial {n m r : ℕ} (p : PhysicalReplicaWordPlacement r) (w : physicalSYKLabels n m) :
    Matrix (Fin r → PhysicalSYKBasis n m) (Fin r → PhysicalSYKBasis n m) ℂ :=
  match p with
  | .inl c => physicalSYKColourMonomial c w
  | .inr (a,b) => physicalSYKPlacedOperator (a,b,w)

def physicalSYKWordField {n m r : ℕ} (J Jhat : ℝ) (g : physicalSYKLabels n m → ℝ)
    (p : PhysicalReplicaWordPlacement r) :
    Matrix (Fin r → PhysicalSYKBasis n m) (Fin r → PhysicalSYKBasis n m) ℂ :=
  ∑ w, physicalSYKCoefficients J Jhat g w • physicalSYKWordMonomial p w

theorem physical_word_monomial_zero_or_isometric {n m r : ℕ}
    (p : PhysicalReplicaWordPlacement r) (w : physicalSYKLabels n m) :
    physicalSYKWordMonomial p w = 0 ∨
      (physicalSYKWordMonomial p w)ᴴ * physicalSYKWordMonomial p w = 1 := by
  rcases p with c | ⟨a,b⟩
  · change physicalSYKColourMonomial c w = 0 ∨
      (physicalSYKColourMonomial c w)ᴴ * physicalSYKColourMonomial c w = 1
    unfold physicalSYKColourMonomial
    cases h : physicalSYKColourPlacement c w with
    | none => exact Or.inl rfl
    | some q => exact Or.inr (physical_syk_placed_isometry q)
  · exact Or.inr (physical_syk_placed_isometry (a,b,w))

/-- The exact Gaussian expansion of a physical-source trace
polynomial. The output of each word retains its actual matrix order. -/
theorem physical_syk_gaussian_matrix_polynomial {n m k : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (J Jhat : ℝ) (M : Fin k → physicalSYKLabels n m → Matrix D D ℂ) :
    (∫ g, (orderedFactors (fun j => ∑ w, physicalSYKCoefficients J Jhat g w • M j w)).trace ∂physicalSYKDraw n m) =
      ∑ w : Fin k → physicalSYKLabels n m,
        (gaussianWordMoment (physicalSYKNonnegativeVariance J Jhat) (List.ofFn w) : ℂ) *
          (orderedFactors (fun j => M j (w j))).trace := by
  let F (g : physicalSYKLabels n m → ℝ) :=
    (orderedFactors (fun j => ∑ i, g i • M j i)).trace
  have hF : Measurable F := by
    have hc : Continuous (fun g : physicalSYKLabels n m → ℝ =>
        orderedFactors (fun j => ∑ i, g i • M j i)) :=
      continuous_orderedFactors _ (fun j => by fun_prop)
    apply Continuous.measurable
    unfold F Matrix.trace Matrix.diag
    fun_prop
  have hG : Measurable (physicalSYKCoefficients (n := n) (m := m) J Jhat) := by
    unfold physicalSYKCoefficients
    fun_prop
  change (∫ g, F (physicalSYKCoefficients J Jhat g) ∂physicalSYKDraw n m) = _
  rw [← integral_map hG.aemeasurable hF.aestronglyMeasurable, physical_syk_weighted_draw]
  exact gaussian_matrix_polynomial _ k _

theorem gaussian_matrix_wick {I D : Type*} [Fintype I] [Fintype D] [DecidableEq D] {k : ℕ}
    (v : I → ℝ≥0) (M : Fin k → I → Matrix D D ℂ) :
    (∫ g : I → ℝ, (orderedFactors (fun j => ∑ w, g w • M j w)).trace
      ∂Measure.pi (fun i => gaussianReal 0 (v i))) =
      ((replicaPairings (List.finRange k)).attach.map (fun p =>
        ∑ a : Fin p.val.length → I,
          (∏ i, (v (a i) : ℂ)) *
          (orderedFactors (fun j =>
            M j (a ((replicaPairingEndpoints p.val p.property).symm j).1))).trace)).sum := by
  classical
  rw [gaussian_matrix_polynomial]
  have distributive (G : (Fin k → I) → List (Fin k × Fin k) → ℂ)
      (l : List (List (Fin k × Fin k))) :
      (∑ w, (l.map (G w)).sum) = (l.map (fun p => ∑ w, G w p)).sum := by
    induction l with
    | nil => simp
    | cons h t ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  have hcast (l : List ℝ) : (l.sum : ℂ) = (l.map Complex.ofReal).sum := by
    exact map_list_sum Complex.ofRealHom l
  simp_rw [gaussian_word_positional_pairings, hcast, ← List.sum_map_mul_right, List.map_map,
    Function.comp_def]
  rw [distributive, ← List.attach_map_val]
  congr 1
  apply List.map_congr_left
  intro p _
  exact gaussian_pairing_sum _ _ p.property _

/-- The sewn physical trace polynomial is a sum over positional
matchings and independent allocations of source labels to their pairs. -/
theorem physical_syk_gaussian_matrix_wick {n m k : ℕ} {D : Type*} [Fintype D] [DecidableEq D]
    (J Jhat : ℝ) (M : Fin k → physicalSYKLabels n m → Matrix D D ℂ) :
    (∫ g, (orderedFactors (fun j => ∑ w, physicalSYKCoefficients J Jhat g w • M j w)).trace ∂physicalSYKDraw n m) =
      ((replicaPairings (List.finRange k)).attach.map (fun p =>
        ∑ a : Fin p.val.length → physicalSYKLabels n m,
          (∏ i, (physicalSYKNonnegativeVariance J Jhat (a i) : ℂ)) *
          (orderedFactors (fun j =>
            M j (a ((replicaPairingEndpoints p.val p.property).symm j).1))).trace)).sum := by
  rw [physical_syk_gaussian_matrix_polynomial]
  rw [← gaussian_matrix_wick, gaussian_matrix_polynomial]

theorem physical_syk_coloured_gaussian_polynomial {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalGaussianColours r) :
    (∫ g, (orderedFactors (fun j => physicalSYKColourField J Jhat g (colours j))).trace ∂physicalSYKDraw n m) =
      ∑ w : Fin k → physicalSYKLabels n m,
        (gaussianWordMoment (physicalSYKNonnegativeVariance J Jhat) (List.ofFn w) : ℂ) *
          (orderedFactors (fun j => physicalSYKColourMonomial (colours j) (w j))).trace :=
  physical_syk_gaussian_matrix_polynomial J Jhat (fun j => physicalSYKColourMonomial (colours j))

theorem physical_syk_coloured_wick_expansion {n m r k : ℕ} (J Jhat : ℝ)
    (colours : Fin k → PhysicalGaussianColours r) :
    (∫ g, (orderedFactors (fun j => physicalSYKColourField J Jhat g (colours j))).trace ∂physicalSYKDraw n m) =
      ((replicaPairings (List.finRange k)).attach.map (fun p =>
        ∑ a : Fin p.val.length → physicalSYKLabels n m,
          (∏ i, (physicalSYKNonnegativeVariance J Jhat (a i) : ℂ)) *
          (orderedFactors (fun j =>
            physicalSYKColourMonomial (colours j) (a ((replicaPairingEndpoints p.val p.property).symm j).1))).trace)).sum :=
  physical_syk_gaussian_matrix_wick J Jhat (fun j => physicalSYKColourMonomial (colours j))

#print axioms physical_syk_weighted_draw
#print axioms physical_syk_coloured_gaussian_polynomial
#print axioms physical_syk_coloured_wick_expansion

end SixBirdsBH.Replica
