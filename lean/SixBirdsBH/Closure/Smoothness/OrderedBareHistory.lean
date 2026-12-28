import SixBirdsBH.Closure.Smoothness.CalibratedBarePrefixes
import SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate

/-! Ordered bare cuts with one calibrated producer. The compared oscillator
may be infinite. Cutoffs of the actual readout need not live in the logical
plane. Take the limit of their purities before taking an integer floor. -/
noncomputable section
open scoped Matrix Kronecker ComplexOrder Topology
namespace SixBirdsBH.Closure.Smoothness.OrderedBareHistory
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling Filter
open FourDReadouts CalibratedBarePrefixes FilteredPortSource ThreeRealizations
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate

theorem pure_word {I : Type*} [Fintype I] [DecidableEq I] (b : I) :
    purity (basisState b) = 1 := by
  have h : (basisState b).matrix = Matrix.single b b (1:ℂ) := by
    ext i j
    by_cases hi : i = b <;> by_cases hj : j = b <;>
      simp [basisState,Density.pure,Matrix.vecMulVec,Matrix.single,hi,hj] <;> aesop
  unfold purity
  rw [h,Matrix.single_mul_single_same,one_mul,Matrix.trace_single_eq_same,Complex.one_re]

/-- No change of preparation at the shorter early cut. -/
theorem shorter (τ : Density Flags) :
    traceNorm (τ.marginalRight.matrix-bData.matrix) ≤ traceNorm (τ.matrix-bBlock.matrix) := by
  have he : τ.marginalRight.matrix-bData.matrix =
      partialTraceRight (relocate (Equiv.refl (Qubit × Qubit)) (τ.matrix-bBlock.matrix)) := by
    ext a b
    simp [bData, Density.marginalRight, partialTraceRight, relocate, Finset.sum_sub_distrib]
  rw [he]
  exact partial_traceNorm_le (Equiv.refl (Qubit × Qubit)) _

variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F]

/-- At each finite cutoff embed the ideal logical state into the lowest
sector by adjoining vacuum. The auxiliary dimension can be constant. The
continuum input is convergence for the actual oscillator and an eventual
implementation budget up to arbitrarily small truncation loss. -/
def Read (σ : Density I) (e p : ℝ) : Prop :=
  ∃ (m : ℕ → ℕ) (ρ : (n : ℕ) → Density (I × Fin (m n+1))),
    Tendsto (fun n => purity (ρ n)) atTop (𝓝 p) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      (1/2:ℝ) * traceNorm ((ρ n).matrix -
        (σ.tensor (basisState (0 : Fin (m n+1)))).matrix) ≤ e + δ

theorem stability {σ : Density I} {e p : ℝ} (h : Read σ e p) :
    |p - purity σ| ≤ 2*e ∧ p ≤ 1 := by
  obtain ⟨m,ρ,hp,h⟩ := h
  refine ⟨?_, le_of_tendsto hp (Eventually.of_forall fun n => purity_le_one (ρ n))⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  apply le_of_tendsto ((hp.sub_const (purity σ)).abs)
  filter_upwards [h (δ/2) (by linarith)] with n hn
  have hh := prefix_purity_trace_distance (ρ n) (σ.tensor (basisState (0 : Fin (m n+1))))
  rw [comparator_tensor, pure_word, mul_one] at hh
  linarith

/-- All idle returns are included by quantifying this predicate over
the designated initial segment. The early chart has no diary factor. -/
def Early (τ : Density Flags) (e p : ℝ) :=
  p = 1 ∨ Read τ.marginalRight e p ∨ Read τ e p

def late (τ : Density Flags) (f : F) :=
  (τ.tensor (basisState f)).tensor (bellDensity Qubit).marginalRight

theorem late_purity (τ : Density Flags) (f : F) : purity (late τ f) = purity τ / 2 := by
  rw [late, comparator_tensor, comparator_tensor, pure_word, bellDensity_marginal]
  norm_num [maximallyMixed_purity, Qubit]
  ring

def floorBits (p : ℝ) := ⌊-Real.log p / Real.log 2⌋

theorem low_floor {p : ℝ} (hp : k11EarlyPurityFloor < p) (hu : p ≤ 1) : floorBits p = 0 := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlo : (1/2:ℝ) < p := by unfold k11EarlyPurityFloor at hp; linarith
  have hh := Real.log_lt_log (by norm_num) hlo
  rw [one_div, Real.log_inv] at hh
  unfold floorBits
  rw [Int.floor_eq_iff]
  simp only [Int.cast_zero, zero_add]
  exact ⟨div_nonneg (neg_nonneg.mpr (Real.log_nonpos (by linarith) hu)) h2.le,
    (div_lt_one h2).mpr (by linarith)⟩

theorem high_floor {p : ℝ} (hp : 0 < p) (hu : p < k11LatePurityCeil) :
    1 ≤ floorBits p := by
  have hh := Real.log_lt_log hp (show p < 1 / 2 by unfold k11LatePurityCeil at hu; linarith)
  rw [one_div, Real.log_inv] at hh
  unfold floorBits
  rw [Int.le_floor, Int.cast_one, one_le_div (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  linarith

theorem early_bounds {τ : Density Flags} {asp p : ℝ}
    (hc : (1/2:ℝ)*traceNorm (τ.matrix-bBlock.matrix) < 13/200)
    (hs : asp < 1/1024) (h : Early τ (1/256+asp) p) :
    k11EarlyPurityFloor < p ∧ floorBits p = 0 := by
  have hp : k11EarlyPurityFloor < p ∧ p ≤ 1 := by
    unfold k11EarlyPurityFloor
    rcases h with rfl|h|h
    · norm_num
    · have h' := (calibrated_spectrum bData τ.marginalRight filtered_data_norm
          (by linarith [shorter τ])).1
      exact ⟨by linarith [(abs_le.mp (stability h).1).1], (stability h).2⟩
    · have h' := (calibrated_spectrum bBlock τ filtered_block_norm hc).1
      exact ⟨by linarith [(abs_le.mp (stability h).1).1], (stability h).2⟩
  exact ⟨hp.1,low_floor hp.1 hp.2⟩

theorem late_bounds {τ : Density Flags} {asp p : ℝ} {f : F}
    (hc : (1/2:ℝ)*traceNorm (τ.matrix-bBlock.matrix) < 13/200)
    (hs : asp < 1/1024) (h : Read (late τ f) (1/256+asp) p) :
    0 < p ∧ p < k11LatePurityCeil ∧ 1 ≤ floorBits p := by
  have ht := calibrated_spectrum bBlock τ filtered_block_norm hc
  have he := abs_le.mp (stability h).1
  rw [late_purity] at he
  have h0 : 0 < p := by linarith [ht.1, he.1]
  have h1 : p < k11LatePurityCeil := by unfold k11LatePurityCeil; linarith [ht.2,he.2]
  exact ⟨h0,h1,high_floor h0 h1⟩

/-- A maximum of the finite reported lens, with a proof of firstness.
No restriction is imposed on the unrestricted radiation or the other cuts. -/
theorem ordered {T : Type} [LinearOrder T] [Fintype T]
    (P : T → ℝ) (receipt diary : T) (τ : Density Flags) (f : F) (asp : ℝ)
    (hc : (1/2:ℝ)*traceNorm (τ.matrix-bBlock.matrix) < 13/200)
    (hs : asp < 1/1024) (he : ∀ t ≤ receipt, Early τ (1/256+asp) (P t))
    (hl : Read (late τ f) (1/256+asp) (P diary)) :
    (∀ t ≤ receipt, k11EarlyPurityFloor < P t ∧ floorBits (P t) = 0) ∧
    (0 < P diary ∧ P diary < k11LatePurityCeil ∧ 1 ≤ floorBits (P diary)) ∧
    receipt < diary ∧
    ∃ t, receipt < t ∧ (∀ s, floorBits (P s) ≤ floorBits (P t)) ∧
      ∀ s < t, floorBits (P s) < floorBits (P t) := by
  have h0 := fun t h => early_bounds hc hs (he t h)
  have h1 := late_bounds hc hs hl
  have later (t : T) (ht : 1 ≤ floorBits (P t)) : receipt < t := by
    by_contra! h
    have := (h0 t h).2
    omega
  refine ⟨h0,h1,later diary h1.2.2,?_⟩
  let g (t : T) := floorBits (P t)
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ g ⟨diary,Finset.mem_univ _⟩
  let A := Finset.univ.filter fun t => g t = g k
  have hm (i : T) : i ∈ A ↔ g i = g k := by simp [A]
  have hn : A.Nonempty := ⟨k,(hm k).mpr rfl⟩
  let t := A.min' hn
  have ht : g t = g k := (hm t).mp (Finset.min'_mem A hn)
  have hmax (i : T) : g i ≤ g t := (hk i (Finset.mem_univ _)).trans_eq ht.symm
  refine ⟨t,later t (h1.2.2.trans (hmax diary)),hmax,?_⟩
  intro s hst
  exact lt_of_le_of_ne (hmax s) fun h =>
    (not_le_of_gt hst) (Finset.min'_le A s ((hm s).mpr (h.trans ht)))

#print axioms calibrated_spectrum
#print axioms comparator_tensor
#print axioms filtered_data_norm
#print axioms pure_word
#print axioms shorter
#print axioms stability
#print axioms late_purity
#print axioms early_bounds
#print axioms late_bounds
#print axioms ordered
end SixBirdsBH.Closure.Smoothness.OrderedBareHistory
