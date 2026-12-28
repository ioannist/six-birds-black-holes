import SixBirdsBH.Foundation.FiniteLaw
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Restrict

/-! Canonical pointwise finite-law interval sampler.
Author /root/named_native_review; notation and measure API checked by Root.
One real seed in [0,1) samples ANY finite real probability law. Fibers are
EXACT half-open intervals. Every sampled value has positive mass, at EVERY
seed, including cumulative-mass endpoints. No finite denominator, product
space, or almost-everywhere exception is used. This asset alone supplies no
original access/class recognition or uninserted failed-context law return. -/
noncomputable section
open scoped BigOperators ENNReal
open Set MeasureTheory
namespace SixBirdsBH.P3FiniteIntervalSampler

abbrev Seed := ↥(Set.Ico (0 : ℝ) 1)

/-- Lebesgue probability on the half-open seed space, without an endpoint atom. -/
def seedMeasure : Measure Seed := Measure.comap (Subtype.val : Seed → ℝ) volume

variable {n : ℕ}

/-- Cumulative mass STRICTLY before the natural threshold k. -/
def cumulative (p : FiniteLaw (Fin n)) (k : ℕ) : ℝ :=
  ∑ i : Fin n,if i.val < k then p.mass i else 0

def lower (p : FiniteLaw (Fin n)) (i : Fin n) := cumulative p i.val
def upper (p : FiniteLaw (Fin n)) (i : Fin n) := cumulative p (i.val+1)

@[simp] theorem prefix_zero (p : FiniteLaw (Fin n)) : cumulative p 0=0 := by
  simp [cumulative]

@[simp] theorem prefix_total (p : FiniteLaw (Fin n)) : cumulative p n=1 := by
  simpa [cumulative] using p.total

theorem prefix_nonneg (p : FiniteLaw (Fin n)) (k : ℕ) : 0 ≤ cumulative p k := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact p.nonneg i
  · exact le_rfl

theorem prefix_le_one (p : FiniteLaw (Fin n)) (k : ℕ) : cumulative p k ≤ 1 := by
  rw [← p.total]
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · exact le_rfl
  · exact p.nonneg i

theorem prefix_mono (p : FiniteLaw (Fin n)) : Monotone (cumulative p) := by
  intro k l hkl
  apply Finset.sum_le_sum
  intro i _
  by_cases hk : i.val < k
  · have hl : i.val < l := lt_of_lt_of_le hk hkl
    simp [hk,hl]
  · simp only [if_neg hk]
    split_ifs
    · exact p.nonneg i
    · exact le_rfl

theorem prefix_step (p : FiniteLaw (Fin n)) (i : Fin n) :
    cumulative p (i.val+1)=cumulative p i.val+p.mass i := by
  have ht (j : Fin n) :
      (if j.val < i.val+1 then p.mass j else 0)=
        (if j.val < i.val then p.mass j else 0)+(if j=i then p.mass i else 0) := by
    by_cases hj : j=i
    · subst j
      simp
    · have hv : j.val≠i.val := fun h => hj (Fin.ext h)
      by_cases hlt : j.val < i.val
      · have hs : j.val < i.val+1 := by omega
        simp [hj,hlt,hs]
      · have hs : ¬j.val < i.val+1 := by omega
        simp [hj,hlt,hs]
  unfold cumulative
  simp_rw [ht]
  rw [Finset.sum_add_distrib]
  simp

theorem interval_length (p : FiniteLaw (Fin n)) (i : Fin n) :
    upper p i-lower p i=p.mass i := by
  rw [upper,lower,prefix_step]
  ring

/-- A least strict threshold exists even with zero masses. Its predecessor
is a valid Fin n; a law on Fin 0 cannot satisfy normalization. -/
private theorem exists_cell (p : FiniteLaw (Fin n)) (u : Seed) :
    ∃ i : Fin n,lower p i ≤ u.val ∧ u.val < upper p i := by
  have hex : ∃ k : ℕ,u.val < cumulative p k := ⟨n,by simpa using u.property.2⟩
  let k := Nat.find hex
  have hk : u.val < cumulative p k := Nat.find_spec hex
  have hkn : k ≤ n := Nat.find_min' hex (by simpa using u.property.2)
  have hkpos : 0 < k := by
    by_contra hn
    have hz : k=0 := by omega
    rw [hz,prefix_zero] at hk
    exact (not_lt_of_ge u.property.1) hk
  let i : Fin n := ⟨k-1,by omega⟩
  refine ⟨i,?_,?_⟩
  · exact le_of_not_gt (Nat.find_min hex (show k-1 < k by omega))
  · change u.val < cumulative p (k-1+1)
    have he : k-1+1=k := by omega
    simpa only [he] using hk

/-- The unique interval containing u; the upper endpoint is EXCLUDED. -/
def sample (p : FiniteLaw (Fin n)) (u : Seed) : Fin n :=
  Classical.choose (exists_cell p u)

private theorem sample_cell (p : FiniteLaw (Fin n)) (u : Seed) :
    lower p (sample p u) ≤ u.val ∧ u.val < upper p (sample p u) :=
  Classical.choose_spec (exists_cell p u)

private theorem cell_unique (p : FiniteLaw (Fin n)) (u : ℝ) (i j : Fin n)
    (hi : lower p i ≤ u ∧ u < upper p i) (hj : lower p j ≤ u ∧ u < upper p j) : i=j := by
  apply Fin.ext
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij | hji
  · have h : upper p i ≤ lower p j := prefix_mono p (show i.val+1 ≤ j.val by omega)
    exact (not_lt_of_ge (le_trans h hj.1)) hi.2
  · have h : upper p j ≤ lower p i := prefix_mono p (show j.val+1 ≤ i.val by omega)
    exact (not_lt_of_ge (le_trans h hi.1)) hj.2

/-- Exact fiber criterion, valid pointwise even at repeated cumulative sums. -/
theorem sample_eq_iff (p : FiniteLaw (Fin n)) (u : Seed) (i : Fin n) :
    sample p u=i ↔ lower p i ≤ u.val ∧ u.val < upper p i := by
  constructor
  · intro h
    simpa only [h] using sample_cell p u
  · intro h
    exact cell_unique p u.val (sample p u) i (sample_cell p u) h

theorem sample_positive (p : FiniteLaw (Fin n)) (u : Seed) :
    0 < p.mass (sample p u) := by
  have h := sample_cell p u
  have hl := interval_length p (sample p u)
  linarith

/-- Every positive cell is reached at its LEFT endpoint, so endpoints never
require an exceptional null set. Zero-mass cells have empty fibers. -/
theorem sample_surjective_on_support (p : FiniteLaw (Fin n)) (i : Fin n)
    (hi : 0 < p.mass i) : ∃ u : Seed,sample p u=i := by
  have h0 : 0 ≤ lower p i := prefix_nonneg p i.val
  have hlen := interval_length p i
  have hupper : upper p i ≤ 1 := prefix_le_one p (i.val+1)
  have hlt : lower p i < 1 := by linarith
  refine ⟨⟨lower p i,h0,hlt⟩,?_⟩
  exact (sample_eq_iff p _ i).mpr ⟨le_rfl,by linarith⟩

theorem sample_range_iff (p : FiniteLaw (Fin n)) (i : Fin n) :
    (∃ u : Seed,sample p u=i) ↔ 0 < p.mass i := by
  constructor
  · rintro ⟨u,rfl⟩
    exact sample_positive p u
  · exact sample_surjective_on_support p i

theorem fiber_eq_interval (p : FiniteLaw (Fin n)) (i : Fin n) :
    {u : Seed | sample p u=i}=
      (Subtype.val : Seed → ℝ) ⁻¹' Set.Ico (lower p i) (upper p i) := by
  ext u
  exact sample_eq_iff p u i

theorem fiber_image (p : FiniteLaw (Fin n)) (i : Fin n) :
    (Subtype.val : Seed → ℝ) '' {u : Seed | sample p u=i}=
      Set.Ico (lower p i) (upper p i) := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact (sample_eq_iff p u i).mp hu
  · intro hx
    have h0 : 0 ≤ x := le_trans (prefix_nonneg p i.val) hx.1
    have h1 : x < 1 := lt_of_lt_of_le hx.2 (prefix_le_one p (i.val+1))
    refine ⟨⟨x,h0,h1⟩,?_,rfl⟩
    exact (sample_eq_iff p _ i).mpr hx

theorem measurable_sample (p : FiniteLaw (Fin n)) : Measurable (sample p) := by
  apply measurable_to_countable'
  intro i
  change MeasurableSet {u : Seed | sample p u=i}
  rw [fiber_eq_interval]
  exact measurableSet_Ico.preimage measurable_subtype_coe

/-- Ordinary Lebesgue probability on [0,1), without renormalization. -/
theorem seedMeasure_univ : seedMeasure Set.univ=1 := by
  rw [seedMeasure,comap_subtype_coe_apply measurableSet_Ico]
  simp only [Set.image_univ,Subtype.range_coe]
  change volume (Set.Ico (0 : ℝ) 1)=1
  norm_num [Real.volume_Ico]

instance seedMeasure_probability : IsProbabilityMeasure seedMeasure where
  measure_univ := seedMeasure_univ

/-- Exact finite law under the ONE shared uniform seed. -/
theorem fiber_measure (p : FiniteLaw (Fin n)) (i : Fin n) :
    seedMeasure {u : Seed | sample p u=i}=ENNReal.ofReal (p.mass i) := by
  rw [seedMeasure,comap_subtype_coe_apply measurableSet_Ico,
    fiber_image,Real.volume_Ico,interval_length]

theorem fiber_real_measure (p : FiniteLaw (Fin n)) (i : Fin n) :
    (seedMeasure {u : Seed | sample p u=i}).toReal=p.mass i := by
  rw [fiber_measure,ENNReal.toReal_ofReal (p.nonneg i)]

end SixBirdsBH.P3FiniteIntervalSampler
