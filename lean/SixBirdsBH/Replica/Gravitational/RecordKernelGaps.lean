import SixBirdsBH.Replica.Gravitational.BohrDarkPlusReturn
import SixBirdsBH.Replica.Gravitational.BohrTaggedMeasurable

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.RecordKernel
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open scoped ComplexOrder MatrixOrder
variable {W I : Type*} [MeasurableSpace W] [Fintype I] [DecidableEq I]
variable {n : ℕ}

/-- Repeated values in an image count once, even as the collisions vary. -/
theorem image_sum {J : Type*} (s : Finset J) (z : J → W → ℝ)
    (hz : ∀ j, Measurable (z j)) (R : W → ℝ → ℝ)
    (hR : ∀ y : W → ℝ, Measurable y → Measurable (fun w => R w (y w))) :
    Measurable (fun w => ∑ y ∈ s.image (fun j => z j w), R w y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let A := {w | z j w ∈ s.image (fun i => z i w)}
    have ha : MeasurableSet A := by
      have he : A = ⋃ i ∈ s, {w | z i w = z j w} := by
        ext w
        simp [A, Finset.mem_image]
      rw [he]
      exact s.measurableSet_biUnion (fun i _ => measurableSet_eq_fun (hz i) (hz j))
    have hm := Measurable.ite (p := fun w => w ∈ A) ha ih ((hR _ (hz j)).add ih)
    convert hm using 1
    ext w
    rw [Finset.image_insert]
    by_cases h : w ∈ A
    · rw [if_pos h, Finset.insert_eq_of_mem h]
    · rw [if_neg h, Finset.sum_insert h]

omit [DecidableEq I] in
theorem gap_sum (E : W → I → ℝ) (hE : Measurable E)
    (R : W → ℝ → ℝ) (hR : ∀ y : W → ℝ, Measurable y → Measurable (fun w => R w (y w))) :
    Measurable (fun w => ∑ y : EmissionFrequency (E w), R w y.val) := by
  have hc (i : I) := (measurable_pi_apply i).comp hE
  have he (w : W) : (∑ y : EmissionFrequency (E w), R w y.val) =
      ∑ y ∈ (Finset.univ : Finset (I × I)).image (fun ij => E w ij.1 - E w ij.2),
        if 0 < y then R w y else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (emissionFrequencies (E w)) (fun _ => Iff.rfl) (R w)).symm
  simp_rw [he]
  exact image_sum (Finset.univ : Finset (I × I)) (fun ij w => E w ij.1 - E w ij.2)
    (fun ij => (hc ij.1).sub (hc ij.2)) (fun w y => if 0 < y then R w y else 0)
    (fun y hy => Measurable.ite (measurableSet_lt measurable_const hy) (hR _ hy) measurable_const)

def mask (p : Fin n → Bool) (x : Fin n → ℝ) (i : Fin n) : Option ℝ :=
  if p i then some (x i) else none

/-- Borel on every chart of the disjoint union of patterns. -/
def Borel (f : (Fin n → Option ℝ) → ℝ) : Prop :=
  ∀ p : Fin n → Bool, Measurable (fun x => f (mask p x))

def Sections (R : W → (Fin n → Option ℝ) → ℝ) : Prop :=
  ∀ (p : Fin n → Bool) (x : W → Fin n → ℝ), Measurable x →
    Measurable (fun w => R w (mask p (x w)))

theorem cons_mask (b : Bool) (z : ℝ) (p : Fin n → Bool) (x : Fin n → ℝ) :
    Fin.cons (if b then some z else none) (mask p x) =
      mask (Fin.cons b p) (Fin.cons z x) := by
  ext i
  cases i using Fin.cases <;> simp [mask]

theorem cons_meas {z : W → ℝ} {x : W → Fin n → ℝ} (hz : Measurable z)
    (hx : Measurable x) : Measurable (fun w => Fin.cons (z w) (x w) : W → Fin (n+1) → ℝ) := by
  refine measurable_pi_lambda _ fun i => ?_
  cases i using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hz
  | succ i => simpa only [Fin.cons_succ] using (measurable_pi_apply i).comp hx

#print axioms image_sum
#print axioms gap_sum
#print axioms cons_mask
#print axioms cons_meas
end SixBirdsBH.Replica.Gravitational.RecordKernel
