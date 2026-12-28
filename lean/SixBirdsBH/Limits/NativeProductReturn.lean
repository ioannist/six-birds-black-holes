import SixBirdsBH.Limits.NativeEscapeApplicability
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic

/-! Probability space of the actual chronological gate product in the escape bound. -/
set_option autoImplicit false
noncomputable section
namespace SixBirdsBH.Limits.NativeProductReturn
open MeasureTheory ProbabilityTheory NativeWordSource NativeEscapeApplicability EarlyClassical
open SixBirdsBH.Evaporation SixBirdsBH.Decoding
open scoped ENNReal
variable {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
local instance : MeasurableSpace (NativeLetter W) := ⊤

def letterMeasure (W : Type*) [Fintype W] [DecidableEq W] [Nonempty W] : Measure (NativeLetter W) :=
  (PMF.uniformOfFintype (NativeLetter W)).toMeasure

local instance : IsProbabilityMeasure (letterMeasure W) := PMF.toMeasure.isProbabilityMeasure _

def words (W : Type*) [Fintype W] [DecidableEq W] [Nonempty W] (L : ℕ) :
    Measure (NativeWord W L) := Measure.pi (fun _ : Fin L => letterMeasure W)

private theorem letter_atom (x : NativeLetter W) :
    letterMeasure W {x} = ENNReal.ofReal ((nativeLetterLaw W).mass x) := by
  rw [letterMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  change _ = ENNReal.ofReal ((Fintype.card (NativeLetter W) : ℝ)⁻¹)
  rw [ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]

theorem word_atom {L : ℕ} (w : NativeWord W L) :
    words W L {w} = ENNReal.ofReal ((nativeWordLaw W L).mass w) := by
  rw [words, Measure.pi_singleton, native_word_iid_mass, ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i hi
    exact letter_atom _
  · intro i hi
    exact (nativeLetterLaw W).nonneg _

private theorem finite_event {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (μ : Measure S) (p : FiniteLaw S) (hp : ∀ s, μ {s} = ENNReal.ofReal (p.mass s)) (P : S → Prop) :
    μ {s | P s} = ENNReal.ofReal (eventMass p P) := by
  classical
  let s := Finset.univ.filter P
  have he : (↑s : Set S) = {w | P w} := by ext w; simp [s]
  rw [← he, ← sum_measure_singleton]
  simp_rw [hp]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => p.nonneg w)]
  congr 1
  simp [s, Finset.sum_filter, eventMass]

theorem word_event {L : ℕ} (P : NativeWord W L → Prop) :
    words W L {w | P w} = ENNReal.ofReal (eventMass (nativeWordLaw W L) P) :=
  finite_event _ _ word_atom P

theorem independent_letters {L : ℕ} (hW : 4 ≤ Fintype.card W)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Basis W) ℂ)] :
    iIndepFun (fun (i : Fin L) (w : NativeWord W L) => nativeLetterSU hW (w i.rev)) (words W L) := by
  have hi : iIndepFun (fun (i : Fin L) (w : NativeWord W L) => nativeLetterSU hW (w i)) (words W L) :=
    iIndepFun_pi (fun i => (measurable_of_countable (nativeLetterSU hW)).aemeasurable)
  exact iIndepFun.precomp Fin.rev_injective hi

/-- The probability of each algebraic-coset candidate on one slot uses the
original labelled law, including possible coincidences of matrix images. -/
theorem coset_probability {L : ℕ} (hW : 4 ≤ Fintype.card W) (i : Fin L)
    (H : Subgroup (Matrix.specialUnitaryGroup (Basis W) ℂ))
    (hclosed : IsClosed (H : Set (Matrix.specialUnitaryGroup (Basis W) ℂ))) (hproper : H ≠ ⊤)
    (g : Matrix.specialUnitaryGroup (Basis W) ℂ) :
    words W L {w | nativeLetterSU hW (w i.rev) ∈ (fun h => g * h) '' (H : Set _)} ≤
      ENNReal.ofReal (1 - ((Fintype.card W * (Fintype.card W + 2) : ℕ) : ℝ)⁻¹) := by
  let P (a : NativeLetter W) := nativeLetterSU hW a ∈ (fun h => g * h) '' (H : Set _)
  have he := (measurePreserving_eval (fun _ : Fin L => letterMeasure W) i.rev).measure_preimage
    (s := {a | P a}) (MeasurableSet.of_discrete.nullMeasurableSet)
  calc
    _ = letterMeasure W {a | P a} := he
    _ = ENNReal.ofReal (eventMass (nativeLetterLaw W) P) := finite_event _ _ letter_atom P
    _ ≤ _ := ENNReal.ofReal_le_ofReal (native_letter_coset_defect hW H hclosed hproper g)

omit [Nonempty W] in
private theorem list_product (hW : 4 ≤ Fintype.card W) (w : List (NativeLetter W)) :
    (((w.map (nativeLetterSU hW)).reverse.prod : Matrix.specialUnitaryGroup (Basis W) ℂ) : Matrix (Basis W) (Basis W) ℂ) =
      nativeListMatrix w := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    change _ * g.matrix = nativeListMatrix w * g.matrix
    rw [ih]

omit [Nonempty W] in
theorem chronological_product {L : ℕ} (hW : 4 ≤ Fintype.card W) (w : NativeWord W L) :
    (((List.ofFn (fun (i : Fin L) => nativeLetterSU hW (w i.rev))).prod : Matrix.specialUnitaryGroup (Basis W) ℂ) : Matrix (Basis W) (Basis W) ℂ) = nativeWordMatrix w := by
  have he : List.ofFn (fun (i : Fin L) => nativeLetterSU hW (w i.rev)) =
      ((List.ofFn w).map (nativeLetterSU hW)).reverse := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem_reverse, Fin.rev]
      congr 2
      apply Fin.ext
      dsimp
      omega
  rw [he]
  exact list_product hW (List.ofFn w)

/-- Exact event transport for every subset of matrices on the labelled source,
in particular for polynomial zero sets. Independence applies to precisely the
group factors in this ordered product. -/
theorem product_event {L : ℕ} (hW : 4 ≤ Fintype.card W)
    (V : Set (Matrix (Basis W) (Basis W) ℂ)) :
    words W L {w | (((List.ofFn (fun (i : Fin L) => nativeLetterSU hW (w i.rev))).prod :
      Matrix.specialUnitaryGroup (Basis W) ℂ) : Matrix (Basis W) (Basis W) ℂ) ∈ V} =
      ENNReal.ofReal (eventMass (nativeWordLaw W L) (fun w => nativeWordMatrix w ∈ V)) := by
  simp_rw [chronological_product]
  exact word_event _

/-- The probability in the published product bound is the real-valued event
mass required by the original quartic consumer. -/
theorem quartic_event {L : ℕ} (hW : 4 ≤ Fintype.card W)
    (p : NativeCutPolynomials.Polynomial (Basis W)) :
    (words W L {w | MvPolynomial.eval (NativeCutPolynomials.coordinates
      (((List.ofFn (fun (i : Fin L) => nativeLetterSU hW (w i.rev))).prod :
        Matrix.specialUnitaryGroup (Basis W) ℂ) : Matrix (Basis W) (Basis W) ℂ)) p = 0}).toReal =
    eventMass (nativeWordLaw W L) (fun w => MvPolynomial.eval
      (NativeCutPolynomials.coordinates (nativeWordMatrix w)) p = 0) := by
  simp_rw [chronological_product]
  rw [word_event (fun w : NativeWord W L =>
    MvPolynomial.eval (NativeCutPolynomials.coordinates (nativeWordMatrix w)) p = 0)]
  apply ENNReal.toReal_ofReal
  classical
  unfold eventMass
  apply Finset.sum_nonneg
  intro w _
  split
  · exact (nativeWordLaw W L).nonneg w
  · exact le_rfl

#print axioms word_atom
#print axioms word_event
#print axioms independent_letters
#print axioms coset_probability
#print axioms chronological_product
#print axioms product_event
#print axioms quartic_event

end SixBirdsBH.Limits.NativeProductReturn
