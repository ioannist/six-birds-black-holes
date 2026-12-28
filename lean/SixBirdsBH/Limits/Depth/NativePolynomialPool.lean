import SixBirdsBH.Limits.NativeEscapeBudget
import SixBirdsBH.Limits.UniformPurity.Profile

/-!
Finite fixed-decoder polynomial avoidance on the ACTUAL native word/history
law. The independent universal QuarticEscapeInput is carried unchanged.
Each pool member has its own earned proper polynomial; the finite union does
not count targets on a common carrier or assume a design-hardness principle.
-/

noncomputable section
open scoped BigOperators Matrix

namespace SixBirdsBH.Limits.Depth.NativePolynomialPool
attribute [local instance] Classical.propDecidable

open SixBirdsQGGR SixBirdsBH.Evaporation
open NativeWordSource NativeCutPolynomials NativePolynomialTranslate
open NativeEscapeBudget NativeAlgebraicLoci
open EarlyClassical UniformPurity

variable {W C : Type*} [Fintype W] [DecidableEq W] [Nonempty W] [Fintype C]
  {n : ℕ}

def ProperOnSU (p : Polynomial (Basis W)) : Prop :=
  ∃ U : Matrix.specialUnitaryGroup (Basis W) ℂ,
    MvPolynomial.eval (coordinates (U : CMatrix (Basis W) (Basis W))) p ≠ 0

theorem proper_leftTranslate (p : Polynomial (Basis W))
    (hp : ProperOnSU p) (T : CMatrix (Basis W) (Basis W))
    (hT : IsEncoding T) (hdetT : Matrix.det T = 1) :
    ProperOnSU (leftTranslate T p) := by
  obtain ⟨U,hU⟩ := hp
  have hUi : IsEncoding (U : CMatrix (Basis W) (Basis W)) :=
    Matrix.mem_unitaryGroup_iff'.mp U.property.1
  obtain ⟨V,hVi,hVd,hV⟩ := translated_proper_on_special_isometries
    T (U : CMatrix (Basis W) (Basis W)) p hT hUi hdetT U.property.2 hU
  refine ⟨⟨V,?_⟩,hV⟩
  exact ⟨Matrix.mem_unitaryGroup_iff'.mpr hVi,hVd⟩

/-- Literal finite union over a pool of code-specific proper zero loci. -/
theorem native_word_pool_bound (L : ℕ) (B decay : ℝ)
    (p : C → Polynomial (Basis W)) (hdeg : ∀ c, (p c).totalDegree ≤ 4)
    (hproper : ∀ c, ProperOnSU (p c))
    (hEscape : QuarticEscapeInput W L B decay) :
    eventMass (nativeWordLaw W L) (fun u => ∃ c,
      MvPolynomial.eval (coordinates (nativeWordMatrix u)) (p c) = 0) ≤
      (Fintype.card C : ℝ) * escapeRate W L B decay := by
  apply (RecoveryFailure.finite_union_bound (nativeWordLaw W L)
    (fun u c => MvPolynomial.eval (coordinates (nativeWordMatrix u)) (p c) = 0)).trans
  calc
    _ ≤ ∑ _c : C, escapeRate W L B decay :=
      Finset.sum_le_sum (fun c _ => hEscape (p c) (hdeg c) (hproper c))
    _ = _ := by simp

/-- A complete suffix is conditioned once, for all fixed code candidates. -/
theorem fixed_suffix_pool_bound (order : W ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (s : NativeSuffix order depth) (t : ℕ)
    (hW : 4 ≤ Fintype.card W) (B decay : ℝ)
    (p : C → Polynomial (Basis W)) (hdeg : ∀ c, (p c).totalDegree ≤ 4)
    (hproper : ∀ c, ProperOnSU (p c))
    (hEscape : QuarticEscapeInput W L B decay) :
    eventMass (nativeWordLaw W L) (fun u => ∃ c,
      MvPolynomial.eval (coordinates
        (nativeListMatrix (nativeTailPrefix order s t) * nativeWordMatrix u)) (p c) = 0) ≤
      (Fintype.card C : ℝ) * escapeRate W L B decay := by
  let T := nativeListMatrix (nativeTailPrefix order s t)
  have ht : IsEncoding T := native_list_isometry _
  have hd : Matrix.det T = 1 := native_word_determinant hW _
  have h := native_word_pool_bound L B decay (fun c => leftTranslate T (p c))
    (fun c => (leftTranslate_degree T (p c)).trans (hdeg c))
    (fun c => proper_leftTranslate (p c) (hproper c) T ht hd) hEscape
  simpa only [eval_leftTranslate] using h

theorem history_event_disintegration (order : W ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (P : NativeHistory order L depth → Prop) :
    eventMass (nativeHistoryLaw order L depth) P =
      ∑ s : NativeSuffix order depth, (nativeSuffixLaw order depth).mass s *
        eventMass (nativeWordLaw W L) (fun u => P (u,s)) := by
  have h := native_history_average order L depth (fun x => if P x then (1 : ℝ) else 0)
  simpa only [eventMass, mul_ite, mul_one, mul_zero] using h

/-- The actual retained-prefix event, after averaging the original suffix
law. There is no union over suffix words or independent cut redraw. -/
theorem native_history_pool_bound (order : W ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (t : ℕ) (ht : 0 < t)
    (hW : 4 ≤ Fintype.card W) (B decay : ℝ)
    (p : C → Polynomial (Basis W)) (hdeg : ∀ c, (p c).totalDegree ≤ 4)
    (hproper : ∀ c, ProperOnSU (p c))
    (hEscape : QuarticEscapeInput W L B decay) :
    eventMass (nativeHistoryLaw order L depth) (fun h => ∃ c,
      MvPolynomial.eval (coordinates ((nativeSampledSchedule order h).prefixMatrix t)) (p c) = 0) ≤
      (Fintype.card C : ℝ) * escapeRate W L B decay := by
  rw [history_event_disintegration]
  calc
    _ ≤ ∑ s : NativeSuffix order depth, (nativeSuffixLaw order depth).mass s *
        ((Fintype.card C : ℝ) * escapeRate W L B decay) := by
      apply Finset.sum_le_sum
      intro s _
      apply mul_le_mul_of_nonneg_left _ ((nativeSuffixLaw order depth).nonneg s)
      have hf := fixed_suffix_pool_bound order L depth s t hW B decay p hdeg hproper hEscape
      convert hf using 1
      congr 1
      funext u
      simp only [native_sampled_positive_prefix order (u,s) t ht]
    _ = _ := by rw [← Finset.sum_mul, (nativeSuffixLaw order depth).total, one_mul]

/-- Return a code success event through an earned code-polynomial necessity.
The actual language/source construction supplies this implication later. -/
theorem native_success_pool_bound (order : W ≃ Fin (n+1))
    (L : ℕ) (depth : Fin n → ℕ) (t : ℕ) (ht : 0 < t)
    (hW : 4 ≤ Fintype.card W) (B decay : ℝ)
    (p : C → Polynomial (Basis W)) (hdeg : ∀ c, (p c).totalDegree ≤ 4)
    (hproper : ∀ c, ProperOnSU (p c))
    (success : NativeHistory order L depth → C → Prop)
    (hzero : ∀ h c, success h c →
      MvPolynomial.eval (coordinates ((nativeSampledSchedule order h).prefixMatrix t)) (p c) = 0)
    (hEscape : QuarticEscapeInput W L B decay) :
    eventMass (nativeHistoryLaw order L depth) (fun h => ∃ c, success h c) ≤
      (Fintype.card C : ℝ) * escapeRate W L B decay := by
  exact (finite_event_mass_mono (nativeHistoryLaw order L depth) _ _ (fun h hs => by
    obtain ⟨c,hc⟩ := hs
    exact ⟨c,hzero h c hc⟩)).trans
    (native_history_pool_bound order L depth t ht hW B decay p hdeg hproper hEscape)

#print axioms proper_leftTranslate
#print axioms native_word_pool_bound
#print axioms fixed_suffix_pool_bound
#print axioms history_event_disintegration
#print axioms native_history_pool_bound
#print axioms native_success_pool_bound

end SixBirdsBH.Limits.Depth.NativePolynomialPool
