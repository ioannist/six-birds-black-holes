import SixBirdsBH.Limits.NativeEscapeEndToEnd

/-! No limiting argument on probability laws is required for the native
catalogue. This file gives two entrances to the identical finite theorem,
using BB (1.2) or just the finite-support step (7.3) with its sharper
dimension exponent. Even a factor two loss on the latter suffices. -/
noncomputable section
namespace SixBirdsBH.Limits.NativeEscapeFinite
open SixBirdsBH.Evaporation SixBirdsBH.Decoding
open NativeEscapeBeckerBreuillard NativeEscapeLength NativeEscapeSource NativeDegree
open NativeEscapeBudget EarlyClassical NativeWordSource NativeJointProfile NativeSaturationProfile
open NativeEscapeRealApplication NativeEscapePublishedReturn
open Depth.NativeDepthReturn Depth.NativeDepthThreshold
open Filter
open scoped Topology

open MeasureTheory ProbabilityTheory NativeEscapeRealification

/-- The domain used from BB v1, Theorem 1.3. We only need finite source
spaces and loci with dimension strictly below the ambient coordinate count. -/
def FiniteLaw (d : Type) [Fintype d] [DecidableEq d] (ε' : ℝ) : Prop :=
  ∀ {J G R : Type} [Fintype J] [Group G] [Group R] [TopologicalSpace R]
    (x : R → J → ℝ) (z : G → J → ℂ) (V : Set (J → ℂ)) (E : (J → ℂ) →ₗ[ℂ] Matrix d d ℂ),
    Presentation x z V E →
    ∀ {Ω : Type} [Finite Ω] [MeasurableSpace Ω] [MeasurableSpace R] [BorelSpace R]
      (μ : ProbabilityMeasure Ω) {L : ℕ} (_ : 0 < L) (X : Fin L → Ω → R),
      (∀ i, Measurable (X i)) → iIndepFun X (μ : Measure Ω) →
      ∀ (Y : Set R) (A : Set (J → ℂ)) (e : ℕ),
        Y ≠ Set.univ → Locus x V Y A → Degree (frame E) A e →
        dimension A + 1 ≤ (Fintype.card d)^2 →
        (μ : Measure Ω).real {ω | (List.ofFn (fun i => X i ω)).prod ∈ Y} ≤
          Real.sqrt (1 + (dimension A : ℝ)) * (e : ℝ) *
            Real.exp (-(ε' / 4^((Fintype.card d)^2)) * ∑ i, defect x (μ : Measure Ω) (X i))

/-- BB §7.1 (7.3). The coefficient is on the dimension of the locus. -/
def BB73 (d : Type) [Fintype d] [DecidableEq d] (ε' : ℝ) : Prop :=
  ∀ {J G R : Type} [Fintype J] [Group G] [Group R] [TopologicalSpace R]
    (x : R → J → ℝ) (z : G → J → ℂ) (V : Set (J → ℂ)) (E : (J → ℂ) →ₗ[ℂ] Matrix d d ℂ),
    Presentation x z V E →
    ∀ {Ω : Type} [Finite Ω] [MeasurableSpace Ω] [MeasurableSpace R] [BorelSpace R]
      (μ : ProbabilityMeasure Ω) {L : ℕ} (_ : 0 < L) (X : Fin L → Ω → R),
      (∀ i, Measurable (X i)) → iIndepFun X (μ : Measure Ω) →
      ∀ (Y : Set R) (A : Set (J → ℂ)) (e : ℕ),
        Y ≠ Set.univ → Locus x V Y A → Degree (frame E) A e →
        (μ : Measure Ω).real {ω | (List.ofFn (fun i => X i ω)).prod ∈ Y} ≤
          Real.sqrt (1 + (dimension A : ℝ)) * (e : ℝ) *
            Real.exp (-(ε' / 4^(dimension A)) * ∑ i, defect x (μ : Measure Ω) (X i))

private theorem defect_nonneg {J R Ω : Type} [Group R] [MeasurableSpace Ω]
    (x : R → J → ℝ) (μ : ProbabilityMeasure Ω) (X : Ω → R) :
    0 ≤ defect x (μ : Measure Ω) X := by
  apply sub_nonneg.mpr
  refine Real.sSup_le ?_ zero_le_one
  rintro t ⟨H,_,_,g,rfl⟩
  exact measureReal_le_one

/-- The original ambient exponent absorbs even half the stated coefficient
in (7.3), uniformly for the whole width range. -/
theorem from_section_seven {d : Type} [Fintype d] [DecidableEq d] {ε' b : ℝ}
    (hε : 0 < ε') (hb : ε'/2 ≤ b) (law : BB73 d b) : FiniteLaw d ε' := by
  intro J G R _ _ _ _ x z V E h Ω _ _ _ _ μ L hL X hm hi Y A e hy ha he hc
  refine (law _ _ _ _ h μ hL X hm hi Y A e hy ha he).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  refine mul_le_mul_of_nonneg_right (neg_le_neg ?_)
    (Finset.sum_nonneg fun i _ => defect_nonneg x μ (X i))
  have hs : (4:ℝ)^(dimension A+1) ≤ 4^((Fintype.card d)^2) :=
    pow_le_pow_right₀ (by norm_num) hc
  exact (div_le_div_of_nonneg_left hε.le (by positivity) hs).trans (by
    rw [pow_succ, div_mul_eq_div_div_swap]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity))

structure FiniteSource where
  gap : ℕ → ℝ
  positive : ∀ d, 0 < d → 0 < gap d
  law : ∀ (d : Type) [Fintype d] [DecidableEq d], 0 < Fintype.card d →
    FiniteLaw d ((gap (Fintype.card d))^2 / 2)
  degrees : SectionThree
  bezout : BB71

def epsilon (bb : FiniteSource) (W : Type) [Fintype W] :=
  (bb.gap (2 * 2^Fintype.card W))^2 / 2

theorem epsilon_pos (bb : FiniteSource) (W : Type) [Fintype W] : 0 < epsilon bb W :=
  div_pos (sq_pos_of_pos (bb.positive _ (by positivity))) (by norm_num)

variable (bb : FiniteSource)

def from_published (pub : NativeEscapeEndToEnd.Published) : FiniteSource where
  gap := pub.gap
  positive := pub.positive
  degrees := pub.degrees
  bezout := pub.bezout
  law := by
    intro d _ _ hd J G R _ _ _ _ x z V E h Ω _ _ _ _ μ L hL X hm hi Y A e hy ha he _
    exact pub.law d hd x z V E h μ hL X hm hi Y A e hy ha he

theorem specialize_group {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {ε' : ℝ} (law : FiniteLaw (ι ⊕ ι) ε') : FiniteEscape ι ε' := by
  intro Ω _ _ _ _ μ L hL X hm hi V A e hv ha hd
  have hc : dimension A + 1 ≤ Fintype.card (ι ⊕ ι)^2 := by
    change affineDimension A + 1 ≤ _
    rw [Fintype.card_sum]
    have hn := Fintype.card_pos (α:=ι)
    nlinarith [affineDimension_cap A]
  have h := law _ _ _ _ recognition μ hL X hm hi V A e hv ha ((degree_iff A e).mpr hd) hc
  rw [Fintype.card_sum, ← two_mul] at h
  exact h

theorem specialized (W : Type) [Fintype W] [DecidableEq W] :
    FiniteEscape (Basis W) (epsilon bb W) := by
  apply specialize_group
  have he : Fintype.card (Basis W ⊕ Basis W) = 2 * 2^Fintype.card W := by
    simp [Basis, two_mul]
  unfold epsilon
  rw [← he]
  intro J G R _ _ _ _ x z V E
  exact bb.law (Basis W ⊕ Basis W) (by rw [he]; positivity) x z V E

theorem quartic (W : Type) [Fintype W] [DecidableEq W] [Nonempty W]
    (hW : 4 ≤ Fintype.card W) (L : ℕ) :
    QuarticEscapeInput W L (B W) (decay (Basis W) (epsilon bb W)) :=
  quartic_from_finite_escape hW L (epsilon_pos bb W) (specialized bb W)
    (nativeGeometry _ bb.degrees bb.bezout)

variable {D F Z : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
variable {n : ℕ} (order : ClassicalWires D F Z ≃ Fin (n+1))
local notation "W" => ClassicalWires D F Z

theorem clocks {L : ℕ} {depth : Fin n → ℕ} (p : D) (hW : 4 ≤ Fintype.card W)
    (hL : sufficientLength (n+1) (B W) (decay (Basis W) (epsilon bb W)) ≤ L) :
    eventMass (nativeHistoryLaw order L depth) (fun h => ¬PhysicalReturn order h) ≤
      Real.exp (-((n+1 : ℕ) : ℝ)) :=
  native_failure_at_sufficient_length order p hW _ _ (zero_lt_one.trans_le (B_ge_one W))
    (div_pos (epsilon_pos bb W) (by positivity)) (quartic bb W hW L) hL

theorem decoder (L : ℕ) (depth : Fin n → ℕ) (cap : ℕ)
    (p : D) (hW : 4 ≤ Fintype.card W)
    (hL : requiredDecoderDepth W D cap (B W) (decay (Basis W) (epsilon bb W)) ≤ L) :
    eventMass (nativeHistoryLaw order L depth)
      (fun h => ∃ c : CoherentCircuit.Code W D cap (scramblingBudget W), TerminalSuccess order h c) ≤
      Real.exp (-(Fintype.card W : ℝ)) :=
  terminal_scrambling_budget_probability order L depth cap p hW _ _ (B_ge_one W)
    (div_pos (epsilon_pos bb W) (by positivity)) hL (quartic bb W hW L)

theorem joint (j : ℕ) (hj : 0 < j) (depth : Fin n → ℕ) (p : D) (w : ℕ)
    (hN : 4 ≤ n+1) :
    catalogueJointFailureProbability j hj order (B W) (decay (Basis W) (epsilon bb W)) depth
      (profileRadius (n+1) (Fintype.card D) w) ≤ jointFailureBill j (n+1) w :=
  by
    have hw : 4 ≤ Fintype.card W := by
      rw [Fintype.card_congr order, Fintype.card_fin]
      exact hN
    exact catalogue_joint_finite_radius j hj order _ _ depth p w hN (B_ge_one W)
      (div_pos (epsilon_pos bb W) (by positivity)) (quartic bb W hw _)

section GrowingFamilies

variable {Formation Padding : ℕ → Type} [∀ r, Fintype (Formation r)] [∀ r, DecidableEq (Formation r)]
  [∀ r, Fintype (Padding r)] [∀ r, DecidableEq (Padding r)]

theorem joint_convergence (j : ℕ) (hj : 0 < j) (sizes : ℕ → ℕ)
    (orders : ∀ r, ClassicalWires D (Formation r) (Padding r) ≃ Fin (sizes r+1))
    (depth : ∀ r, Fin (sizes r) → ℕ) (p : D)
    (hN : Tendsto (fun r => sizes r+1) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun r => catalogueJointFailureProbability j hj (orders r)
      (B (ClassicalWires D (Formation r) (Padding r)))
      (decay (Basis (ClassicalWires D (Formation r) (Padding r)))
        (epsilon bb (ClassicalWires D (Formation r) (Padding r)))) (depth r) ε) atTop (𝓝 0) :=
  by
    refine catalogue_joint_failure_convergence j hj sizes orders depth _ _ p hN
      (fun r => B_ge_one (ClassicalWires D (Formation r) (Padding r)))
      (fun r => div_pos (epsilon_pos bb _) (by positivity)) (fun r hr => ?_) ε hε
    refine quartic bb _ ?_ _
    rw [Fintype.card_congr (orders r), Fintype.card_fin]
    exact hr

end GrowingFamilies

#print axioms from_published
#print axioms from_section_seven
#print axioms specialized
#print axioms quartic
#print axioms clocks
#print axioms decoder
#print axioms joint
#print axioms joint_convergence
end SixBirdsBH.Limits.NativeEscapeFinite
