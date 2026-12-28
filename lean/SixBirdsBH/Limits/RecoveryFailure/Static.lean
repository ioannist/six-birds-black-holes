import SixBirdsBH.Limits.RecoveryFailure.Counts

/-! UNCHECKED until focused receipt. Actual finite-law bad-input union bounds,
with independent coordinate indexing and no moment/probability premise. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.RecoveryFailure
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Limits.EarlyClassical
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Explicit empty-physical-carrier branch. The rational formula is used only
at positive physical size, never to normalize an empty nonzero-label carrier. -/
def complementFraction (A : Finset W) : ℝ :=
  if Fintype.card W=0 then 0 else
    ((4^(Fintype.card W-A.card)-1 : ℕ) : ℝ)/((4^Fintype.card W-1 : ℕ) : ℝ)

theorem actual_nonzero_complement_probability (v : BinaryLabel W) (hv:v≠0) (A : Finset W) :
    eventMass (uniformChannelLaw (W:=W)) (fun C=>labelImage C v∈zeroOn A)=complementFraction A := by
  have hW : Nonempty W := by
    by_contra h
    apply hv
    apply Prod.ext <;> funext w <;> exact (h ⟨w⟩).elim
  have hn : Fintype.card W≠0 := Nat.ne_of_gt (Fintype.card_pos_iff.mpr hW)
  rw [complementFraction,if_neg hn]
  have h := actual_single_support_probability (⟨v,hv⟩ : NonzeroLabel W) Aᶜ
  simpa only [supportedOn,compl_compl,Finset.card_compl] using h

section FiniteProbability
variable {T I : Type*} [Fintype T] [Fintype I]

theorem event_mass_nonneg (μ : FiniteLaw T) (P : T→Prop) : 0≤eventMass μ P := by
  unfold eventMass
  exact Finset.sum_nonneg (fun x _=>by split_ifs <;> first | exact μ.nonneg x | exact le_rfl)

theorem event_mass_le_one (μ : FiniteLaw T) (P : T→Prop) : eventMass μ P≤1 := by
  rw [←μ.total]
  unfold eventMass
  apply Finset.sum_le_sum
  intro x _
  by_cases h:P x
  · simp [h]
  · simpa [h] using μ.nonneg x

/-- No independence of bad-label events is assumed, and I may be empty. -/
theorem finite_union_bound (μ : FiniteLaw T) (E : T→I→Prop) :
    eventMass μ (fun x=>∃i,E x i)≤∑i,eventMass μ (fun x=>E x i) := by
  have point (x : T) : (if ∃i,E x i then μ.mass x else 0)≤
      ∑i,if E x i then μ.mass x else 0 := by
    by_cases h:∃i,E x i
    · obtain ⟨i,hi⟩ := h
      rw [if_pos (show ∃j,E x j from ⟨i,hi⟩)]
      have h := Finset.single_le_sum (f:=fun j : I=>if E x j then μ.mass x else 0)
        (fun j _=>by dsimp only; split_ifs <;> first | exact μ.nonneg x | exact le_rfl) (Finset.mem_univ i)
      simpa only [if_pos hi] using h
    · rw [if_neg h]
      exact Finset.sum_nonneg (fun i _=>by split_ifs <;> first | exact μ.nonneg x | exact le_rfl)
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : ∃i,E x i
  · simpa only [if_pos h] using point x
  · simpa only [if_neg h] using point x
end FiniteProbability

variable {D F Z : Type*} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]

def BadQEvent (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (A : Finset (ClassicalWires D F Z)) : Prop :=
  ∃v : BadInputQ D F Z,labelImage C v.val∈zeroOn A

def BadCEvent (C : PhysicalNormalizerChannel (ClassicalWires D F Z))
    (A : Finset (ClassicalWires D F Z)) : Prop :=
  ∃v : BadInputC D F Z,labelImage C v.val∈zeroOn A

theorem static_badQ_upper (A : Finset (ClassicalWires D F Z)) :
    eventMass uniformChannelLaw (fun C=>BadQEvent C A)≤
      min 1 ((Fintype.card (BadInputQ D F Z) : ℝ)*complementFraction A) := by
  have hu := finite_union_bound uniformChannelLaw
    (fun (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) (v : BadInputQ D F Z)=>
      labelImage C v.val∈zeroOn A)
  have each (v : BadInputQ D F Z) : eventMass uniformChannelLaw
      (fun C=>labelImage C v.val∈zeroOn A)=complementFraction A :=
    actual_nonzero_complement_probability v.val (badQ_nonzero v.val v.property) A
  simp_rw [each] at hu
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hu
  exact le_min (event_mass_le_one _ _) hu

theorem static_badC_upper (A : Finset (ClassicalWires D F Z)) :
    eventMass uniformChannelLaw (fun C=>BadCEvent C A)≤
      min 1 ((Fintype.card (BadInputC D F Z) : ℝ)*complementFraction A) := by
  have hu := finite_union_bound uniformChannelLaw
    (fun (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) (v : BadInputC D F Z)=>
      labelImage C v.val∈zeroOn A)
  have each (v : BadInputC D F Z) : eventMass uniformChannelLaw
      (fun C=>labelImage C v.val∈zeroOn A)=complementFraction A :=
    actual_nonzero_complement_probability v.val (badC_nonzero v.val v.property) A
  simp_rw [each] at hu
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hu
  exact le_min (event_mass_le_one _ _) hu

theorem static_no_diary_failures [IsEmpty D] (A : Finset (ClassicalWires D F Z)) :
    eventMass uniformChannelLaw (fun C=>BadQEvent C A)=0 ∧
      eventMass uniformChannelLaw (fun C=>BadCEvent C A)=0 := by
  have hq := static_badQ_upper A
  have hc := static_badC_upper A
  rw [(no_diary_bad_counts (D:=D) (F:=F) (Z:=Z)).1] at hq
  rw [(no_diary_bad_counts (D:=D) (F:=F) (Z:=Z)).2] at hc
  norm_num at hq hc
  exact ⟨le_antisymm hq (event_mass_nonneg _ _),le_antisymm hc (event_mass_nonneg _ _)⟩

theorem static_full_access_failures :
    eventMass uniformChannelLaw (fun C=>BadQEvent (D:=D) (F:=F) (Z:=Z) C Finset.univ)=0 ∧
      eventMass uniformChannelLaw (fun C=>BadCEvent (D:=D) (F:=F) (Z:=Z) C Finset.univ)=0 := by
  have hf : complementFraction (Finset.univ : Finset (ClassicalWires D F Z))=0 := by
    unfold complementFraction
    split_ifs <;> simp
  have hq := static_badQ_upper (Finset.univ : Finset (ClassicalWires D F Z))
  have hc := static_badC_upper (Finset.univ : Finset (ClassicalWires D F Z))
  rw [hf] at hq hc
  norm_num at hq hc
  exact ⟨le_antisymm hq (event_mass_nonneg _ _),le_antisymm hc (event_mass_nonneg _ _)⟩

#print axioms actual_nonzero_complement_probability
#print axioms finite_union_bound
#print axioms static_badQ_upper
#print axioms static_badC_upper
#print axioms static_no_diary_failures
#print axioms static_full_access_failures
end SixBirdsBH.Limits.RecoveryFailure
