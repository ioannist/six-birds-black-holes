import SixBirdsBH.Limits.OrderingSupport
import SixBirdsBH.Limits.OrderingSource

/-! The original one-diary/no-formation recovery mark on ONE final channel.

The functional reads the diary-Z coordinate of the inverse actual channel
image. Its dimension, isotropy and nonzero property are earned. Necessity uses
the actual final-word basis-state equality criterion and the original BOTH-input
catalogue return; sufficiency uses the original physical diary-Z eigenwitness.
No uniform marked-subspace law, orbit count, recovery or rank premise is supplied.
-/
noncomputable section
open scoped Matrix
namespace SixBirdsBH.Limits.OrderingMark
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Decoding.PartialCut
open SixBirdsBH.Evaporation.UniformNormalizerChannels
open SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.OrderingSupport
open SixBirdsBH.Limits.OrderingSource
open SixBirdsBH.Recovery.InputKernel SixBirdsBH.Recovery.InputKernel.Witnesses

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Actual full-Z coordinates, with the inverse recovered from the SAME
injective channel action. In particular no random-subspace model is assumed. -/
def transportedZEquiv (C : PhysicalNormalizerChannel W) :
    (W → ZMod 2) ≃ₗ[ZMod 2] transportedZ C where
  toFun z := ⟨labelImage C (0,z),(mem_transportedZ C _).mpr ⟨z,rfl⟩⟩
  invFun v := ((labelImage C).symm v.val).2
  left_inv z := by simp only [LinearEquiv.symm_apply_apply]
  right_inv v := by
    obtain ⟨z,hz⟩ := (mem_transportedZ C v.val).mp v.property
    apply Subtype.ext
    change labelImage C (0,((labelImage C).symm v.val).2) = v.val
    rw [← hz,LinearEquiv.symm_apply_apply]
  map_add' z w := by
    apply Subtype.ext
    change labelImage C (0,z+w) = labelImage C (0,z)+labelImage C (0,w)
    rw [← map_add]
    congr 1
  map_smul' a z := by
    apply Subtype.ext
    change labelImage C (0,a • z) = a • labelImage C (0,z)
    rw [← map_smul]
    congr 1

theorem transportedZ_finrank (C : PhysicalNormalizerChannel W) :
    Module.finrank (ZMod 2) (transportedZ C) = Fintype.card W := by
  rw [← (transportedZEquiv C).finrank_eq,Module.finrank_fintype_fun_eq_card]

theorem transportedZ_isotropic (C : PhysicalNormalizerChannel W)
    (u : BinaryLabel W) (hu : u ∈ transportedZ C)
    (v : BinaryLabel W) (hv : v ∈ transportedZ C) : labelPairing u v = 0 := by
  obtain ⟨z,rfl⟩ := (mem_transportedZ C u).mp hu
  obtain ⟨w,rfl⟩ := (mem_transportedZ C v).mp hv
  change labelPairing (wordBinary (channelWord C) (0,z))
    (wordBinary (channelWord C) (0,w)) = 0
  rw [wordBinary_pairing]
  simp [labelPairing_apply,dotProduct]

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- The diary-Z coefficient, recovered before any choice of diary input. -/
def diaryFunctional (C : PhysicalNormalizerChannel (EarlyWires Z)) :
    transportedZ C →ₗ[ZMod 2] ZMod 2 where
  toFun v := ((labelImage C).symm v.val).2 (.inl ())
  map_add' u v := congrArg (fun p : BinaryLabel (EarlyWires Z) => p.2 (.inl ()))
    ((labelImage C).symm.map_add u.val v.val)
  map_smul' a v := congrArg (fun p : BinaryLabel (EarlyWires Z) => p.2 (.inl ()))
    ((labelImage C).symm.map_smul a v.val)

theorem diaryFunctional_image (C : PhysicalNormalizerChannel (EarlyWires Z))
    (z : EarlyWires Z → ZMod 2) :
    diaryFunctional C (transportedZEquiv C z) = z (.inl ()) := by
  change ((labelImage C).symm (labelImage C (0,z))).2 (.inl ()) = _
  rw [LinearEquiv.symm_apply_apply]

theorem diaryFunctional_ne_zero (C : PhysicalNormalizerChannel (EarlyWires Z)) :
    diaryFunctional C ≠ 0 := by
  intro he
  have h := congrArg (fun f : transportedZ C →ₗ[ZMod 2] ZMod 2 =>
    f (transportedZEquiv C (Pi.single (.inl ()) 1))) he
  dsimp only at h
  rw [diaryFunctional_image] at h
  simpa using h

variable {n : ℕ} {order : EarlyWires Z ≃ Fin (n+1)}

/-- Restriction of the earned diary functional to the actual radiation-local
part of the actual transported Z space. -/
def radiationFunctional (C : PhysicalNormalizerChannel (EarlyWires Z))
    (c : EvaporationClock (n+1)) :
    ↥(transportedZ C ⊓ supportedOn (radiationSet (order:=order) c)) →ₗ[ZMod 2] ZMod 2 where
  toFun v := diaryFunctional C ⟨v.val,v.property.1⟩
  map_add' u v := by
    change diaryFunctional C (⟨u.val,u.property.1⟩ + ⟨v.val,v.property.1⟩) = _
    exact map_add _ _ _
  map_smul' a v := by
    change diaryFunctional C (a • (⟨v.val,v.property.1⟩ : transportedZ C)) = _
    exact map_smul _ _ _

private theorem radiationFunctional_nonzero_iff
    (C : PhysicalNormalizerChannel (EarlyWires Z)) (c : EvaporationClock (n+1)) :
    radiationFunctional (order:=order) C c ≠ 0 ↔
      ∃ v,radiationFunctional (order:=order) C c v ≠ 0 := by
  constructor
  · intro hf
    by_contra! hn
    apply hf
    ext v
    exact hn v
  · rintro ⟨v,hv⟩ he
    apply hv
    rw [he]
    rfl

private theorem finalAccess_equal_iff_kernel
    (C : PhysicalNormalizerChannel (EarlyWires Z)) (c : EvaporationClock (n+1))
    (d d' : Unit → Bool) (f : Fin 0 → Bool) :
    finalAccess (physicalOrder:=order) C c d f = finalAccess C c d' f ↔
      ∃ v ∈ recoveryKernel (channelWord C) (accessSet (order:=order) c ∅),
        v.1 (.inl ()) = bitValue (d ()) + bitValue (d' ()) := by
  unfold finalAccess classicalConditioned
  rw [CollisionBridge.evolved_basis_equal_iff_input_complement]
  constructor
  · rintro ⟨v,hv,hx⟩
    refine ⟨v,⟨hv,(blank_orthogonal_iff v).mpr ?_⟩,?_⟩
    · intro z
      simpa [classicalFlags,bitValue] using hx (.inr (.inr z))
    · simpa [classicalFlags] using hx (.inl ())
  · rintro ⟨v,hv,hd⟩
    refine ⟨v,hv.1,?_⟩
    intro w
    rcases w with u | (u | z)
    · cases u
      simpa [classicalFlags] using hd
    · exact Fin.elim0 u
    · simpa [classicalFlags,bitValue] using (blank_orthogonal_iff v).mp hv.2 z

private theorem final_noBadC_of_zero
    (tail : SuffixChannels order) (C : PhysicalNormalizerChannel (EarlyWires Z))
    (c : EvaporationClock (n+1))
    (hs : descriptiveBudget (referenceSchedule tail C) c = 0) :
    NoBadC (channelWord C) (accessSet (order:=order) c ∅) := by
  have hsuccess := (descriptiveBudget_zero_iff (referenceSchedule tail C) c).mp hs
  intro v hv u
  cases u
  by_contra hn
  have hone : v.1 (.inl ()) = 1 := by
    rcases FrameSynthesis.bit_cases (v.1 (.inl ())) with h | h
    · exact False.elim (hn h)
    · exact h
  let f : Fin 0 → Bool := Fin.elim0
  have hfinal : finalAccess (physicalOrder:=order) C c (fun _ => false) f =
      finalAccess C c (fun _ => true) f := by
    apply (finalAccess_equal_iff_kernel C c _ _ f).mpr
    exact ⟨v,hv,by simpa [bitValue] using hone⟩
  have h0 := sampled_classical_final_return (referenceInput tail C) tail c (fun _ => false) f
  have h1 := sampled_classical_final_return (referenceInput tail C) tail c (fun _ => true) f
  rw [reference_final] at h0 h1
  have he : classicalAccessDensity (referenceSchedule tail C) c ∅ (fun _ => false) f =
      classicalAccessDensity (referenceSchedule tail C) c ∅ (fun _ => true) f :=
    h0.trans (hfinal.trans h1.symm)
  have hb := hsuccess ((fun _ => false),f) ((fun _ => true),f) he
  have hh := congrFun hb ()
  cases hh

private theorem noBadC_implies_mark
    (C : PhysicalNormalizerChannel (EarlyWires Z)) (c : EvaporationClock (n+1))
    (hn : NoBadC (channelWord C) (accessSet (order:=order) c ∅)) :
    radiationFunctional (order:=order) C c ≠ 0 := by
  obtain ⟨a, ha, s, hs, he⟩ := Submodule.mem_sup.mp
    (noBadC_axis_cleanable (channelWord C) (accessSet (order:=order) c ∅) hn ())
  have ha0 : a.1 = 0 := by
    funext w
    have hh := congrArg (fun v : BinaryLabel (EarlyWires Z) => v.1 w) he
    simpa [hs.1 w, diaryAxis, zLabel] using hh
  have had : a.2 (.inl ()) = 1 := by
    have hh := congrArg (fun v : BinaryLabel (EarlyWires Z) => v.2 (.inl ())) he
    simpa [hs.2.1 (), diaryAxis, zLabel, Pi.single_apply] using hh
  have hsupport : labelImage C a ∈ supportedOn (radiationSet (order:=order) c) := by
    rw [← accessSet_empty (order:=order) c]
    exact ha
  let v : ↥(transportedZ C ⊓ supportedOn (radiationSet (order:=order) c)) :=
    ⟨labelImage C a,⟨(mem_transportedZ C _).mpr
      ⟨a.2, congrArg (labelImage C) (Prod.ext ha0.symm rfl)⟩,hsupport⟩⟩
  apply (radiationFunctional_nonzero_iff C c).mpr
  refine ⟨v,?_⟩
  change ((labelImage C).symm (labelImage C a)).2 (.inl ()) ≠ 0
  rw [LinearEquiv.symm_apply_apply, had]
  exact one_ne_zero

private theorem witness_of_mark
    (C : PhysicalNormalizerChannel (EarlyWires Z)) (c : EvaporationClock (n+1))
    (hf : radiationFunctional (order:=order) C c ≠ 0) :
    ∃ b : Z → Bool,labelImage C (witnessPauli b).binary ∈
      supportedOn (accessSet (order:=order) c ∅) := by
  obtain ⟨v,hv⟩ := (radiationFunctional_nonzero_iff C c).mp hf
  obtain ⟨z,hz⟩ := (mem_transportedZ C v.val).mp v.property.1
  have hn : z (.inl ()) ≠ 0 := by
    change ((labelImage C).symm v.val).2 (.inl ()) ≠ 0 at hv
    rwa [← hz,LinearEquiv.symm_apply_apply] at hv
  have hone : z (.inl ()) = 1 := by
    rcases FrameSynthesis.bit_cases (z (.inl ())) with h | h
    · exact False.elim (hn h)
    · exact h
  let b : Z → Bool := fun w => finTwoEquiv (z (.inr (.inr w)))
  have hb : (witnessPauli b).binary = (0,z) := by
    apply Prod.ext <;> funext w
    · rfl
    · rcases w with u | (u | w)
      · cases u
        simpa [witnessPauli,witnessFlags,zPauli,Pauli.binary,bitValue] using hone.symm
      · exact Fin.elim0 u
      · exact bitValue_finTwo _
  refine ⟨b,?_⟩
  rw [hb,hz,accessSet_empty]
  exact v.property.2

/-- ORIGINAL descriptive zero budget, iff the actual diary mark is nonzero
on actual radiation-local stabilizers. One C precedes BOTH diary inputs. -/
theorem reference_descriptive_zero_iff_mark
    (tail : SuffixChannels order) (C : PhysicalNormalizerChannel (EarlyWires Z))
    (c : EvaporationClock (n+1)) :
    descriptiveBudget (referenceSchedule tail C) c = 0 ↔
      radiationFunctional (order:=order) C c ≠ 0 := by
  constructor
  · intro hs
    exact noBadC_implies_mark C c (final_noBadC_of_zero tail C c hs)
  · intro hf
    obtain ⟨b,hb⟩ := witness_of_mark C c hf
    apply (descriptiveBudget_zero_iff (referenceSchedule tail C) c).mpr
    apply sampled_witness_classical_success (referenceInput tail C) tail c b
    rwa [reference_final]

theorem reference_operational_zero_iff_mark
    (tail : SuffixChannels order) (C : PhysicalNormalizerChannel (EarlyWires Z))
    (c : EvaporationClock (n+1)) :
    operationalBudget (referenceSchedule tail C) c = 0 ↔
      radiationFunctional (order:=order) C c ≠ 0 := by
  rw [← classical_budgets_equal,reference_descriptive_zero_iff_mark]

/-- The actual original sampled schedule, with the SAME final channel at
every clock, not merely a reference-schedule recovery assertion. -/
theorem sampled_descriptive_zero_iff_mark
    (C : PhysicalNormalizerChannel (EarlyWires Z)) (tail : SuffixChannels order)
    (c : EvaporationClock (n+1)) :
    descriptiveBudget (sampledSchedule C tail) c = 0 ↔
      radiationFunctional (order:=order) (finalChannel C tail) c ≠ 0 := by
  rw [same_final_descriptive_zero C (referenceInput tail (finalChannel C tail)) tail tail
    (reference_final tail (finalChannel C tail)).symm c]
  exact reference_descriptive_zero_iff_mark tail (finalChannel C tail) c

theorem sampled_operational_zero_iff_mark
    (C : PhysicalNormalizerChannel (EarlyWires Z)) (tail : SuffixChannels order)
    (c : EvaporationClock (n+1)) :
    operationalBudget (sampledSchedule C tail) c = 0 ↔
      radiationFunctional (order:=order) (finalChannel C tail) c ≠ 0 := by
  rw [← classical_budgets_equal,sampled_descriptive_zero_iff_mark]

#print axioms transportedZEquiv
#print axioms transportedZ_finrank
#print axioms transportedZ_isotropic
#print axioms diaryFunctional_image
#print axioms diaryFunctional_ne_zero
#print axioms reference_descriptive_zero_iff_mark
#print axioms reference_operational_zero_iff_mark
#print axioms sampled_descriptive_zero_iff_mark
#print axioms sampled_operational_zero_iff_mark

end SixBirdsBH.Limits.OrderingMark
