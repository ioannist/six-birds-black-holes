import SixBirdsBH.Architecture.NativeTomography.Code
import SixBirdsBH.Recovery.PullbackPOVM
import SixBirdsBH.Evaporation.StabilizerCut
import SixBirdsBH.Architecture.FewBodyProfile
import SixBirdsBH.Architecture.PhysicalRetention

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Architecture.NativeTomography
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access SixBirdsBH.Architecture SixBirdsBH.Decoding SixBirdsBH.Instruments
set_option maxHeartbeats 2600000
variable {W : Type*} [Fintype W] [DecidableEq W]

def restrictOutcome (A : Finset W) (b : Basis W) : Basis (Selected A) := fun w => b w.val

def extendSetting (A : Finset W) (s : Selected A → Fin 4) (w : W) : Fin 4 :=
  if h : w∈A then s ⟨w,h⟩ else 0

/-- This is a tensor effect identity in the actual selected/complement chart,
not a product-source hypothesis. -/
theorem tomography_cut_effect (A : Finset W) (s : W → Fin 4) (b : Basis W) :
    relocate (outputChart A) ((tomographyPOVM s).effect b)=
      (tomographyPOVM (fun w : Selected A => s w.val)).effect (restrictOutcome A b) ⊗ₖ
      (tomographyPOVM (fun w : Unselected A => s w.val)).effect (fun w => b w.val) := by
  ext ⟨a,u⟩ ⟨c,v⟩
  change (∏ w : W,(localTomographyPOVM (s w)).effect (b w)
      ((outputChart A).symm (a,u) w) ((outputChart A).symm (c,v) w))=
    (∏ w : Selected A,(localTomographyPOVM (s w.val)).effect (b w.val) (a w) (c w))*
    (∏ w : Unselected A,(localTomographyPOVM (s w.val)).effect (b w.val) (u w) (v w))
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun w : W => w∈A)]
  congr 1
  · apply Finset.prod_congr (by ext w; simp)
    intro w _
    simp [outputChart,w.property]
  · apply Finset.prod_congr (by ext w; simp)
    intro w _
    simp [outputChart,w.property]

theorem trace_pullback_chart {I O T Ω : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] [Fintype T] [DecidableEq T] [Fintype Ω]
    (e : I ≃ (O × T)) (M : FinitePOVM O Ω) (b : Ω) :
    relocate e ((pullbackPOVM (traceFamily e) M).effect b)=M.effect b ⊗ₖ (1 : CMatrix T T) := by
  ext ⟨a,u⟩ ⟨c,v⟩
  simp [relocate,pullbackPOVM,traceFamily,Matrix.sum_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.kronecker_apply,Matrix.one_apply,
    Equiv.apply_eq_iff_eq_symm_apply,apply_ite,ite_mul,mul_ite,Prod.mk.injEq,
    Finset.sum_mul,eq_comm,ite_and] <;> split_ifs <;> simp_all

theorem selected_sum_effect (A : Finset W) (s : Selected A → Fin 4) (b : Basis (Selected A)) :
    (∑ d : Basis (Unselected A),(tomographyPOVM (extendSetting A s)).effect ((outputChart A).symm (b,d)))=
      (pullbackPOVM (outputFamily A) (tomographyPOVM s)).effect b := by
  apply relocate_injective (outputChart A)
  rw [relocate_sum]
  have he (d : Basis (Unselected A)) :
      relocate (outputChart A) ((tomographyPOVM (extendSetting A s)).effect ((outputChart A).symm (b,d)))=
        (tomographyPOVM s).effect b ⊗ₖ (tomographyPOVM (fun _ : Unselected A => 0)).effect d := by
    rw [tomography_cut_effect]
    have hs : (fun w : Selected A => extendSetting A s w.val)=s := by
      funext w; simp [extendSetting,w.property]
    have hu : (fun w : Unselected A => extendSetting A s w.val)=(fun _ => 0) := by
      funext w; simp [extendSetting,w.property]
    have hb : restrictOutcome A ((outputChart A).symm (b,d))=b := by
      funext w; simp [restrictOutcome,outputChart,w.property]
    have hd : (fun w : Unselected A => (outputChart A).symm (b,d) w.val)=d := by
      funext w; simp [outputChart,w.property]
    rw [hs,hu,hb,hd]
  simp_rw [he]
  have hsum : (∑ d : Basis (Unselected A),(tomographyPOVM s).effect b ⊗ₖ
      (tomographyPOVM (fun _ : Unselected A => 0)).effect d)=
        (tomographyPOVM s).effect b ⊗ₖ (1 : CMatrix (Basis (Unselected A)) _) := by
    ext ⟨a,u⟩ ⟨c,v⟩
    simp only [Matrix.sum_apply,Matrix.kronecker_apply]
    rw [← Finset.mul_sum]
    have hc := congrArg (fun M : CMatrix (Basis (Unselected A)) _ => M u v)
      (tomographyPOVM (fun _ : Unselected A => 0)).complete
    simp only [Matrix.sum_apply] at hc
    rw [hc]
  rw [hsum]
  exact (trace_pullback_chart (outputChart A) (tomographyPOVM s) b).symm

def selectedCode (A : Finset W) (s : Selected A → Fin 4) : MultiCode W (Basis (Selected A)) 0 3 :=
  codeOfWord (nativeWord (extendSetting A s)) (nativeWord_bill _).2.2.1
    (restrictOutcome A ∘ nativeOutcome (extendSetting A s))

/-- Every selected outcome, from a literal FULL-register terminal Z program.
Unselected physical wires are measured too; only their returned bits are free
classically discarded. No retained quantum poststate equivalence is claimed. -/
theorem selectedCode_outcome (A : Finset W) (s : Selected A → Fin 4)
    (ρ : Density (Basis W)) (b : Basis (Selected A)) :
    (codeReadout (selectedCode A s) ρ).mass b=
      outcomeProbability (tomographyPOVM s) b (fewBodyDensity A ρ) := by
  rw [selectedCode,codeOfWord_readout]
  change (∑ h : MultiHistory (nativeWord (extendSetting A s)),
    if restrictOutcome A (nativeOutcome (extendSetting A s) h)=b then
      (multiProgram (nativeWord (extendSetting A s))).probability h ρ else 0)=_
  simp_rw [native_probability]
  rw [(nativeOutcome (extendSetting A s)).sum_comp (fun c => if restrictOutcome A c=b then
    outcomeProbability (tomographyPOVM (extendSetting A s)) c ρ else 0)]
  rw [← (outputChart A).symm.sum_comp (fun c => if restrictOutcome A c=b then
    outcomeProbability (tomographyPOVM (extendSetting A s)) c ρ else 0)]
  rw [Fintype.sum_prod_type]
  have hr (c : Basis (Selected A)) (d : Basis (Unselected A)) :
      restrictOutcome A ((outputChart A).symm (c,d))=c := by
    funext w; simp [restrictOutcome,outputChart,w.property]
  simp_rw [hr,Finset.sum_ite_irrel]
  simp only [Finset.sum_const_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [show fewBodyDensity A ρ=(outputFamily A).apply ρ from rfl,← pullback_probability]
  unfold outcomeProbability
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.sum_mul,selected_sum_effect]

variable {k : ℕ}
def probeCode (p : LocalProbe W k) := selectedCode p.1.val p.2.1

theorem probeCode_outcome (p : LocalProbe W k) (ρ : Density (Basis W)) (b : Basis (Selected p.1.val)) :
    (codeReadout (probeCode p) ρ).mass b=
      outcomeProbability (tomographyPOVM p.2.1) b (fewBodyDensity p.1.val ρ) :=
  selectedCode_outcome _ _ _ _

theorem probeCode_target (p : LocalProbe W k) (ρ : Density (Basis W)) :
    (codeReadout (probeCode p) ρ).mass p.2.2=localProbeProbability p ρ :=
  probeCode_outcome p ρ p.2.2

/-- Free binary event readout of the SAME full-register native terminal word. -/
def binaryProbeCode (p : LocalProbe W k) : MultiCode W Bool 0 3 :=
  codeOfWord (nativeWord (extendSetting p.1.val p.2.1)) (nativeWord_bill _).2.2.1
    (fun h => decide (restrictOutcome p.1.val (nativeOutcome (extendSetting p.1.val p.2.1) h)=p.2.2))

theorem binaryProbeCode_target_event (p : LocalProbe W k) (ρ : Density (Basis W)) :
    (codeReadout (binaryProbeCode p) ρ).mass true=(codeReadout (probeCode p) ρ).mass p.2.2 := by
  rw [binaryProbeCode,codeOfWord_readout,probeCode,selectedCode,codeOfWord_readout]
  simp [multiReadout,programReadout,FiniteLaw.push,Function.comp_def]

theorem binaryProbeCode_true (p : LocalProbe W k) (ρ : Density (Basis W)) :
    (codeReadout (binaryProbeCode p) ρ).mass true=localProbeProbability p ρ := by
  rw [binaryProbeCode_target_event,probeCode_target]

theorem binaryProbeCode_false (p : LocalProbe W k) (ρ : Density (Basis W)) :
    (codeReadout (binaryProbeCode p) ρ).mass false=1-localProbeProbability p ρ := by
  have ht := (codeReadout (binaryProbeCode p) ρ).total
  rw [Fintype.sum_bool,binaryProbeCode_true] at ht
  linarith

variable {P E : Type*} {n : ℕ} [Fintype P] [DecidableEq P]
  [Fintype E] [DecidableEq E] {order : P ≃ Fin n}

theorem original_probeCode_outcome (S : LegalSchedule order) (ρ₀ : Density (Basis P × Basis E))
    (t : ℕ) (p : LocalProbe (Radiation order t) k) (b : Basis (Selected p.1.val)) :
    (codeReadout (probeCode p) (S.atCut ρ₀ t).marginalRight).mass b=
      outcomeProbability (tomographyPOVM p.2.1) b (fewBodyDensity p.1.val (S.atCut ρ₀ t).marginalRight) :=
  probeCode_outcome p _ b

theorem original_probeCode_target (S : LegalSchedule order) (ρ₀ : Density (Basis P × Basis E))
    (t : ℕ) (p : LocalProbe (Radiation order t) k) :
    (codeReadout (probeCode p) (S.atCut ρ₀ t).marginalRight).mass p.2.2=
      localProbeProbability p (S.atCut ρ₀ t).marginalRight :=
  probeCode_target p _

theorem original_binaryProbeCode_true (S : LegalSchedule order) (ρ₀ : Density (Basis P × Basis E))
    (t : ℕ) (p : LocalProbe (Radiation order t) k) :
    (codeReadout (binaryProbeCode p) (S.atCut ρ₀ t).marginalRight).mass true=
      localProbeProbability p (S.atCut ρ₀ t).marginalRight :=
  binaryProbeCode_true p _

end SixBirdsBH.Architecture.NativeTomography
#print axioms SixBirdsBH.Architecture.NativeTomography.tomography_cut_effect
#print axioms SixBirdsBH.Architecture.NativeTomography.trace_pullback_chart
#print axioms SixBirdsBH.Architecture.NativeTomography.selected_sum_effect
#print axioms SixBirdsBH.Architecture.NativeTomography.selectedCode_outcome
#print axioms SixBirdsBH.Architecture.NativeTomography.probeCode_outcome
#print axioms SixBirdsBH.Architecture.NativeTomography.probeCode_target
#print axioms SixBirdsBH.Architecture.NativeTomography.original_probeCode_outcome
#print axioms SixBirdsBH.Architecture.NativeTomography.original_probeCode_target

#print axioms SixBirdsBH.Architecture.NativeTomography.binaryProbeCode_target_event
#print axioms SixBirdsBH.Architecture.NativeTomography.binaryProbeCode_true
#print axioms SixBirdsBH.Architecture.NativeTomography.binaryProbeCode_false
#print axioms SixBirdsBH.Architecture.NativeTomography.original_binaryProbeCode_true
