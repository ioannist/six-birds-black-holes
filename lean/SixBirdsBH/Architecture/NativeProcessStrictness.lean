import SixBirdsBH.Architecture.NativeProcessSource

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access SixBirdsBH.Decoding

theorem basis_projector_offdiagonal {I : Type*} [Fintype I] [DecidableEq I]
    (r a b : I) (hab : a≠b) : (basisState r).matrix a b=0 := by
  by_cases ha : a=r <;> by_cases hb : b=r <;>
    simp [basisState,Density.pure,Matrix.vecMulVec,ha,hb]
  exact (hab (ha.trans hb.symm)).elim

theorem native_basis_responses_equal (r : Basis Unit) :
    (nativeProcessChannel false).apply (basisState r)=(nativeProcessChannel true).apply (basisState r) := by
  apply density_ext
  ext a b
  have ha : a=fun _ => a default := funext (fun w => congrArg a (Subsingleton.elim _ _))
  have hb : b=fun _ => b default := funext (fun w => congrArg b (Subsingleton.elim _ _))
  change krausMap (nativeProcessChannel false).op (basisState r).matrix a b=
    krausMap (nativeProcessChannel true).op (basisState r).matrix a b
  rw [ha,hb,native_process_response,native_process_response]
  by_cases h : a default=b default
  · simp [h]
  · have hn : (fun _ : Unit => a default)≠(fun _ => b default) := by
      intro he
      exact h (congrFun he ())
    simp only [Bool.false_eq_true,false_and,↓reduceIte,true_and]
    rw [if_pos h]
    exact basis_projector_offdiagonal r _ _ hn

theorem logical_x_plus_entry :
    (logicalProbeDensity (fun _ : Unit => 0) (fun _ => 0)).matrix (fun _ => 0) (fun _ => 1)=(1/2 : ℂ) := by
  change (∏ _ : Unit,(localProbeDensity 0 0).matrix 0 1)=_
  have he := local_probe_effect (1 : Fin 4) (0 : Qubit)
  change (localProbeDensity 0 0).matrix=xPOVM.effect 0 at he
  simp only [Fintype.prod_unique]
  rw [he]
  norm_num [SixBirdsBH.Examples.xPOVM_entry]

theorem native_x_responses_different :
    (nativeProcessChannel false).apply (logicalProbeDensity (fun _ => 0) (fun _ => 0))≠
      (nativeProcessChannel true).apply (logicalProbeDensity (fun _ => 0) (fun _ => 0)) := by
  intro he
  have hh := congrArg (fun ρ : Density (Basis (Selected NativeProcessAccess)) =>
    ρ.matrix (fun _ => 0) (fun _ => 1)) he
  change krausMap (nativeProcessChannel false).op _ (fun _ => 0) (fun _ => 1)=
    krausMap (nativeProcessChannel true).op _ (fun _ => 0) (fun _ => 1) at hh
  rw [native_process_response,native_process_response] at hh
  norm_num [logical_x_plus_entry] at hh

/-- Every original computational-basis response agrees, yet the independently
admitted positive-input process family separates the actual channels. These
are two declared schedule sources, not a future split under one known S. -/
theorem native_process_strictness (cap : ℕ) :
    (∀ r : Basis Unit,(nativeProcessChannel false).apply (basisState r)=
      (nativeProcessChannel true).apply (basisState r)) ∧
      ¬ProcessLawEq cap (nativeProcessChannel false) (nativeProcessChannel true) := by
  refine ⟨native_basis_responses_equal,?_⟩
  intro he
  exact native_x_responses_different
    ((process_laws_iff_probe_outputs cap _ _).mp he (fun _ => 0) (fun _ => 0))

theorem native_original_choi_different :
    referenceAccess (coherentScheduleState (nativeProcessSchedule false) nativeProcessClock ∅)≠
      referenceAccess (coherentScheduleState (nativeProcessSchedule true) nativeProcessClock ∅) := by
  intro he
  exact (native_process_strictness 0).2 ((original_process_laws_iff_source 0 _ _ _ _).mpr he)

end SixBirdsBH.Architecture
