import SixBirdsBH.Architecture.ExteriorDescriptions
import SixBirdsBH.Architecture.PredictionRecovery

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
  SixBirdsBH.Decoding SixBirdsBH.Access

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem few_body_basis (A : Finset W) (b : Basis W) :
    fewBodyDensity A (basisState b)=basisState (fun p : Selected A => b p.val) := by
  rw [few_body_density_return,basisState_reindex]
  change (basisState ((fun p : Selected A => b p.val),
    (fun p : Unselected A => b p.val))).marginalRight=_
  rw [← basisState_tensor,density_tensor_marginal]

theorem basis_outcome_probability {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] (M : FinitePOVM I O) (h : O) (b : I) :
    outcomeProbability M h (basisState b)=(M.effect h b b).re := by
  simp [outcomeProbability,Matrix.trace,Matrix.mul_apply,basisState,Density.pure,Matrix.vecMulVec]

theorem tomography_z_basis_probability (b h : Basis W) :
    outcomeProbability (tomographyPOVM (fun _ : W => (3 : Fin 4))) h (basisState b)=
      if h=b then 1 else 0 := by
  rw [basis_outcome_probability]
  change (∏ w : W,(zPOVM.effect (h w)) (b w) (b w)).re=_
  by_cases he : h=b
  · subst h
    simp [zPOVM,basisState,Density.pure,Matrix.vecMulVec]
  · obtain ⟨w,hw⟩ := Function.ne_iff.mp he
    have hz : (∏ w : W,(zPOVM.effect (h w)) (b w) (b w))=0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ w)
      simp [zPOVM,basisState,Density.pure,Matrix.vecMulVec,Ne.symm hw]
    rw [hz,if_neg he]
    rfl

theorem emitted_diary_basis (b : Bool) : emittedDiaryRadiation b=
    basisState (flagWord (classicalFlags (diaryFlags b) emptyFormation)) :=
  emittedDiaryRadiation_source b

/-- Both native radiation states have the same full characteristic polynomial,
including multiplicities. Entropy equality is not used as its surrogate. -/
theorem emitted_diary_charpoly (b : Bool) : (emittedDiaryRadiation b).matrix.charpoly=
    Polynomial.X^(Fintype.card (Basis OneDiaryWires))-
      Polynomial.X^(Fintype.card (Basis OneDiaryWires)-1) := by
  rw [emitted_diary_basis]
  exact basis_state_charpoly _

def nativeSpectralEncoding : SpectralEncoding Unit emittedDiaryRadiation where
  key _ := ()
  decode _ := Polynomial.X^(Fintype.card (Basis OneDiaryWires))-
    Polynomial.X^(Fintype.card (Basis OneDiaryWires)-1)
  correct b := (emitted_diary_charpoly b).symm
  reflect _ _ _ := rfl

def nativeExteriorProbe : LocalProbe OneDiaryWires 1 :=
  ⟨⟨{Sum.inl ()},by simp⟩,fun _ => 3,fun p => oneDiaryTrueWord p.val⟩

theorem native_exterior_probe_probability (b : Bool) :
    localProbeProbability nativeExteriorProbe (emittedDiaryRadiation b)=if b then 1 else 0 := by
  rw [emitted_diary_basis]
  unfold localProbeProbability nativeExteriorProbe
  rw [few_body_basis,tomography_z_basis_probability]
  cases b
  · have hn : (fun p : Selected ({Sum.inl ()} : Finset OneDiaryWires) => oneDiaryTrueWord p.val)≠
        (fun p => flagWord (classicalFlags (diaryFlags false) emptyFormation) p.val) := by
      intro he
      have hh := congrFun he ⟨Sum.inl (),by simp⟩
      norm_num [oneDiaryTrueWord,flagWord,classicalFlags,diaryFlags] at hh
    exact if_neg hn
  · simp only [oneDiaryTrueWord,ite_true]

def nativeExteriorView (N : ℕ) (b : Bool) : ExteriorView Unit Unit OneDiaryWires 1 N :=
  sourceExteriorView emittedDiaryRadiation (fun _ => ()) nativeSpectralEncoding 1 N b

theorem native_exterior_retains_spectrum (N : ℕ) (b : Bool) :
    (nativeExteriorView N b).2.1=nativeSpectralEncoding.key b := rfl

def nativeExteriorDecoder (N : ℕ) : ExteriorCode Unit Unit OneDiaryWires Bool 1 N :=
  DescriptionCode.coordinateEq (.inr (.inr nativeExteriorProbe)) (.inr (.inr ⟨N,by omega⟩))

/-- One fixed field-comparison program returns the unknown diary, uniformly
over both inputs, whenever the precision retains the zero/one endpoints. -/
theorem native_exterior_decoder_return (N : ℕ) (hN : 0<N) (b : Bool) :
    exteriorReadout (nativeExteriorDecoder N) (nativeExteriorView N b)=b := by
  simp only [nativeExteriorDecoder,exteriorReadout,DescriptionCode.run_coordinateEq,
    exteriorTape,nativeExteriorView,sourceExteriorView,localProfile,Sum.inr.injEq]
  rw [native_exterior_probe_probability]
  cases b
  · change decide (probabilityBin N 0=⟨N,by omega⟩)=false
    rw [probability_bin_zero]
    have hn : (0 : Fin (N+1))≠⟨N,by omega⟩ := by
      intro he
      have hh := congrArg Fin.val he
      simp only [Fin.val_zero] at hh
      omega
    simp [hn]
  · change decide (probabilityBin N 1=⟨N,by omega⟩)=true
    have he : probabilityBin N 1=⟨N,by omega⟩ := Fin.ext (probability_bin_one N)
    simp [he]

theorem native_exterior_decoder_size (N : ℕ) : (nativeExteriorDecoder N).size=3 := rfl

theorem native_exterior_view_eq_iff (N : ℕ) (hN : 0<N) (b c : Bool) :
    nativeExteriorView N b=nativeExteriorView N c ↔ b=c := by
  constructor
  · intro he
    have hh := congrArg (exteriorReadout (nativeExteriorDecoder N)) he
    simpa only [native_exterior_decoder_return N hN] using hh
  · rintro rfl; rfl

theorem native_exterior_strict (N : ℕ) (hN : 0<N) :
    (emittedDiaryRadiation false).matrix.charpoly=(emittedDiaryRadiation true).matrix.charpoly ∧
      nativeExteriorView N false≠nativeExteriorView N true := by
  constructor
  · rw [emitted_diary_charpoly,emitted_diary_charpoly]
  · intro he
    have hh := congrArg (exteriorReadout (nativeExteriorDecoder N)) he
    rw [native_exterior_decoder_return N hN,native_exterior_decoder_return N hN] at hh
    cases hh

theorem native_exterior_not_spectral_factor (N : ℕ) (hN : 0<N) :
    ¬∃ f : Polynomial ℂ → ExteriorView Unit Unit OneDiaryWires 1 N,
      ∀ b,nativeExteriorView N b=f (emittedDiaryRadiation b).matrix.charpoly := by
  rintro ⟨f,hf⟩
  apply (native_exterior_strict N hN).2
  rw [hf false,hf true,(native_exterior_strict N hN).1]

/-- Precision ablation: with one coarse bin the enriched current profile
collapses, even though the actual emitted radiation states differ. -/
theorem native_zero_precision_control :
    nativeExteriorView 0 false=nativeExteriorView 0 true ∧
      emittedDiaryRadiation false≠emittedDiaryRadiation true := by
  refine ⟨?_,radiation_split_pair⟩
  change ((),(),localProfile 1 0 (emittedDiaryRadiation false))=
    ((),(),localProfile 1 0 (emittedDiaryRadiation true))
  have hl : localProfile 1 0 (emittedDiaryRadiation false)=localProfile 1 0 (emittedDiaryRadiation true) := by
    funext p
    change probabilityBin 0 _=probabilityBin 0 _
    rw [probability_bin_coarse,probability_bin_coarse]
  exact Prod.ext rfl (Prod.ext rfl hl)

end SixBirdsBH.Architecture
