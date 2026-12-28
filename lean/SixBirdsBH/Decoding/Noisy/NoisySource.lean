import SixBirdsBH.Decoding.Noisy.Schedule
import SixBirdsBH.Decoding.OneWireRecovery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Actual original D1/F0/Z1 noisy evaporation source. Literal placed gates, causal emission and coherentInitial derive the full complex state and its actual emitted-wire mixture. Both C1 and H-prepared C2 are retained; E_F is one dimensional. Authored by Tightness with Root final elaboration repair.
Working source SHA256 570a4fdc13e3f317be9cc921b56db2463b1476a9d9061260a80dbb7f8997dd09. -/
noncomputable section
set_option maxHeartbeats 8000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Research.WeakNoisyOriginal
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Decoding SixBirdsBH.Prediction

abbrev NoisyPhysical := ClassicalWires (Fin 1) (Fin 0) (Fin 1)
def noisyDiary : NoisyPhysical := .inl 0
def noisyNoise : NoisyPhysical := .inr (.inr 0)
def noisyOrder : NoisyPhysical ≃ Fin 2 where
  toFun p := match p with
    | .inl _ => 0
    | .inr (.inl f) => Fin.elim0 f
    | .inr (.inr _) => 1
  invFun q := if q=0 then noisyDiary else noisyNoise
  left_inv p := by
    rcases p with d | f | z
    · fin_cases d; rfl
    · exact Fin.elim0 f
    · fin_cases z; rfl
  right_inv q := by fin_cases q <;> rfl

def noisyPhysicalWord (d z : Qubit) : Basis NoisyPhysical
  | .inl _ => d
  | .inr (.inl f) => Fin.elim0 f
  | .inr (.inr _) => z

def noisyPhysicalChart : Basis NoisyPhysical ≃ (Qubit × Qubit) where
  toFun a := (a noisyDiary,a noisyNoise)
  invFun a := noisyPhysicalWord a.1 a.2
  left_inv a := by
    funext w
    rcases w with d | f | z
    · fin_cases d; rfl
    · exact Fin.elim0 f
    · fin_cases z; rfl
  right_inv _ := rfl

def noisyRefWord (r : Qubit) : Basis (Fin 1 ⊕ Fin 0)
  | .inl _ => r
  | .inr f => Fin.elim0 f

def noisyRefChart : Basis (Fin 1 ⊕ Fin 0) ≃ Qubit where
  toFun r := r (.inl 0)
  invFun := noisyRefWord
  left_inv r := by
    funext w
    rcases w with i | i
    · fin_cases i; rfl
    · exact Fin.elim0 i
  right_inv _ := rfl

def noisyFullChart : (Basis NoisyPhysical × Basis (Fin 1 ⊕ Fin 0)) ≃
    (Qubit × (Qubit × Qubit)) :=
  (Equiv.prodCongr noisyPhysicalChart noisyRefChart).trans (Equiv.prodComm _ _)

def noisyCoupling : PlacedGate NoisyPhysical :=
  .cx ⟨(noisyDiary,noisyNoise),by decide⟩
def noisyWord : List (PlacedGate NoisyPhysical) :=
  [.single .h noisyNoise,noisyCoupling,.single .t noisyNoise,noisyCoupling,.single .h noisyNoise]
def noisyPreparation (prepH : Bool) : List OneGate := if prepH then [.h] else []
def noisySourceWord (prepH : Bool) : List (PlacedGate NoisyPhysical) :=
  (if prepH then [.single .h noisyDiary] else []) ++ noisyWord

def noisySchedule (prepH : Bool) : GateSchedule noisyOrder where
  word t := if t.val=0 then noisySourceWord prepH else []
  active t g hg p hp := by
    by_cases ht : t.val=0
    · simpa only [ht] using Nat.zero_le (noisyOrder p).val
    · simp only [if_neg ht,List.not_mem_nil] at hg

theorem noisy_compiled_at_cut (prepH : Bool) :
    (noisySchedule prepH).compiled 1 = noisySourceWord prepH := by
  simp [GateSchedule.compiled,noisySchedule]

theorem noisy_compiled_at_terminal (prepH : Bool) :
    (noisySchedule prepH).compiled 2 = noisySourceWord prepH := by
  simp [GateSchedule.compiled,noisySchedule]

def noisyClock : EvaporationClock 2 := ⟨1,by decide⟩
def noisyFullSource (prepH : Bool) : Density (Qubit × (Qubit × Qubit)) :=
  ((noisySchedule prepH).state
    (coherentInitial (D:=Fin 1) (F:=Fin 0) (Z:=Fin 1)) 1).reindex noisyFullChart

def noisyZeta : ℂ := hadamardCoefficient*(1+Complex.I)
def noisyAlpha : ℂ := (1+noisyZeta)/2
def noisyBeta : ℂ := (1-noisyZeta)/2
def noisyQ : ℝ := (2+Real.sqrt 2)/4
def noisyP : ℝ := 1-noisyQ

private theorem noisy_h2 : hadamardCoefficient^2=(1/2 : ℂ) := by
  simpa only [hadamardCoefficient_star,← pow_two] using hadamardCoefficient_norm
private theorem noisy_h3 : hadamardCoefficient^3=hadamardCoefficient/2 := by
  calc
    _ = hadamardCoefficient^2*hadamardCoefficient := by ring
    _ = _ := by rw [noisy_h2]; ring

private theorem noisy_single_entry (g : OneGate) (q : NoisyPhysical)
    (a b : Basis NoisyPhysical) :
    (PlacedGate.single g q).matrix a b = g.matrix (a q) (b q) *
      (if (fun w : {w : NoisyPhysical // w≠q} => a w.val) =
        (fun w : {w : NoisyPhysical // w≠q} => b w.val) then 1 else 0) := by
  simp [PlacedGate.matrix,embedSingle,relocate,wireBasisEquiv,singleSplit,tensorOnSum,
    sumBasisEquiv,unitBasisEquiv,Matrix.kronecker_apply,Matrix.one_apply]

private theorem noisy_single_noise (g : OneGate) :
    relocate noisyPhysicalChart (PlacedGate.single g noisyNoise).matrix =
      (1 : CMatrix Qubit Qubit) ⊗ₖ g.matrix := by
  ext ⟨d,z⟩ ⟨e,w⟩
  have he : (fun q : {q : NoisyPhysical // q≠noisyNoise} => noisyPhysicalWord d z q.val) =
      (fun q : {q : NoisyPhysical // q≠noisyNoise} => noisyPhysicalWord e w q.val) ↔ d=e := by
    constructor
    · intro h; exact congrFun h ⟨noisyDiary,by decide⟩
    · intro h; subst e; funext q
      rcases q with ⟨i | i | i,hi⟩
      · fin_cases i; rfl
      · exact Fin.elim0 i
      · fin_cases i; exact (hi rfl).elim
  simp only [relocate,Matrix.submatrix_apply,noisyPhysicalChart,Equiv.coe_fn_symm_mk,
    noisy_single_entry,Matrix.kronecker_apply,Matrix.one_apply]
  change g.matrix z w*(if _ then 1 else 0)=(if d=e then 1 else 0)*g.matrix z w
  simp only [he]
  ring

private theorem noisy_single_diary (g : OneGate) :
    relocate noisyPhysicalChart (PlacedGate.single g noisyDiary).matrix =
      g.matrix ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  ext ⟨d,z⟩ ⟨e,w⟩
  have he : (fun q : {q : NoisyPhysical // q≠noisyDiary} => noisyPhysicalWord d z q.val) =
      (fun q : {q : NoisyPhysical // q≠noisyDiary} => noisyPhysicalWord e w q.val) ↔ z=w := by
    constructor
    · intro h; exact congrFun h ⟨noisyNoise,by decide⟩
    · intro h; subst w; funext q
      rcases q with ⟨i | i | i,hi⟩
      · fin_cases i; exact (hi rfl).elim
      · exact Fin.elim0 i
      · fin_cases i; rfl
  simp only [relocate,Matrix.submatrix_apply,noisyPhysicalChart,Equiv.coe_fn_symm_mk,
    noisy_single_entry,Matrix.kronecker_apply,Matrix.one_apply]
  change g.matrix d e*(if _ then 1 else 0)=g.matrix d e*(if z=w then 1 else 0)
  simp only [he]

private theorem noisy_cx : relocate noisyPhysicalChart noisyCoupling.matrix=cxMatrix := by
  ext ⟨d,z⟩ ⟨e,w⟩
  have he : (fun q : {q : NoisyPhysical // q≠noisyDiary ∧ q≠noisyNoise} =>
      noisyPhysicalWord d z q.val) = (fun q => noisyPhysicalWord e w q.val) := by
    funext q
    rcases q with ⟨i | i | i,hi⟩
    · fin_cases i; exact (hi.1 rfl).elim
    · exact Fin.elim0 i
    · fin_cases i; exact (hi.2 rfl).elim
  change (CliffordGate.cx noisyDiary noisyNoise (by decide)).matrix
    (noisyPhysicalWord d z) (noisyPhysicalWord e w) = cxMatrix (d,z) (e,w)
  rw [cxGate_matrix_apply]
  change cxMatrix (d,z) (e,w) *
    (if (fun q : {q : NoisyPhysical // q≠noisyDiary ∧ q≠noisyNoise} =>
      noisyPhysicalWord d z q.val) = (fun q => noisyPhysicalWord e w q.val) then 1 else 0) = _
  rw [if_pos he,mul_one]

/-- All 16 complex cells of the actual chronological five-gate operator.
This is the weak ZX rotation up to a scalar phase, not a supplied density. -/
theorem noisy_word_rotation :
    relocate noisyPhysicalChart (placedWordMatrix noisyWord) =
      noisyAlpha • (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) +
        noisyBeta • (zMatrix ⊗ₖ xMatrix) := by
  simp only [noisyWord,placedWordMatrix,Matrix.one_mul,relocate_mul,
    noisy_single_noise,noisy_cx]
  ext ⟨d,z⟩ ⟨e,w⟩
  fin_cases d <;> fin_cases z <;> fin_cases e <;> fin_cases w <;>
    norm_num [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Matrix.kronecker_apply,
      OneGate.matrix,SingleClifford.matrix,tMatrix,cxMatrix,zMatrix,xMatrix,
      Matrix.one_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,
      noisyAlpha,noisyBeta,noisyZeta] <;>
    ring_nf <;> norm_num [noisy_h2,noisy_h3,Complex.I_sq] <;> ring

private theorem noisy_preparation_matrix (prepH : Bool) :
    relocate noisyPhysicalChart
      (placedWordMatrix (if prepH then [PlacedGate.single .h noisyDiary] else [])) =
        oneWordMatrix (noisyPreparation prepH) ⊗ₖ (1 : CMatrix Qubit Qubit) := by
  cases prepH <;> simp [noisyPreparation,placedWordMatrix,oneWordMatrix,
    noisy_single_diary,Matrix.one_kronecker_one,relocate_one]

/-- Source chronology is noise after the optional diary H. -/
theorem noisy_source_word_matrix (prepH : Bool) :
    relocate noisyPhysicalChart (placedWordMatrix (noisySourceWord prepH)) =
      (noisyAlpha • (1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) +
        noisyBeta • (zMatrix ⊗ₖ xMatrix)) *
          (oneWordMatrix (noisyPreparation prepH) ⊗ₖ (1 : CMatrix Qubit Qubit)) := by
  rw [noisySourceWord,placedWord_append,relocate_mul,noisy_word_rotation,
    noisy_preparation_matrix]

/-- No formation qubits: the actual E_F Hilbert space is one dimensional. -/
theorem noisy_formation_environment_dimension : Fintype.card (Basis (Fin 0))=1 := by simp

private theorem noisy_initial_entry (d z e w r s : Qubit) :
    (coherentInitial (D:=Fin 1) (F:=Fin 0) (Z:=Fin 1)).matrix
      (noisyPhysicalWord d z,noisyRefWord r) (noisyPhysicalWord e w,noisyRefWord s) =
      (bellDensity Qubit).matrix (d,r) (e,s)*(if z=0 ∧ w=0 then 1 else 0) := by
  change ((bellDensity (Basis (Fin 1))).matrix ((fun _ => d),(fun _ => r))
    ((fun _ => e),(fun _ => s)) *
      (basisState (zeroWord (Fin 1))).matrix (fun _ => z) (fun _ => w)) *
        (bellDensity (Basis (Fin 0))).matrix
          ((fun f => Fin.elim0 f),(fun f => Fin.elim0 f))
          ((fun f => Fin.elim0 f),(fun f => Fin.elim0 f)) = _
  fin_cases d <;> fin_cases z <;> fin_cases e <;> fin_cases w <;>
    fin_cases r <;> fin_cases s <;>
    simp [bell_density_entry,basisState,Density.pure,Matrix.vecMulVec,zeroWord,
      funext_iff,Fintype.card_fun,Qubit]

private theorem noisy_basis_sum (f : Basis NoisyPhysical → ℂ) :
    (∑ a,f a)=∑ a : Qubit × Qubit,f (noisyPhysicalWord a.1 a.2) :=
  (noisyPhysicalChart.symm.sum_comp f).symm

private theorem noisy_evolved_entry (prepH : Bool) (r d z s e w : Qubit) :
    (noisyFullSource prepH).matrix (r,(d,z)) (s,(e,w)) =
      (1/2 : ℂ) *
        (relocate noisyPhysicalChart (placedWordMatrix (noisySourceWord prepH))) (d,z) (r,0) *
        star ((relocate noisyPhysicalChart (placedWordMatrix (noisySourceWord prepH))) (e,w) (s,0)) := by
  unfold noisyFullSource
  change ((noisySchedule prepH).state _ 1).matrix
    (noisyPhysicalWord d z,noisyRefWord r) (noisyPhysicalWord e w,noisyRefWord s)=_
  simp only [GateSchedule.state]
  rw [physical_encode_entry _ _ ((noisySchedule prepH).cumulative_isometry 1)]
  simp only [GateSchedule.cumulative,noisy_compiled_at_cut]
  simp_rw [noisy_basis_sum]
  simp [Fintype.sum_prod_type,noisy_initial_entry,bell_density_entry,ite_mul,mul_ite,
    relocate,noisyPhysicalChart,eq_comm]
  fin_cases r <;> fin_cases s <;> norm_num <;> ring
  all_goals simp

/-- Amplitude of the ACTUAL source word on a zero noise input. -/
def noisyAmplitude (prepH : Bool) (r d z : Qubit) : ℂ :=
  if z=0 then noisyAlpha*oneWordMatrix (noisyPreparation prepH) d r
  else noisyBeta*(zMatrix*oneWordMatrix (noisyPreparation prepH)) d r

private theorem noisy_amplitude_cell (prepH : Bool) (r d z : Qubit) :
    (relocate noisyPhysicalChart (placedWordMatrix (noisySourceWord prepH))) (d,z) (r,0) =
      noisyAmplitude prepH r d z := by
  rw [noisy_source_word_matrix]
  cases prepH <;> fin_cases r <;> fin_cases d <;> fin_cases z <;>
    norm_num [noisyAmplitude,noisyPreparation,oneWordMatrix,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Matrix.kronecker_apply,Matrix.one_apply,
      Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,OneGate.matrix,SingleClifford.matrix,
      zMatrix,xMatrix] <;> ring

/-- Full pure source matrix, retaining Ref, emitted D, and hidden Z.
All complex off-diagonal cells are included, before any partial trace. -/
theorem noisy_full_source_entry (prepH : Bool) (r d z s e w : Qubit) :
    (noisyFullSource prepH).matrix (r,(d,z)) (s,(e,w)) =
      (1/2 : ℂ)*noisyAmplitude prepH r d z*star (noisyAmplitude prepH s e w) := by
  rw [noisy_evolved_entry,noisy_amplitude_cell,noisy_amplitude_cell]

theorem noisy_access_only_diary : accessSet (order:=noisyOrder) noisyClock ∅={noisyDiary} := by
  ext p
  rcases p with d | f | z
  · fin_cases d; norm_num [accessSet,radiationSet,noisyClock,noisyOrder,noisyDiary]
  · exact Fin.elim0 f
  · fin_cases z
    norm_num [accessSet,radiationSet,noisyClock,noisyOrder,noisyDiary,noisyNoise] <;> decide
abbrev NoisyAccess := Selected (accessSet (order:=noisyOrder) noisyClock ∅)
abbrev NoisyHidden := Unselected (accessSet (order:=noisyOrder) noisyClock ∅)
def noisyEarlyDiary : NoisyAccess := ⟨noisyDiary,by rw [noisy_access_only_diary]; simp⟩
def noisyHiddenNoise : NoisyHidden := ⟨noisyNoise,by rw [noisy_access_only_diary]; decide⟩
private theorem noisy_access_unique (a : NoisyAccess) : a=noisyEarlyDiary := by
  apply Subtype.ext
  have h := a.property
  simpa only [noisy_access_only_diary,Finset.mem_singleton] using h
private theorem noisy_hidden_unique (a : NoisyHidden) : a=noisyHiddenNoise := by
  apply Subtype.ext
  rcases a with ⟨d | f | z,h⟩
  · fin_cases d; simp [noisy_access_only_diary,noisyDiary] at h
  · exact Fin.elim0 f
  · fin_cases z; rfl

def noisyDiaryChart : Basis (Fin 1) ≃ Qubit where
  toFun r := r 0
  invFun q := fun _ => q
  left_inv r := by funext i; fin_cases i; rfl
  right_inv _ := rfl

def noisyAccessChart : Basis NoisyAccess ≃ Qubit where
  toFun a := a noisyEarlyDiary
  invFun q := fun _ => q
  left_inv a := by funext w; rw [noisy_access_unique w]
  right_inv _ := rfl

def noisyHiddenChart : Basis NoisyHidden ≃ Qubit where
  toFun a := a noisyHiddenNoise
  invFun q := fun _ => q
  left_inv a := by funext w; rw [noisy_hidden_unique w]
  right_inv _ := rfl

/-- The actual original Ref/access density, before any coordinate relabeling. -/
def earlyInput (prepH : Bool) : Density (Basis (Fin 1) × Basis NoisyAccess) :=
  referenceAccess (jointAt (noisySchedule prepH) noisyClock ∅)

/-- Public two-Qubit chart of the ACTUAL original cut1 input. -/
def qubitInput (prepH : Bool) : Density (Qubit × Qubit) :=
  (earlyInput prepH).reindex (Equiv.prodCongr noisyDiaryChart noisyAccessChart)

/-- Pure wire chart for a one-wire Unit decoder API; no applied quantum gate. -/
def unitInput (prepH : Bool) : Density (Basis Unit × Basis Unit) :=
  (qubitInput prepH).reindex (Equiv.prodCongr unitBasisEquiv.symm unitBasisEquiv.symm)

theorem unitInput_qubit_return (prepH : Bool) :
    (unitInput prepH).reindex (Equiv.prodCongr unitBasisEquiv unitBasisEquiv) =
      qubitInput prepH := by
  simpa only [unitInput,Equiv.prodCongr_symm,Equiv.symm_symm] using
    density_reindex_symm (qubitInput prepH)
      (Equiv.prodCongr unitBasisEquiv.symm unitBasisEquiv.symm)

private theorem noisy_cut_chart (r d z : Qubit) (f : Basis (Fin 0)) :
    (coherentChart (accessSet (order:=noisyOrder) noisyClock ∅)).symm
      ((fun _ => r),((fun _ => d),((fun _ => z),f))) =
        (noisyPhysicalWord d z,noisyRefWord r) := by
  apply Prod.ext
  · funext p
    rcases p with i | i | i
    · fin_cases i; simp [coherentChart,noisy_access_only_diary,noisyDiary,noisyPhysicalWord]
    · exact Fin.elim0 i
    · fin_cases i; simp [coherentChart,noisy_access_only_diary,noisyDiary,noisyNoise,noisyPhysicalWord]
  · funext p
    rcases p with i | i
    · rfl
    · exact Fin.elim0 i

private theorem noisy_cut_trace (prepH : Bool) (r d s e : Qubit) :
    (qubitInput prepH).matrix (r,d) (s,e) =
      ∑ z : Qubit,(noisyFullSource prepH).matrix (r,(d,z)) (s,(e,z)) := by
  change (∑ c : Basis NoisyHidden × Basis (Fin 0),
    ((noisySchedule prepH).state _ 1).matrix
      ((coherentChart _).symm ((fun _ => r),((fun _ => d),c)))
      ((coherentChart _).symm ((fun _ => s),((fun _ => e),c)))) = _
  rw [Fintype.sum_prod_type]
  have hs (f : Basis NoisyHidden → ℂ) : (∑ a,f a)=∑ z : Qubit,f (fun _ => z) :=
    (noisyHiddenChart.symm.sum_comp f).symm
  rw [hs]
  simp only [noisy_cut_chart]
  simp [noisyFullSource,noisyFullChart,Density.reindex,Matrix.submatrix_apply,
    noisyRefChart,noisyPhysicalChart,Fintype.card_fun]

private theorem noisy_h_value : hadamardCoefficient=(Real.sqrt 2 : ℂ)/2 := by
  have hs : (Real.sqrt 2 : ℂ)^2=2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)
  have hn : (Real.sqrt 2 : ℂ)≠0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ)<2)))
  unfold hadamardCoefficient
  field_simp [hn]
  linear_combination -hs

/-- The weights are earned from the actual chronological amplitudes. -/
theorem noisy_coefficient_norms :
    noisyAlpha*star noisyAlpha=(noisyQ : ℂ) ∧ noisyBeta*star noisyBeta=(noisyP : ℂ) := by
  have hs : (Real.sqrt 2 : ℂ)^2=2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)
  constructor <;>
    simp [noisyAlpha,noisyBeta,noisyZeta,noisyQ,noisyP,noisy_h_value,
      map_add,map_sub,map_mul,map_div₀,Complex.star_def] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> linear_combination hs/8

/-- Entire complex cut matrix for both the C1 fixture and H-prepared C2.
This equation is derived from coherentInitial and the placed gate word. -/
theorem noisy_early_mixture (prepH : Bool) :
    (qubitInput prepH).matrix =
      (noisyQ : ℂ) • (oneEncodedBell (noisyPreparation prepH)).matrix +
        (noisyP : ℂ) • (oneEncodedBell (noisyPreparation prepH ++ [.z])).matrix := by
  ext ⟨r,d⟩ ⟨s,e⟩
  rw [noisy_cut_trace]
  simp only [noisy_full_source_entry]
  simp [Fin.sum_univ_succ,noisyAmplitude,oneEncodedBell_entry,oneWordMatrix_append,
    oneWordMatrix,OneGate.matrix,Matrix.one_mul,Matrix.smul_apply,Matrix.add_apply,
    smul_eq_mul,map_mul]
  simp only [starRingEnd_apply]
  calc
    _ = (noisyAlpha*star noisyAlpha)*((1/2 : ℂ)*
        oneWordMatrix (noisyPreparation prepH) d r*star (oneWordMatrix (noisyPreparation prepH) e s)) +
      (noisyBeta*star noisyBeta)*((1/2 : ℂ)*
        (zMatrix*oneWordMatrix (noisyPreparation prepH)) d r*
          star ((zMatrix*oneWordMatrix (noisyPreparation prepH)) e s)) := by
      ring
    _ = _ := by
      rw [noisy_coefficient_norms.1,noisy_coefficient_norms.2]
      try simp only [starRingEnd_apply,one_div]

/-- The C2 prepared fixture has the exact full complex matrix used by the
independent channel bound. This is a source conclusion, not a hypothesis. -/
theorem actual_full_matrix :
    (qubitInput true).matrix =
      (noisyQ : ℂ) • (oneEncodedBell [.h]).matrix +
        (noisyP : ℂ) • (oneEncodedBell [.h,.z]).matrix := by
  simpa [noisyPreparation] using noisy_early_mixture true

theorem noisy_weights_probability : 0<noisyQ ∧ 0<noisyP ∧ noisyQ+noisyP=1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  dsimp [noisyQ,noisyP]
  constructor
  · positivity
  · constructor
    · nlinarith
    · ring

theorem noisy_weight_cos_square : noisyQ=Real.cos (Real.pi/8)^2 := by
  rw [Real.cos_pi_div_eight]
  have h := Real.sq_sqrt (by positivity : (0 : ℝ)≤2+Real.sqrt 2)
  dsimp [noisyQ]
  nlinarith

end SixBirdsBH.Research.WeakNoisyOriginal
