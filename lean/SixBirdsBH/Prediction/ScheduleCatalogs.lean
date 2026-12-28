import SixBirdsBH.Evaporation.ScheduleWireBridge
import SixBirdsBH.Prediction.ScheduleSaturation
import SixBirdsBH.Evaporation.ScheduleClock
import SixBirdsBH.Information.MarkovDecomposition

noncomputable section
open scoped Matrix Kronecker ENNReal

namespace SixBirdsBH.Prediction
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Information

variable {D F Z : Type*} {n : ℕ} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {order : ClassicalWires D F Z ≃ Fin n}

theorem classical_schedule_baseline (S : LegalSchedule order)
    (d : D → Bool) (f : F → Bool) (t : ℕ) :
    S.entropy (classicalScheduleInitial d f) t =
      S.entropy ((basisState (zeroWord (ClassicalWires D F Z))).tensor
        (basisState (zeroWord (Fin 0)))) t := by
  apply S.entropy_of_wire_preparation _ _
    ((flipPauli (classicalFlags d f)).join (identityPauli (Fin 0))) _ t
  change (wireTensor (basisState (zeroWord (ClassicalWires D F Z)))
    (basisState (zeroWord (Fin 0)))).encode _ _ =
      wireTensor (classicalConditioned d f) (basisState (zeroWord (Fin 0)))
  rw [wireTensor_encode,classicalConditioned_frame]
  congr 1
  apply density_ext
  simp [Density.encode,identityPauli_matrix]

def quantumScheduleBaseline : Density (Basis (ClassicalWires D F Z) × Basis D) :=
  ((quantumBaseline (D:=D) (F:=F) (Z:=Z)).reindex quantumPhysicalReferenceEquiv).reindex
    (Equiv.prodComm _ _)

theorem quantum_source_wire (ρ : Density (Basis (QuantumWires D F Z))) :
    (((ρ.reindex quantumPhysicalReferenceEquiv).reindex (Equiv.prodComm _ _)).reindex
      (sumBasisEquiv (ClassicalWires D F Z) D).symm) =
    ρ.reindex (wireBasisEquiv quantumPhysicalSplit) := by
  rw [density_reindex_trans,density_reindex_trans]
  congr 1
  apply Equiv.ext
  intro a
  funext w
  rcases w with (d | (f | z)) | r <;> rfl

theorem quantum_schedule_baseline (S : LegalSchedule order) (f : F → Bool) (t : ℕ) :
    S.entropy (quantumScheduleInitial f) t = S.entropy quantumScheduleBaseline t := by
  apply S.entropy_of_wire_preparation _ _
    ((quantumFormationFrame (D:=D) (Z:=Z) f).relabel quantumPhysicalSplit) _ t
  unfold quantumScheduleBaseline quantumScheduleInitial
  rw [quantum_source_wire,quantum_source_wire]
  have h := congrArg (fun ρ : Density (Basis (QuantumWires D F Z)) =>
    ρ.reindex (wireBasisEquiv quantumPhysicalSplit))
      (quantumConditioned_frame (D:=D) (Z:=Z) f)
  dsimp only at h
  rw [density_reindex_encode] at h
  apply density_ext
  change ((quantumFormationFrame (D:=D) (Z:=Z) f).relabel quantumPhysicalSplit).matrix * _ *
    (((quantumFormationFrame (D:=D) (Z:=Z) f).relabel quantumPhysicalSplit).matrix)ᴴ = _
  rw [Pauli.relabel_matrix]
  exact congrArg Density.matrix h

theorem classical_schedule_catalog_entropy (S : LegalSchedule order)
    (d d' : D → Bool) (f f' : F → Bool) (t : ℕ) :
    S.entropy (classicalScheduleInitial d f) t = S.entropy (classicalScheduleInitial d' f') t :=
  (classical_schedule_baseline S d f t).trans (classical_schedule_baseline S d' f' t).symm

theorem quantum_schedule_catalog_entropy (S : LegalSchedule order)
    (f f' : F → Bool) (t : ℕ) :
    S.entropy (quantumScheduleInitial f) t = S.entropy (quantumScheduleInitial f') t :=
  (quantum_schedule_baseline S f t).trans (quantum_schedule_baseline S f' t).symm

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem scheduleMicro_future {L Y : Type*} [Fintype L] [DecidableEq L]
    [Fintype Y] [DecidableEq Y] (q : EvaporationClock n × L → Y)
    (h : EvaporationClock n × L) :
    (scheduleMicroKernel h).push q = FiniteLaw.point (q (scheduleMicroNext h)) := by
  apply FiniteLaw.ext
  intro y
  simp [scheduleMicroKernel,FiniteLaw.push,FiniteLaw.point]
  rw [Finset.sum_eq_single (scheduleMicroNext h)]
  · simp [eq_comm]
  · intro x _ hx
    simp [hx]
  · simp

def classicalScheduleObservation (S : LegalSchedule order) (rounding : ℝ → A)
    (h : EvaporationClock n × ((D → Bool) × (F → Bool))) : EvaporationClock n × A :=
  (h.1,rounding (S.entropy (classicalScheduleInitial h.2.1 h.2.2) h.1.val))

def quantumScheduleObservation (S : LegalSchedule order) (rounding : ℝ → A)
    (h : EvaporationClock n × (F → Bool)) : EvaporationClock n × A :=
  (h.1,rounding (S.entropy (quantumScheduleInitial h.2) h.1.val))

/-- The fixed schedule's actual clocked host has zero intrinsic deficit. The
current observation retains its clock; a hidden schedule ensemble is excluded. -/
theorem classical_schedule_intrinsic_zero (S : LegalSchedule order) (rounding : ℝ → A)
    (μ : FiniteLaw (EvaporationClock n × ((D → Bool) × (F → Bool)))) :
    intrinsicDeficit μ (classicalScheduleObservation S rounding)
      (fun h => FiniteLaw.point (classicalScheduleObservation S rounding (scheduleMicroNext h))) = 0 := by
  apply (intrinsicDeficit_zero_iff_fiber_constant _ _ _).mpr
  intro ⟨c,⟨d,f⟩⟩ ⟨c',⟨d',f'⟩⟩ _ _ he
  have hc : c=c' := congrArg Prod.fst he
  subst c'
  apply congrArg FiniteLaw.point
  apply Prod.ext
  · rfl
  · exact congrArg rounding (classical_schedule_catalog_entropy S d d' f f' _)

theorem quantum_schedule_intrinsic_zero (S : LegalSchedule order) (rounding : ℝ → A)
    (μ : FiniteLaw (EvaporationClock n × (F → Bool))) :
    intrinsicDeficit μ (quantumScheduleObservation S rounding)
      (fun h => FiniteLaw.point (quantumScheduleObservation S rounding (scheduleMicroNext h))) = 0 := by
  apply (intrinsicDeficit_zero_iff_fiber_constant _ _ _).mpr
  intro ⟨c,f⟩ ⟨c',f'⟩ _ _ he
  have hc : c=c' := congrArg Prod.fst he
  subst c'
  apply congrArg FiniteLaw.point
  apply Prod.ext
  · rfl
  · exact congrArg rounding (quantum_schedule_catalog_entropy S f f' _)

theorem classical_schedule_loss_is_misspecification (S : LegalSchedule order) (rounding : ℝ → A)
    (μ : FiniteLaw (EvaporationClock n × ((D → Bool) × (F → Bool))))
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) :
    predictiveLoss μ (classicalScheduleObservation S rounding)
      (fun h => FiniteLaw.point (classicalScheduleObservation S rounding (scheduleMicroNext h))) K =
    misspecification μ (classicalScheduleObservation S rounding)
      (fun h => FiniteLaw.point (classicalScheduleObservation S rounding (scheduleMicroNext h))) K := by
  rw [markov_kl_decomposition,classical_schedule_intrinsic_zero,zero_add]

theorem quantum_schedule_loss_is_misspecification (S : LegalSchedule order) (rounding : ℝ → A)
    (μ : FiniteLaw (EvaporationClock n × (F → Bool)))
    (K : (EvaporationClock n × A) → FiniteLaw (EvaporationClock n × A)) :
    predictiveLoss μ (quantumScheduleObservation S rounding)
      (fun h => FiniteLaw.point (quantumScheduleObservation S rounding (scheduleMicroNext h))) K =
    misspecification μ (quantumScheduleObservation S rounding)
      (fun h => FiniteLaw.point (quantumScheduleObservation S rounding (scheduleMicroNext h))) K := by
  rw [markov_kl_decomposition,quantum_schedule_intrinsic_zero,zero_add]

/-- A complete clock-dependent true kernel, including a declared extension
to unsupported current readout rows. It is computed from one actual catalog
element because all catalog elements have the same radiation readout. -/
def classicalScheduleTrueKernel (S : LegalSchedule order) (rounding : ℝ → A)
    (y : EvaporationClock n × A) : FiniteLaw (EvaporationClock n × A) :=
  if y.1=terminalClock n then FiniteLaw.point y else FiniteLaw.point (nextClock y.1,rounding (S.entropy
    (classicalScheduleInitial (Z:=Z) (fun _ : D => false) (fun _ : F => false)) (nextClock y.1).val))

def quantumScheduleTrueKernel (S : LegalSchedule order) (rounding : ℝ → A)
    (y : EvaporationClock n × A) : FiniteLaw (EvaporationClock n × A) :=
  if y.1=terminalClock n then FiniteLaw.point y else FiniteLaw.point (nextClock y.1,rounding (S.entropy
    (quantumScheduleInitial (D:=D) (Z:=Z) (fun _ : F => false)) (nextClock y.1).val))

theorem classical_schedule_true_row (S : LegalSchedule order) (rounding : ℝ → A)
    (h : EvaporationClock n × ((D → Bool) × (F → Bool))) :
    FiniteLaw.point (classicalScheduleObservation S rounding (scheduleMicroNext h)) =
      classicalScheduleTrueKernel S rounding (classicalScheduleObservation S rounding h) := by
  rcases h with ⟨c,label⟩
  by_cases hc : c=terminalClock n
  · subst c
    rw [scheduleMicroNext_terminal]
    simp [classicalScheduleTrueKernel,classicalScheduleObservation]
  simp only [classicalScheduleTrueKernel,classicalScheduleObservation,if_neg hc]
  apply congrArg FiniteLaw.point
  apply Prod.ext
  · rfl
  · exact congrArg rounding (classical_schedule_catalog_entropy S _ _ _ _ _)

theorem quantum_schedule_true_row (S : LegalSchedule order) (rounding : ℝ → A)
    (h : EvaporationClock n × (F → Bool)) :
    FiniteLaw.point (quantumScheduleObservation S rounding (scheduleMicroNext h)) =
      quantumScheduleTrueKernel S rounding (quantumScheduleObservation S rounding h) := by
  rcases h with ⟨c,label⟩
  by_cases hc : c=terminalClock n
  · subst c
    rw [scheduleMicroNext_terminal]
    simp [quantumScheduleTrueKernel,quantumScheduleObservation]
  simp only [quantumScheduleTrueKernel,quantumScheduleObservation,if_neg hc]
  apply congrArg FiniteLaw.point
  apply Prod.ext
  · rfl
  · exact congrArg rounding (quantum_schedule_catalog_entropy S _ _ _)

theorem classical_schedule_true_loss_zero (S : LegalSchedule order) (rounding : ℝ → A)
    (μ : FiniteLaw (EvaporationClock n × ((D → Bool) × (F → Bool)))) :
    predictiveLoss μ (classicalScheduleObservation S rounding)
      (fun h => FiniteLaw.point (classicalScheduleObservation S rounding (scheduleMicroNext h)))
      (classicalScheduleTrueKernel S rounding) = 0 := by
  simp [predictiveLoss,weightedKL,classical_schedule_true_row]

theorem quantum_schedule_true_loss_zero (S : LegalSchedule order) (rounding : ℝ → A)
    (μ : FiniteLaw (EvaporationClock n × (F → Bool))) :
    predictiveLoss μ (quantumScheduleObservation S rounding)
      (fun h => FiniteLaw.point (quantumScheduleObservation S rounding (scheduleMicroNext h)))
      (quantumScheduleTrueKernel S rounding) = 0 := by
  simp [predictiveLoss,weightedKL,quantum_schedule_true_row]

theorem classicalScheduleTrueKernel_terminal (S : LegalSchedule order) (rounding : ℝ → A) (a : A) :
    classicalScheduleTrueKernel S rounding (terminalClock n,a) = FiniteLaw.point (terminalClock n,a) := by
  simp [classicalScheduleTrueKernel]

theorem quantumScheduleTrueKernel_terminal (S : LegalSchedule order) (rounding : ℝ → A) (a : A) :
    quantumScheduleTrueKernel S rounding (terminalClock n,a) = FiniteLaw.point (terminalClock n,a) := by
  simp [quantumScheduleTrueKernel]

theorem classical_schedule_native_loss_zero (S : LegalSchedule order) (rounding : ℝ → A)
    (μ : FiniteLaw (EvaporationClock n × ((D → Bool) × (F → Bool)))) :
    predictiveLoss μ (classicalScheduleObservation S rounding)
      (fun h => (scheduleMicroKernel h).push (classicalScheduleObservation S rounding))
      (classicalScheduleTrueKernel S rounding) = 0 := by
  simpa only [scheduleMicro_future] using classical_schedule_true_loss_zero S rounding μ

theorem quantum_schedule_native_loss_zero (S : LegalSchedule order) (rounding : ℝ → A)
    (μ : FiniteLaw (EvaporationClock n × (F → Bool))) :
    predictiveLoss μ (quantumScheduleObservation S rounding)
      (fun h => (scheduleMicroKernel h).push (quantumScheduleObservation S rounding))
      (quantumScheduleTrueKernel S rounding) = 0 := by
  simpa only [scheduleMicro_future] using quantum_schedule_true_loss_zero S rounding μ

end SixBirdsBH.Prediction
