import SixBirdsBH.Limits.IslandCriticalSupport
import SixBirdsBH.Evaporation.PackedNormalizerFrames.ChannelReturn

/-! The exact critical-step TV error for the original conditioned Bell
source. One uniform final physical Clifford carries the whole path. -/
noncomputable section
open scoped BigOperators CharTwo

namespace SixBirdsBH.Limits.IslandCriticalReturn
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut SixBirdsBH.Prediction
open SixBirdsBH.Prediction.EntropyConditional
open UniformNormalizerChannels FinalChannelSource
open OrderingIsotropic OrderingSupport EarlyClassical
open IslandCriticalGraphs IslandCriticalProbability IslandCriticalLimit
open IslandCriticalOrbit IslandCriticalSource IslandCriticalSupport
open SixBirdsBH.Singularity.Crowding (TV)

variable {W V R B : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
  [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

private def reindexLabel (e : W ≃ V) : BinaryLabel W ≃ₗ[ZMod 2] BinaryLabel V where
  toFun x := (x.1 ∘ e.symm, x.2 ∘ e.symm)
  invFun x := (x.1 ∘ e, x.2 ∘ e)
  left_inv x := by apply Prod.ext <;> funext w <;> simp
  right_inv x := by apply Prod.ext <;> funext w <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq W] [DecidableEq V] in
private theorem reindex_pairing (e : W ≃ V) (x y : BinaryLabel W) :
    labelPairing (reindexLabel e x) (reindexLabel e y) = labelPairing x y := by
  have hx := e.symm.sum_comp (fun w => x.1 w * y.2 w)
  have hy := e.symm.sum_comp (fun w => x.2 w * y.1 w)
  simpa [labelPairing_apply, reindexLabel, dotProduct] using congrArg₂ (·+·) hx hy

private def reindexSpace (e : W ≃ V) {d : ℕ} (K : IsoSubspace W d) : IsoSubspace V d :=
  ⟨K.val.map (reindexLabel e).toLinearMap, by
    constructor
    · exact ((reindexLabel e).finrank_map_eq K.val).trans K.property.1
    · intro u hu v hv
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hv
      exact (reindex_pairing e x y).trans (K.property.2 x hx y hy)⟩

private theorem reindexSpace_inverse (e : W ≃ V) {d : ℕ} (K : IsoSubspace W d) :
    reindexSpace e.symm (reindexSpace e K) = K := by
  apply Subtype.ext
  change (K.val.map (reindexLabel e).toLinearMap).map (reindexLabel e.symm).toLinearMap = K.val
  rw [← Submodule.map_comp]
  have he : (reindexLabel e.symm).toLinearMap ∘ₗ (reindexLabel e).toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    exact (reindexLabel e).left_inv
  rw [he, Submodule.map_id]

private def reindexSpaceEquiv (e : W ≃ V) (d : ℕ) : IsoSubspace W d ≃ IsoSubspace V d where
  toFun := reindexSpace e
  invFun := reindexSpace e.symm
  left_inv := reindexSpace_inverse e
  right_inv K := reindexSpace_inverse e.symm K

omit [Fintype B] in
private theorem cut_projection_zero (cut : W ≃ R ⊕ B) (v : BinaryLabel W) :
    holeProjection (reindexLabel cut v) = 0 ↔ v ∈ supportedOn (leftSet cut) := by
  change (v.1 ∘ cut.symm ∘ Sum.inr, v.2 ∘ cut.symm ∘ Sum.inr) = (0,0) ↔ _
  constructor
  · intro h w hw
    have hwl : w ∉ leftSet cut := Finset.mem_compl.mp hw
    cases hcut : cut w with
    | inl r => exact (hwl (by simp [leftSet, hcut])).elim
    | inr b =>
      have he : cut.symm (.inr b) = w := by rw [← hcut, cut.symm_apply_apply]
      exact ⟨by simpa only [Function.comp_apply, he, Pi.zero_apply] using
          congrFun (congrArg Prod.fst h) b,
        by simpa only [Function.comp_apply, he, Pi.zero_apply] using congrFun (congrArg Prod.snd h) b⟩
  · intro h
    apply Prod.ext <;> funext b
    · exact (h (cut.symm (.inr b)) (by simp [leftSet])).1
    · exact (h (cut.symm (.inr b)) (by simp [leftSet])).2

private theorem rank_zero_iff_transverse (cut : W ≃ R ⊕ B) {d : ℕ} (K : IsoSubspace W d) :
    Module.finrank (ZMod 2) ↥(K.val ⊓ supportedOn (leftSet cut)) = 0 ↔
      Function.Injective (holeProjection.comp (reindexSpace cut K).val.subtype) := by
  let e := (reindexLabel cut).submoduleMap K.val
  let p := holeProjection.comp (reindexSpace cut K).val.subtype
  have hcomp : Function.Injective (p.comp e.toLinearMap) ↔ Function.Injective p := by
    constructor
    · intro h x y he
      obtain ⟨u, rfl⟩ := e.surjective x
      obtain ⟨v, rfl⟩ := e.surjective y
      exact congrArg e (h he)
    · intro h
      exact h.comp e.injective
  change _ ↔ Function.Injective p
  rw [← hcomp, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot',
    Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  constructor
  · intro h v hv
    apply Subtype.ext
    exact h v.val ⟨v.property, (cut_projection_zero cut _).mp hv⟩
  · intro h v hv
    exact congrArg Subtype.val (h (⟨v, hv.1⟩ : K.val) ((cut_projection_zero cut _).mpr hv.2))

private theorem cut_transverse_probability (cut : W ≃ R ⊕ B) (m : ℕ)
    (hR : Fintype.card R = Fintype.card B + m) (K : IsoSubspace W (2 * Fintype.card B)) :
    eventMass uniformChannelLaw (fun C =>
      Function.Injective (holeProjection.comp (reindexSpace cut (subspaceAction C K)).val.subtype)) =
      criticalSuccess (Fintype.card B) m := by
  classical
  let d := 2 * Fintype.card B
  letI : Nonempty (IsoSubspace W d) := ⟨K⟩
  let e := reindexSpaceEquiv cut d
  letI : Nonempty (IsoSubspace (R ⊕ B) d) := ⟨e K⟩
  have hle : d ≤ Fintype.card W := by
    rw [Fintype.card_congr cut, Fintype.card_sum, hR]
    dsimp [d]
    omega
  let sites := (Fin.castLEEmb hle).trans (Fintype.equivFin W).symm.toEmbedding
  let success (L : IsoSubspace (R ⊕ B) d) : Prop :=
    Function.Injective (holeProjection.comp L.val.subtype)
  letI : DecidablePred success := fun L => Classical.propDecidable (success L)
  change eventMass uniformChannelLaw (fun C => success (e (subspaceAction C K))) = _
  rw [← eventMass_push uniformChannelLaw (fun C => subspaceAction C K) (fun L => success (e L)),
    uniform_channel_subspace sites K, ← eventMass_push (FiniteLaw.uniform _) e success,
    PackedNormalizerFrames.uniform_push_equiv, eventMass_constant _ _
      ((Fintype.card (IsoSubspace (R ⊕ B) d) : ℝ)⁻¹) (by intro _; rfl)]
  calc
    _ = (Fintype.card (TransverseIsotropic R B) : ℝ) *
        (Fintype.card (IsoSubspace (R ⊕ B) d) : ℝ)⁻¹ := by
      apply congrArg (fun k : ℕ => (k : ℝ) * _)
      exact Fintype.card_congr
        { toFun := fun L => (⟨L.val, L.property⟩ : TransverseIsotropic R B)
          invFun := fun L => ⟨L.val, L.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    _ = _ := (div_eq_mul_inv _ _).symm.trans (critical_transverse_fraction (Fintype.card B) m rfl hR)

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {n : ℕ} {order : ClassicalWires D F Z ≃ Fin (n+1)}

/-- Exact critical-cut success mass on the original schedule with a retained
reference and a fixed formation microstate. -/
theorem original_quantum_critical_success (f : F → Bool) (h : ℕ)
    (t : EvaporationClock (n+1)) (hwidth : n+1 = 2*h + Fintype.card D)
    (hcut : t.val = h + Fintype.card D) :
    let m := Fintype.card D
    let ρ := quantumScheduleInitial (D:=D) (Z:=Z) f
    eventMass (scheduleLaw (order:=order)) (fun x =>
      (sampledSchedule x.1 x.2).entropy ρ t.val = (h + m : ℕ)) = criticalSuccess h m := by
  classical
  dsimp only
  rw [original_quantum_critical_success_final_channel (order:=order) f h t]
  let cut := physicalCut order t.val
  have hr : Fintype.card (Radiation order t.val) = t.val := radiation_card order t.val (by omega)
  have hb : Fintype.card (Hole order t.val) = h := by rw [hole_card]; omega
  have hd : Fintype.card (F ⊕ Z) = 2 * Fintype.card (Hole order t.val) := by
    have he := Fintype.card_congr order
    rw [Fintype.card_fin, Fintype.card_sum, hwidth] at he
    rw [hb]
    omega
  let fixed : IsoSubspace (ClassicalWires D F Z) (2 * Fintype.card (Hole order t.val)) :=
    ⟨(fixedInputSpace (D:=D) (T:=F ⊕ Z)).val, ⟨fixedInputSpace.property.1.trans hd, fixedInputSpace.property.2⟩⟩
  have he (C : PhysicalNormalizerChannel (ClassicalWires D F Z)) :
      pathEntropy (finalPath (order:=order) C (quantumScheduleInitial f)) t = (h + Fintype.card D : ℕ) ↔
        Function.Injective (holeProjection.comp (reindexSpace cut (subspaceAction C fixed)).val.subtype) := by
    rw [quantum_final_path_physical_entropy, quantum_physical_entropy_rank, hr.trans hcut,
      sub_eq_self, Nat.cast_eq_zero]
    exact rank_zero_iff_transverse cut (subspaceAction C fixed)
  simp_rw [he]
  have hp := cut_transverse_probability cut (Fintype.card D) (by rw [hr.trans hcut, hb]) fixed
  exact hp.trans (congrArg (fun b => criticalSuccess b (Fintype.card D)) hb)

/-- The exact fixed-clock weighted TV discrepancy of the manuscript's
critical step, including the original conditional rows. -/
theorem original_quantum_critical_product_error (f : F → Bool) (h : ℕ)
    (t : EvaporationClock (n+1)) (ht : t.val < n+1)
    (hwidth : n+1 = 2*h + Fintype.card D) (hcut : (nextClock t).val = h + Fintype.card D) :
    let m := Fintype.card D
    let ρ := quantumScheduleInitial (D:=D) (Z:=Z) f
    (∑ s, (originalCurrentLaw (order:=order) ρ t).mass s *
      TV ((originalNextRow (order:=order) ρ t s).push (fun z => (nextClock t,z)))
        (islandKernel m (t,s))) = 1 - criticalSuccess h m := by
  dsimp only
  rw [original_quantum_critical_error_eq (order:=order) f h t ht hwidth hcut,
    original_quantum_critical_success (order:=order) f h (nextClock t) hwidth hcut]

#print axioms original_quantum_critical_success
#print axioms original_quantum_critical_product_error

end SixBirdsBH.Limits.IslandCriticalReturn
