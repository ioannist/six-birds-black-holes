import SixBirdsBH.Closure.Approximate.SelectedLateNative
import SixBirdsBH.Decoding.NativeClassicalOutput.Code
import SixBirdsBH.Limits.Depth.NativeDecoderExistence

/-! A charged computational readout of the very same late coherent decoder,
with an error bound on each original computational input. -/
noncomputable section
set_option maxHeartbeats 1800000
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsBH.Closure.Approximate.SelectedLateClassical
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Recovery
open SixBirdsBH.Decoding SixBirdsBH.Decoding.CoherentCircuit
open SixBirdsBH.Decoding.NativeClassicalOutput SixBirdsBH.Limits.NativeBudgetReturn
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.NativeWordSource
open SixBirdsBH.Limits.NativeEscapeBudget (zeroFlags)
open SixBirdsBH.Limits.Depth.NativeDecoderExistence
open NativeLaw SelectedNativeHistory SelectedLateDefect SelectedLateNative LateNativeDecoder
open SelectedReferencePurity

abbrev BitBasis := Basis (Fin 1)

def bitBasis (b : Bool) : BitBasis := flagWord (fun _ => b)

private theorem bitBasis_cases (a : BitBasis) : a = bitBasis false ∨ a = bitBasis true := by
  have he (b : Bool) (hb : a 0 = bitBasis b 0) : a = bitBasis b := by
    funext j
    fin_cases j
    exact hb
  have h : a 0 = 0 ∨ a 0 = 1 := by
    generalize a 0 = q
    fin_cases q <;> decide
  exact h.imp (he false) (he true)

private theorem card_bitBasis : Fintype.card BitBasis = 2 := by
  simp [BitBasis,Basis,Qubit]

private def phaseFlipKet (p : BitBasis × BitBasis) : ℂ :=
  if p = (bitBasis false,bitBasis false) then 1
  else if p = (bitBasis true,bitBasis true) then -1 else 0

private theorem matching_effect (ρ : Density (BitBasis × BitBasis)) :
    quantumBellFidelity ρ ≤
      (ρ.matrix (bitBasis false,bitBasis false) (bitBasis false,bitBasis false)).re +
      (ρ.matrix (bitBasis true,bitBasis true) (bitBasis true,bitBasis true)).re := by
  let P := (basisState (bitBasis false,bitBasis false)).matrix
  let Q := (basisState (bitBasis true,bitBasis true)).matrix
  let v := phaseFlipKet
  have hne : bitBasis false ≠ bitBasis true := by decide
  have hsum : P + Q - (bellDensity BitBasis).matrix = (1/2 : ℂ) • Matrix.vecMulVec v (star v) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    change P (a,b) (c,d) + Q (a,b) (c,d) - (bellDensity BitBasis).matrix (a,b) (c,d) =
      (1/2 : ℂ) * (v (a,b) * star (v (c,d)))
    rw [bell_density_entry,card_bitBasis]
    rcases bitBasis_cases a with rfl|rfl <;> rcases bitBasis_cases b with rfl|rfl <;>
      rcases bitBasis_cases c with rfl|rfl <;> rcases bitBasis_cases d with rfl|rfl <;>
      norm_num [P,Q,v,phaseFlipKet,basisState,Density.pure,Matrix.vecMulVec, hne, Ne.symm hne]
  have hpos : 0 ≤ (Matrix.trace (Matrix.vecMulVec v (star v) * ρ.matrix)).re := by
    rw [Matrix.trace_mul_comm,Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
    exact (Complex.le_def.mp (ρ.positive.dotProduct_mulVec_nonneg v)).1
  have h := congrArg (fun M : CMatrix (BitBasis × BitBasis) _ => (Matrix.trace (M * ρ.matrix)).re) hsum
  change (Matrix.trace ((P+Q-(bellDensity BitBasis).matrix)*ρ.matrix)).re =
    (Matrix.trace (((1/2 : ℂ) • Matrix.vecMulVec v (star v))*ρ.matrix)).re at h
  simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_add,
    Complex.sub_re,Complex.add_re,Matrix.trace_smul,smul_eq_mul] at h
  have hP := SixBirdsBH.Access.basis_probability (bitBasis false,bitBasis false) ρ
  have hQ := SixBirdsBH.Access.basis_probability (bitBasis true,bitBasis true) ρ
  change (Matrix.trace (P*ρ.matrix)).re = _ at hP
  change (Matrix.trace (Q*ρ.matrix)).re = _ at hQ
  rw [hP,hQ] at h
  change (Matrix.trace ((bellDensity BitBasis).matrix*ρ.matrix)).re ≤ _
  norm_num [Complex.mul_re,Complex.div_re,Complex.div_im] at h
  linarith

section Code
variable {W : Type} [Fintype W] [DecidableEq W]
variable {cap depth : ℕ}

private def afterLayers (a : ℕ) (layers : List (GateLayer (AncillaWires W a)))
    (σ : Density (Basis W)) :=
  ((ancillaPrepare a).apply σ).encode (layerWordMatrix layers) (layer_word_isometry layers)

private theorem layer_readout_law (a : Fin (cap+1)) (layers : List (GateLayer (AncillaWires W a.val)))
    (out : Finset (AncillaWires W a.val)) (chart : Selected out ≃ Fin 1)
    (q : AncillaWires W a.val) (σ : Density (Basis W)) :
    terminalZReadout q layers (wireBasisEquiv chart ∘ Prod.fst ∘ outputChart out)
      ((ancillaPrepare a.val).apply σ) =
    diagonalLaw (((outputFamily out).apply (afterLayers a.val layers σ)).reindex (wireBasisEquiv chart)) := by
  rw [terminal_z_diagonal_law,diagonalLaw_reindex,outputFamily,traceFamily_apply,
    diagonalLaw_marginal,diagonalLaw_reindex,law_push_comp,law_push_comp]
  rfl

private theorem layer_output_block (a : Fin (cap+1)) (layers : List (GateLayer (AncillaWires W a.val)))
    (hl : layers.length ≤ depth) (out : Finset (AncillaWires W a.val))
    (chart : Selected out ≃ Fin 1) (ρ : Density (BitBasis × Basis W))
    (σ : Density (Basis W)) (r : BitBasis)
    (hr : referenceBlock ρ r r = (1/2 : ℂ) • σ.matrix) :
    (run (ofLayers a layers hl out chart) ρ).matrix (r,r) (r,r) =
      (1/2 : ℂ)*(((outputFamily out).apply (afterLayers a.val layers σ)).reindex (wireBasisEquiv chart)).matrix r r := by
  let A := ancillaPrepare (W:=W) a.val
  let V := isometryFamily (layerWordMatrix layers) (layer_word_isometry layers)
  let T := outputFamily out
  let p := (wireBasisEquiv chart).symm r
  rw [ofLayers_reference_return]
  change referenceBlock ((T.withReference BitBasis).apply
    ((V.withReference BitBasis).apply ((A.withReference BitBasis).apply ρ))) r r p p =
    (1/2 : ℂ) * (T.apply (afterLayers a.val layers σ)).matrix p p
  rw [← T.referenceBlock_apply,← V.referenceBlock_apply,← A.referenceBlock_apply,hr,
    krausMap_smul,krausMap_smul,krausMap_smul]
  rw [afterLayers,← isometryFamily_apply]
  rfl

/-- Each original basis input has success at least twice the Bell fidelity
minus one, after the same gate prefix and one paid full-register Z round. -/
private theorem charged_classical_return (c : Code W (Fin 1) cap depth)
    (ρ : Density (BitBasis × Basis W)) (σ : Bool → Density (Basis W))
    (hr : ∀ b, referenceBlock ρ (bitBasis b) (bitBasis b) = (1/2 : ℂ) • (σ b).matrix) :
    ∃ k : MultiCode W BitBasis cap (depth+1),
      k.1.val = c.val.1.1.val ∧ multiMeasurementRounds k.2.1.val = 1 ∧
      ∀ b, 2 * quantumBellFidelity (run c ρ) - 1 ≤ (codeReadout k (σ b)).mass (bitBasis b) := by
  obtain ⟨layers,hl,he⟩ := code_eq_ofLayers c
  let a := c.val.1.1
  let out := c.val.1.2.2.1
  let chart := c.val.2
  let q : AncillaWires W a.val := (chart.symm 0).val
  let decode := wireBasisEquiv chart ∘ Prod.fst ∘ outputChart out
  let k : MultiCode W BitBasis cap (depth+1) :=
    ⟨a,⟨terminalZProgram q layers,(mem_multiBoundedWords _ _).mpr
      (by rw [(terminal_z_cost q layers).2.2]; omega)⟩,∅,decode ∘ terminalZOutcome q layers⟩
  have hc : ofLayers a layers hl out chart = c := Subtype.ext he
  have hp (b : Bool) : ((run c ρ).matrix (bitBasis b,bitBasis b) (bitBasis b,bitBasis b)).re =
      (1/2 : ℝ)*(codeReadout k (σ b)).mass (bitBasis b) := by
    have hb := layer_output_block a layers hl out chart ρ (σ b) (bitBasis b) (hr b)
    rw [hc] at hb
    have hread : codeReadout k (σ b) = terminalZReadout q layers decode ((ancillaPrepare a.val).apply (σ b)) :=
      realized_readout_return _ _ _ _ _
    rw [hread,layer_readout_law]
    change _ = (1/2 : ℝ) * ((((outputFamily out).apply (afterLayers a.val layers (σ b))).reindex
      (wireBasisEquiv chart)).matrix (bitBasis b) (bitBasis b)).re
    rw [hb]
    norm_num [Complex.mul_re,Complex.div_re,Complex.div_im]
  have hs := matching_effect (run c ρ)
  rw [hp false,hp true] at hs
  refine ⟨k,rfl,(terminal_z_cost q layers).2.1,?_⟩
  intro b
  cases b
  · linarith [(codeReadout k (σ true)).mass_le_one (bitBasis true)]
  · linarith [(codeReadout k (σ false)).mass_le_one (bitBasis false)]

end Code

variable {h : ℕ} (order : Physical (Fin (2*h)) ≃ Fin (2*h+1))

/-- The selected word, executed on the original diary basis preparation, then
restricted to the same accessible cut as the Bell-reference state. -/
def classicalMarginal {L : ℕ} (x : History order L) (s t : ℕ) (b : Bool) :
    Density (Basis (Radiation order s)) :=
  let S := nativeSampledSchedule order x
  let pre := classicalConditioned (Z:=Fin (2*h)) (fun _ => b) (zeroFlags (Fin 0))
  (((pre.encode (S.prefixMatrix t) (S.prefix_isometry t)).reindex
    (cutBasisEquiv (physicalCut order s))).marginalRight)

private theorem original_diagonal {L : ℕ} (x : History order L) (s t : ℕ) (b : Bool) :
    referenceBlock (referenceMarginal order x t (physicalCut order s) (zeroFlags _))
      (bitBasis b) (bitBasis b) = (1/2 : ℂ) • (classicalMarginal order x s t b).matrix := by
  let S := nativeSampledSchedule order x
  let U := S.prefixMatrix t
  let hU := S.prefix_isometry t
  let cut := cutBasisEquiv (physicalCut order s)
  let f := zeroFlags (Fin 0)
  ext a d
  change (∑ z : Basis (Hole order s), (SixBirdsBH.Limits.NativeCoherentClassical.physicalEvolution U hU
    (quantumScheduleInitial (D:=Fin 1) (Z:=Fin (2*h)) f)).matrix
      (cut.symm (a,z),bitBasis b) (cut.symm (d,z),bitBasis b)) =
    (1/2 : ℂ) * ∑ z : Basis (Hole order s),
      ((classicalConditioned (Z:=Fin (2*h)) (fun _ => b) f).encode U hU).matrix
        (cut.symm (a,z)) (cut.symm (d,z))
  simp_rw [bitBasis,SixBirdsBH.Limits.NativeCoherentClassical.physical_quantum_diagonal,
    card_bitBasis]
  rw [Finset.mul_sum]
  norm_num

/-- The actual selected classical inputs recover with error at most a quarter
on every proper late nested cut on the good event. Depth includes the read. -/
theorem selected_late_classical {L : ℕ} (x : History order L) (w s t : ℕ)
    (hs : h+1+w ≤ s) (hs' : s < 2*h+1) (ht : 0 < t)
    (hg : ¬lateDefectFailure order w x) :
    ∃ k : MultiCode (Radiation order s) BitBasis 4 (decoderDepth (Radiation order s)+1),
      k.1.val = 4 ∧ multiMeasurementRounds k.2.1.val = 1 ∧
      ∀ b, (3/4:ℝ) ≤ (codeReadout k (classicalMarginal order x s t b)).mass (bitBasis b) := by
  obtain ⟨c,hc,hF⟩ := selected_late_native_bell order x w s t hs hs' ht hg
  obtain ⟨k,hk,hread,hscore⟩ := charged_classical_return c
    (referenceMarginal order x t (physicalCut order s) (zeroFlags _))
    (classicalMarginal order x s t) (original_diagonal order x s t)
  exact ⟨k,hk.trans hc,hread,fun b => by linarith [hscore b]⟩

/-- The first `s` wires at clock `t` consist of the emitted radiation and
exactly the intervening `s-t` still-interior wires. The chart preserves every
wire's physical name. -/
theorem nested_access (c : EvaporationClock (2*h+1)) (s : ℕ)
    (ht : c.val ≤ s) (hs : s ≤ 2*h+1) :
    ∃ J : Finset (Physical (Fin (2*h))), LegalInterior (order:=order) c J ∧
      J.card = s-c.val ∧
      ∃ chart : Selected (accessSet (order:=order) c J) ≃ Radiation order s,
        ∀ p, (chart p).val = p.val := by
  let J := Finset.univ.filter (fun p : Physical (Fin (2*h)) =>
    c.val ≤ (order p).val ∧ (order p).val < s)
  let sc : EvaporationClock (2*h+1) := ⟨s,by omega⟩
  have hl : LegalInterior (order:=order) c J := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  have hA : accessSet (order:=order) c J = radiationSet (order:=order) sc := by
    ext p
    simp only [accessSet,radiationSet,J,Finset.mem_union,Finset.mem_filter,
      Finset.mem_univ,true_and,sc]
    omega
  have hCard := access_card (order:=order) sc ∅ (by simp [LegalInterior])
  have hR : (radiationSet (order:=order) sc).card = s := by
    simpa [accessSet,sc] using hCard
  have hJ := access_card (order:=order) c J hl
  rw [hA,hR] at hJ
  have hp (p : Physical (Fin (2*h))) : p ∈ accessSet (order:=order) c J ↔ (order p).val < s := by
    rw [hA]
    simp [radiationSet,sc]
  exact ⟨J,hl,by omega,Equiv.subtypeEquivRight hp,fun _ => rfl⟩

/-- Both charged targets on a prefix in the original radiation chart. -/
def properLateTargets {L : ℕ} (x : History order L) (s t : ℕ) : Prop :=
    (∃ c : Code (Radiation order s) (Fin 1) 4 (decoderDepth (Radiation order s)),
        c.val.1.1.val = 4 ∧ ApproxSuccess c
      (referenceMarginal order x t (physicalCut order s) (zeroFlags _)) (Real.pi/10)) ∧
    (∃ k : MultiCode (Radiation order s) BitBasis 4 (decoderDepth (Radiation order s)+1),
      k.1.val = 4 ∧ multiMeasurementRounds k.2.1.val = 1 ∧
      ∀ b, 1-Real.pi/10 ≤ (codeReadout k (classicalMarginal order x s t b)).mass (bitBasis b))

private theorem selected_late_targets {L : ℕ} (x : History order L) (w s t : ℕ)
    (hs : h+1+w ≤ s) (hs' : s < 2*h+1) (ht : 0 < t)
    (hg : ¬lateDefectFailure order w x) : properLateTargets order x s t := by
  refine ⟨selected_late_native_target order x w s t hs hs' ht hg,?_⟩
  obtain ⟨k,hk,hread,hscore⟩ := selected_late_classical order x w s t hs hs' ht hg
  exact ⟨k,hk,hread,fun b => (by linarith [Real.pi_gt_three] : 1-Real.pi/10 ≤ 3/4).trans (hscore b)⟩

/-- On the original selected law, one event controls both operational
criteria at the same tolerance and on all proper admissible nested cuts. -/
theorem selected_late_joint_failure (q : Physical (Fin (2*h)))
    (net : SelectedExactRecovery.Source (2*h)) (w : ℕ) :
    eventMass (selectedLaw order q net) (fun x => ∃ s t : ℕ, h+1+w ≤ s ∧ s < 2*h+1 ∧ 0 < t ∧ t ≤ s ∧
      ¬properLateTargets order x s t) ≤ min 1 (256/(4:ℝ)^w + 192/(2:ℝ)^(h+1+w)) := by
  refine (eventMass_mono _ _ (lateDefectFailure order w) ?_).trans
    (selected_late_defect_failure order q net w)
  rintro x ⟨s,t,hs,hs',ht,_,hn⟩
  by_contra hd
  exact hn (selected_late_targets order x w s t hs hs' ht hd)

/-- At complete access, return from the prefix chart to the original wire
names. This equivalence forgets only the proof of radiation membership. -/
def fullRadiationWires : Radiation order (2*h+1) ≃ Physical (Fin (2*h)) where
  toFun := Subtype.val
  invFun p := ⟨p,(order p).isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance terminalHoleBasis : Unique (Basis (Hole order (2*h+1))) where
  default := zeroWord _
  uniq a := by
    funext p
    exact False.elim (Nat.not_lt_of_ge p.property (order p.val).isLt)

private theorem terminal_glue (r : Basis (Radiation order (2*h+1)))
    (z : Basis (Hole order (2*h+1))) :
    (cutBasisEquiv (physicalCut order (2*h+1))).symm (r,z) =
      wireBasisEquiv (fullRadiationWires order) r := by
  funext p
  change Sum.elim r z (physicalCut order (2*h+1) p) = r ((fullRadiationWires order).symm p)
  have hp : physicalCut order (2*h+1) p = Sum.inl ⟨p,(order p).isLt⟩ :=
    dif_pos (order p).isLt
  rw [hp]
  rfl

private theorem full_physical_block (ρ : Density (Basis (Physical (Fin (2*h)))))
    : (((ρ.reindex (cutBasisEquiv (physicalCut order (2*h+1)))).marginalRight).reindex
        (wireBasisEquiv (fullRadiationWires order))) = ρ := by
  apply SixBirdsBH.Evaporation.density_ext
  ext a b
  let e := wireBasisEquiv (fullRadiationWires order)
  change (∑ z : Basis (Hole order (2*h+1)), ρ.matrix
    ((cutBasisEquiv (physicalCut order (2*h+1))).symm (e.symm a,z))
    ((cutBasisEquiv (physicalCut order (2*h+1))).symm (e.symm b,z))) = _
  rw [Fintype.sum_unique,terminal_glue,terminal_glue,e.apply_symm_apply,e.apply_symm_apply]

private theorem full_reference_source {L : ℕ} (x : History order L) (t : ℕ) :
    (referenceMarginal order x t (physicalCut order (2*h+1)) (zeroFlags _)).reindex
      (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (fullRadiationWires order))) =
    conditionedFullSource ((nativeSampledSchedule order x).prefixMatrix t)
      ((nativeSampledSchedule order x).prefix_isometry t) (zeroFlags (Fin 0)) := by
  let S := nativeSampledSchedule order x
  let e := wireBasisEquiv (fullRadiationWires order)
  let ρ := SixBirdsBH.Limits.NativeCoherentClassical.physicalEvolution (S.prefixMatrix t)
    (S.prefix_isometry t) (quantumScheduleInitial (D:=Fin 1) (Z:=Fin (2*h)) (zeroFlags (Fin 0)))
  apply SixBirdsBH.Evaporation.density_ext
  ext ⟨r,a⟩ ⟨u,b⟩
  change (∑ z : Basis (Hole order (2*h+1)), ρ.matrix
    ((cutBasisEquiv (physicalCut order (2*h+1))).symm (e.symm a,z),r)
    ((cutBasisEquiv (physicalCut order (2*h+1))).symm (e.symm b,z),u)) =
    ρ.matrix (a,r) (b,u)
  rw [Fintype.sum_unique,terminal_glue,terminal_glue,e.apply_symm_apply,e.apply_symm_apply]

def fullAccessTargets {L : ℕ} (x : History order L) (t : ℕ) : Prop :=
    let m := ((nativeSampledSchedule order x).prefixWord t).length
    (∃ c : Code (Physical (Fin (2*h))) (Fin 1) 0 (7*m), ExactSuccess c
      ((referenceMarginal order x t (physicalCut order (2*h+1)) (zeroFlags _)).reindex
        (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv (fullRadiationWires order))))) ∧
    (∃ k : MultiCode (Physical (Fin (2*h))) BitBasis 0 (7*m+1),
      multiMeasurementRounds k.2.1.val = 1 ∧
      ∀ b, (codeReadout k ((classicalMarginal order x (2*h+1) t b).reindex
        (wireBasisEquiv (fullRadiationWires order)))).mass (bitBasis b) = 1)

/-- At full access, the original finite history has the exact inverse
decoder, with zero fresh ancillas. The paid classical read has probability
one on both inputs. The input chart here is just the original wire names. -/
theorem selected_full_recovery {L : ℕ} (x : History order L) (t : ℕ) :
    fullAccessTargets order x t := by
  let S := nativeSampledSchedule order x
  let w := S.prefixWord t
  let ρ := conditionedFullSource (S.prefixMatrix t) (S.prefix_isometry t) (zeroFlags (Fin 0))
  let σ (b : Bool) := (classicalConditioned (Z:=Fin (2*h)) (fun _ => b)
    (zeroFlags (Fin 0))).encode (S.prefixMatrix t) (S.prefix_isometry t)
  have hσ (b : Bool) : (classicalMarginal order x (2*h+1) t b).reindex
      (wireBasisEquiv (fullRadiationWires order)) = σ b :=
    full_physical_block order (σ b)
  have hdiag (b : Bool) : referenceBlock ρ (bitBasis b) (bitBasis b) = (1/2 : ℂ) • (σ b).matrix := by
    ext p q
    change (SixBirdsBH.Limits.NativeCoherentClassical.physicalEvolution (S.prefixMatrix t)
      (S.prefix_isometry t) (quantumScheduleInitial (D:=Fin 1) (Z:=Fin (2*h)) (zeroFlags (Fin 0)))).matrix
        (p,bitBasis b) (q,bitBasis b) = (1/2 : ℂ)*(σ b).matrix p q
    rw [bitBasis,SixBirdsBH.Limits.NativeCoherentClassical.physical_quantum_diagonal,card_bitBasis]
    norm_num [σ]
  have hExact : ExactSuccess (fullDecoder w) ρ := fullDecoder_conditioned_exact w _
  dsimp only [fullAccessTargets]
  rw [full_reference_source order x t]
  refine ⟨⟨fullDecoder w,hExact⟩,?_⟩
  obtain ⟨k,_,hread,hscore⟩ := charged_classical_return (fullDecoder w) ρ σ hdiag
  have hF : quantumBellFidelity (run (fullDecoder w) ρ) = 1 := by
    rw [(exact_success_iff _ _).mp hExact,quantum_bell_fidelity_one]
  refine ⟨k,hread,fun b => ?_⟩
  rw [hσ]
  exact le_antisymm ((codeReadout k (σ b)).mass_le_one _) (by linarith [hscore b])

/-- Both late upper-budget witnesses on one legal access. At a proper cut
the targets are approximate. At full access both targets have exact codes. -/
def legalLateTargets {L : ℕ} (x : History order L) (w : ℕ)
    (c : EvaporationClock (2*h+1)) : Prop :=
  let s := min (2*h+1) (max c.val (h+1+w))
  ∃ J : Finset (Physical (Fin (2*h))), LegalInterior (order:=order) c J ∧
    J.card = s-c.val ∧
    ∃ chart : Selected (accessSet (order:=order) c J) ≃ Radiation order s,
      (∀ p, (chart p).val = p.val) ∧
      ((s < 2*h+1 ∧ properLateTargets order x s c.val) ∨
        (s = 2*h+1 ∧ fullAccessTargets order x c.val))

theorem selected_late_schedule {L : ℕ} (x : History order L) (w : ℕ)
    (c : EvaporationClock (2*h+1)) (ht : 0 < c.val) (hg : ¬lateDefectFailure order w x) :
    legalLateTargets order x w c := by
  let s := min (2*h+1) (max c.val (h+1+w))
  have hc := c.isLt
  obtain ⟨J,hJ,hcard,chart,hchart⟩ := nested_access order c s (by dsimp [s]; omega) (by dsimp [s]; omega)
  refine ⟨J,hJ,hcard,chart,hchart,?_⟩
  by_cases hs : s < 2*h+1
  · refine Or.inl ⟨hs,selected_late_targets order x w s c.val ?_ hs ht hg⟩
    dsimp [s] at hs ⊢
    omega
  · exact Or.inr ⟨by dsimp [s] at hs ⊢; omega,selected_full_recovery order x c.val⟩

theorem selected_late_schedule_failure (q : Physical (Fin (2*h)))
    (net : SelectedExactRecovery.Source (2*h)) (w : ℕ) :
    eventMass (selectedLaw order q net)
      (fun x => ∃ c : EvaporationClock (2*h+1), 0 < c.val ∧ ¬legalLateTargets order x w c) ≤
      min 1 (256/(4:ℝ)^w + 192/(2:ℝ)^(h+1+w)) := by
  refine (eventMass_mono _ _ (lateDefectFailure order w) ?_).trans
    (selected_late_defect_failure order q net w)
  rintro x ⟨c,ht,hn⟩
  by_contra hg
  exact hn (selected_late_schedule order x w c ht hg)

#print axioms selected_late_classical
#print axioms nested_access
#print axioms selected_late_joint_failure
#print axioms selected_full_recovery
#print axioms selected_late_schedule
#print axioms selected_late_schedule_failure

end SixBirdsBH.Closure.Approximate.SelectedLateClassical
