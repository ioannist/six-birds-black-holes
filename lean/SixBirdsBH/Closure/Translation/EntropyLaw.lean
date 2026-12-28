import SixBirdsBH.Closure.Layer
import SixBirdsBH.Prediction.GridEnsemble
import SixBirdsBH.Information.PointKernel

/-! ORIGINAL statistical Hawking/island readout on the accepted formed layer.

This is the primary model's intrinsic Renyi-2 entropy in bits and its fixed
floor/clamp grid. On its accepted flat stabilizer sources the old exact-grid
returns apply. A sampled measurement outcome is not this exact statistical
coordinate. The full characteristic polynomial earns its factorization,
without a supplied eigenvalue/entropy law or an unknown-source label input.
The actual next coordinate is computed from the original schedule clock and
original radiation. Candidate island agreement is a conclusion to test.
KL is in nats and may be infinite; its null rows retain the original prior.
-/
noncomputable section
open scoped BigOperators Matrix ENNReal ComplexOrder

namespace SixBirdsBH.Closure.Translation.EntropyLaw

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Architecture
open SixBirdsBH.Prediction SixBirdsBH.Information
open SixBirdsBH.Closure.ClockDescriptions
attribute [local instance] Classical.propDecidable

theorem purity_of_charpoly {I : Type} [Fintype I] [DecidableEq I]
    (rho sigma : Density I) (h : rho.matrix.charpoly=sigma.matrix.charpoly) :
    purity rho=purity sigma := by
  have he := (rho.positive.isHermitian.eigenvalues_eq_eigenvalues_iff
    sigma.positive.isHermitian).mpr h
  rw [purity_spectral,purity_spectral,he]

theorem bits_of_charpoly {I : Type} [Fintype I] [DecidableEq I]
    (rho sigma : Density I) (h : rho.matrix.charpoly=sigma.matrix.charpoly) :
    renyiTwoBits rho=renyiTwoBits sigma := by
  rw [renyiTwoBits_eq_purity,renyiTwoBits_eq_purity]
  change -Real.log (purity rho)/Real.log 2 = -Real.log (purity sigma)/Real.log 2
  rw [purity_of_charpoly rho sigma h]

/-- A function of the actual canonical polynomial key. Any representative
gives the SAME entropy by the proved spectral identity above. -/
def spectrumBits {I H : Type} [Fintype I] [DecidableEq I]
    (source : H → Density I) (key : ReachedSpectrum source) : ℝ :=
  renyiTwoBits (source (Classical.choose key.property))

theorem spectrumBits_return {I H : Type} [Fintype I] [DecidableEq I]
    (source : H → Density I) (h : H) :
    spectrumBits source ((reachedSpectralEncoding source).key h)=renyiTwoBits (source h) := by
  apply bits_of_charpoly
  exact Classical.choose_spec ((reachedSpectralEncoding source).key h).property

variable {n : ℕ} {H : Type} [Fintype H]
  {W : Fin (n+1) → Type} [∀ t,Fintype (W t)] [∀ t,DecidableEq (W t)]

abbrev Spectrum (source : ∀ t, H → Density (Basis (W t))) (t : Fin (n+1)) : Type :=
  ReachedSpectrum (source t)

/-- Only the current clock and its actual spectral key are read. Local-law
bins may be present but cannot leak a source identifier into this decoder. -/
def clockReadout (source : ∀ t, H → Density (Basis (W t))) {k N : ℕ}
    (v : ClockView W (Spectrum source) k N) : GridState n :=
  (v.1,entropyIndex n (spectrumBits (source v.1) v.2.2.1))

theorem clockReadout_return (source : ∀ t, H → Density (Basis (W t)))
    (clock : H → Fin (n+1)) (k N : ℕ) (h : H) :
    clockReadout source
      (sourceClockView source (fun t => reachedSpectralEncoding (source t)) clock k N h) =
      (clock h,entropyIndex n (renyiTwoBits (source (clock h) h))) := by
  change (clock h,entropyIndex n (spectrumBits (source (clock h))
    ((reachedSpectralEncoding (source (clock h))).key h))) = _
  rw [spectrumBits_return]

variable {P E : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  [DecidableEq H] {order : P ≃ Fin n}
  (S : LegalSchedule order) (rho : H → Density (Basis P × Basis E))

/-- The ORIGINAL schedule's radiation entropy, with the original total grid
and absorbing clock. No island trajectory is installed here. -/
def observation (h : EvaporationClock n × H) : GridState n :=
  (h.1,entropyIndex n (S.entropy (rho h.2) h.1.val))

def descriptionCode (k N : ℕ) : OriginalDescriptions.Code S rho (GridState n) k N :=
  Classical.choose (every_clock_map_has_code (0,0)
    (clockReadout (OriginalDescriptions.radiation S rho) (k:=k) (N:=N)))

/-- A genuine code of the formed description grammar returns the ORIGINAL
statistical coordinate at every clock, uniformly over unknown source inputs. -/
theorem description_code_return (k N : ℕ) (h : EvaporationClock n × H) :
    run (descriptionCode S rho k N) (OriginalDescriptions.view S rho k N h) =
      observation S rho h := by
  rw [show run (descriptionCode S rho k N) (OriginalDescriptions.view S rho k N h) =
      clockReadout (OriginalDescriptions.radiation S rho)
        (OriginalDescriptions.view S rho k N h) from
    Classical.choose_spec (every_clock_map_has_code (0,0)
      (clockReadout (OriginalDescriptions.radiation S rho) (k:=k) (N:=N))) _]
  unfold observation
  rw [S.entropy_of_le (rho h.2) h.1.val (by have := h.1.isLt; omega)]
  exact clockReadout_return (OriginalDescriptions.radiation S rho) Prod.fst k N h

def trueRows (mu : FiniteLaw (EvaporationClock n × H)) :
    GridState n → FiniteLaw (GridState n) :=
  mu.conditional (observation S rho)
    (fun h => FiniteLaw.point (observation S rho (scheduleMicroNext h)))

def lawError (mu : FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → FiniteLaw (GridState n)) : ℝ≥0∞ :=
  misspecification mu (observation S rho)
    (fun h => FiniteLaw.point (observation S rho (scheduleMicroNext h))) candidate

def hiddenness (mu : FiniteLaw (EvaporationClock n × H)) : ℝ≥0∞ :=
  intrinsicDeficit mu (observation S rho)
    (fun h => FiniteLaw.point (observation S rho (scheduleMicroNext h)))

/-- Both directions on supported rows, for the actual original statistical
next-clock data. This is not uniqueness of microscopic unitaries. -/
theorem law_zero_iff (mu : FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → FiniteLaw (GridState n)) :
    lawError S rho mu candidate=0 ↔
      ∀ y,0 < (mu.push (observation S rho)).mass y → trueRows S rho mu y=candidate y :=
  weightedKL_eq_zero_iff _ _ _

/-- The ORIGINAL island law agrees exactly iff every supported original
statistical successor follows it. The equivalence does not assert agreement. -/
theorem island_zero_iff (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ) :
    lawError S rho mu (islandKernel m)=0 ↔
      ∀ h,0 < mu.mass h →
        observation S rho (scheduleMicroNext h)=islandNext m (observation S rho h) :=
  misspecification_point_zero_iff _ _ _ _

/-- A positive island mismatch has INFINITE unregularized law error.
No finite tolerance for this deterministic KL residual is licensed. -/
theorem island_top_iff (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ) :
    lawError S rho mu (islandKernel m)=∞ ↔
      ∃ h,0 < mu.mass h ∧
        observation S rho (scheduleMicroNext h)≠islandNext m (observation S rho h) := by
  have hd := markov_kl_decomposition mu (observation S rho)
    (fun h => FiniteLaw.point (observation S rho (scheduleMicroNext h))) (islandKernel m)
  have hf := intrinsicDeficit_ne_top mu (observation S rho)
    (fun h => FiniteLaw.point (observation S rho (scheduleMicroNext h)))
  have ht := point_prediction_top_iff mu (observation S rho)
    (fun h => observation S rho (scheduleMicroNext h)) (islandNext m)
  unfold islandKernel at hd
  rw [hd,ENNReal.add_eq_top] at ht
  simpa only [lawError,islandKernel,hf,false_or,point_mismatch_pos_iff,Function.comp_apply] using ht

theorem hiddenness_zero_iff (mu : FiniteLaw (EvaporationClock n × H)) :
    hiddenness S rho mu=0 ↔
      ∀ h j,0 < mu.mass h → 0 < mu.mass j →
        observation S rho h=observation S rho j →
        observation S rho (scheduleMicroNext h)=observation S rho (scheduleMicroNext j) := by
  exact intrinsicDeficit_zero_iff_fiber_constant _ _ _ |>.trans (by
    simp only [point_laws_equal_iff])

/-- Unsupported rows retain the original-prior successor distribution. -/
theorem null_row (mu : FiniteLaw (EvaporationClock n × H)) (y : GridState n)
    (hy : (mu.push (observation S rho)).mass y=0) :
    trueRows S rho mu y = mu.push (fun h => observation S rho (scheduleMicroNext h)) := by
  unfold trueRows FiniteLaw.conditional FiniteLaw.posterior
  rw [dif_pos hy]
  apply FiniteLaw.ext
  intro z
  change (∑ h,mu.mass h*(if z=observation S rho (scheduleMicroNext h) then 1 else 0)) =
    ∑ h,if observation S rho (scheduleMicroNext h)=z then mu.mass h else 0
  apply Finset.sum_congr rfl
  intro h _
  by_cases he : observation S rho (scheduleMicroNext h)=z
  · simp only [he,ite_true,mul_one]
  · simp only [if_neg he,if_neg (Ne.symm he),mul_zero]

/-- Terminal absorption is asserted on actual support. Null terminal rows
keep the previous totalization convention, rather than being silently fitted. -/
theorem terminal_row (mu : FiniteLaw (EvaporationClock n × H)) (y : GridState n)
    (hy : 0 < (mu.push (observation S rho)).mass y) (ht : y.1=terminalClock n) :
    trueRows S rho mu y=FiniteLaw.point y :=
  grid_conditional_terminal mu (observation S rho) (fun _ => rfl) y hy ht

section ActualLayer

variable {cap : ℕ} {F : Fin (n+1) → Type} [∀ t,Fintype (F t)]
  {lim : TemporalProgram.Limits}
  (Ω K : Sigma F → Type) [∀ i,Fintype (Ω i)] [∀ i,DecidableEq (Ω i)]
  [∀ i,Fintype (K i)] [∀ i,DecidableEq (K i)]
  (support : Sigma F → Finset P)
  (primitive : ∀ i : Sigma F,
    SixBirdsBH.Instruments.Instrument (Basis (SixBirdsBH.Recovery.Selected (support i)))
      (Basis (SixBirdsBH.Recovery.Selected (support i))) (Ω i) (K i))

/-- Source-to-layer return for THIS exact entropy readout of an admitted
bare chronology. The old statistical transition is therefore a readout of
the actual coupled layer, not an unrelated prescribed scalar trajectory. -/
theorem bare_entropy_return (k N : ℕ) (t : Fin (n+1)) (hl : t.val≤lim.length) (h : H) :
    let c := Layer.bareContext (order:=order) (cap:=cap) (F:=F) (lim:=lim) t hl
    let x : H × Sigma (CompiledContexts.Outcome Ω) :=
      (h,⟨c,(((),Layer.bareHistory Ω t.val (by have := t.isLt; omega)),())⟩)
    clockReadout
      (OperationalView.postRadiation CompiledContexts.setting
        (CompiledContexts.family (cap:=cap) (lim:=lim) Ω K support primitive S)
        (Layer.referenceSource rho) order)
      (Layer.view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N x) =
        observation S rho (t,h) := by
  let c := Layer.bareContext (order:=order) (cap:=cap) (F:=F) (lim:=lim) t hl
  let x : H × Sigma (CompiledContexts.Outcome Ω) :=
    (h,⟨c,(((),Layer.bareHistory Ω t.val (by have := t.isLt; omega)),())⟩)
  have joined := Layer.bare_context_source_join (cap:=cap) (lim:=lim)
    Ω K support primitive S rho k N t hl h
  have hr : OperationalView.postRadiation CompiledContexts.setting
      (CompiledContexts.family (cap:=cap) (lim:=lim) Ω K support primitive S)
      (Layer.referenceSource rho) order t x = OriginalDescriptions.radiation S rho t (t,h) := joined.2.1
  have hc : Contexts.endClock order cap F lim x.2.1=t := Layer.bare_context_endClock t hl
  change clockReadout _ (Layer.view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N x) = _
  rw [show Layer.view (cap:=cap) (lim:=lim) Ω K support primitive S rho k N x =
      sourceClockView _ (fun u => reachedSpectralEncoding _)
        (fun z => Contexts.endClock order cap F lim z.2.1) k N x from rfl]
  rw [clockReadout_return,hc,hr]
  change (t,entropyIndex n (renyiTwoBits (OriginalDescriptions.radiation S rho t (t,h)))) =
    (t,entropyIndex n (S.entropy (rho h) t.val))
  rw [S.entropy_of_le (rho h) t.val (by have := t.isLt; omega)]
  rfl

end ActualLayer

section Primary

variable {D G Z : Type} [Fintype D] [DecidableEq D] [Fintype G] [DecidableEq G]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires D G Z ≃ Fin n}

theorem classical_source_return (S : LegalSchedule order)
    (h : EvaporationClock n × ((D → Bool) × (G → Bool))) :
    observation S (fun x => classicalScheduleInitial (Z:=Z) x.1 x.2) h =
      classicalGridObservation S h := rfl

theorem quantum_source_return (S : LegalSchedule order)
    (h : EvaporationClock n × (G → Bool)) :
    observation S (fun x => quantumScheduleInitial (D:=D) (Z:=Z) x) h =
      quantumGridObservation S h := rfl

end Primary

#print axioms purity_of_charpoly
#print axioms bits_of_charpoly
#print axioms spectrumBits
#print axioms spectrumBits_return
#print axioms Spectrum
#print axioms clockReadout
#print axioms clockReadout_return
#print axioms observation
#print axioms descriptionCode
#print axioms description_code_return
#print axioms trueRows
#print axioms lawError
#print axioms hiddenness
#print axioms law_zero_iff
#print axioms island_zero_iff
#print axioms island_top_iff
#print axioms hiddenness_zero_iff
#print axioms null_row
#print axioms terminal_row
#print axioms bare_entropy_return
#print axioms classical_source_return
#print axioms quantum_source_return

end SixBirdsBH.Closure.Translation.EntropyLaw
