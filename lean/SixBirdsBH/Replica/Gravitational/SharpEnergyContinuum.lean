import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The free positive-frequency radiation energy on the full countable
sector family. The argument works with arbitrary coefficient spaces for
body, polarizations and retained references. -/
noncomputable section
open scoped ENNReal
open MeasureTheory MeasureTheory.Measure Set Filter
attribute [local instance] Classical.propDecidable

namespace SixBirdsBH.Replica.Gravitational

private def positiveFrequency : Measure ℝ := volume.restrict (Ioi 0)
private instance : SigmaFinite positiveFrequency := inferInstanceAs (SigmaFinite (volume.restrict (Ioi 0)))

/-- Positive-frequency product Lebesgue measure in the `n`-photon sector. -/
def radiationFrequencies (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => positiveFrequency)

private instance (n : ℕ) : SigmaFinite (radiationFrequencies n) :=
  inferInstanceAs (SigmaFinite (Measure.pi (fun _ : Fin n => positiveFrequency)))

/-- The actual multiplication energy, with no energy-bin replacement. -/
def radiationEnergy {n : ℕ} (ω : Fin n → ℝ) : ℝ := ∑ i, ω i

theorem radiationEnergy_measurable (n : ℕ) :
    Measurable (radiationEnergy (n := n)) := by
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i

/-- Fubini exposes a freely varying positive frequency in every nonvacuum
sector. Hence the full sector energy law is absolutely continuous. -/
theorem radiationEnergy_absolutelyContinuous (n : ℕ) :
    (radiationFrequencies (n + 1)).map radiationEnergy ≪ (volume : Measure ℝ) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hnull => ?_
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let ν := positiveFrequency.prod (radiationFrequencies n)
  have he : MeasurePreserving e (radiationFrequencies (n + 1)) ν :=
    measurePreserving_piFinSuccAbove (fun _ => positiveFrequency) 0
  let energy (p : ℝ × (Fin n → ℝ)) := p.1 + radiationEnergy p.2
  have heq (ω : Fin (n + 1) → ℝ) : radiationEnergy ω = energy (e ω) := by
    simp [radiationEnergy, energy, e, Fin.sum_univ_succ, Fin.tail]
  have hm : Measurable energy := measurable_fst.add ((radiationEnergy_measurable n).comp measurable_snd)
  have hev : ∀ᵐ p ∂ν, energy p ∉ s := by
    change ∀ᵐ p ∂positiveFrequency.prod (radiationFrequencies n), p ∉ energy ⁻¹' s
    rw [ae_prod_iff_ae_ae (hm hs).compl]
    apply (ae_ae_comm (hm hs).compl).mpr
    refine ae_of_all _ fun ω => ?_
    have ht := measurePreserving_add_right (volume : Measure ℝ) (radiationEnergy ω)
    have hz : (volume : Measure ℝ) ((fun x => x + radiationEnergy ω) ⁻¹' s) = 0 := by
      rw [← map_apply ht.measurable hs, ht.map_eq, hnull]
    have hpositive : positiveFrequency ((fun x => x + radiationEnergy ω) ⁻¹' s) = 0 := by
      rw [positiveFrequency, Measure.restrict_apply (ht.measurable hs)]
      exact measure_mono_null inter_subset_left hz
    simpa only [Set.mem_preimage, ae_iff, not_not] using hpositive
  have hsource : ∀ᵐ ω ∂radiationFrequencies (n + 1), radiationEnergy ω ∉ s := by
    filter_upwards [he.quasiMeasurePreserving.ae hev] with ω hω
    simpa only [heq] using hω
  rw [Measure.map_apply (radiationEnergy_measurable _) hs]
  simpa only [ae_iff, not_not] using hsource

theorem radiationEnergy_level_null (n : ℕ) (E : ℝ) :
    radiationFrequencies (n + 1) {ω | radiationEnergy ω = E} = 0 := by
  have h := radiationEnergy_absolutelyContinuous n (measure_singleton E : (volume : Measure ℝ) {E} = 0)
  rwa [Measure.map_apply (radiationEnergy_measurable _) (measurableSet_singleton E)] at h

section SpectralProjection

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}

/-- Multiplication by the inverse image of a Borel spectral set. -/
def lpSpectralProjection (energy : Ω → ℝ) (he : Measurable energy)
    (A : Set ℝ) (hA : MeasurableSet A) (f : Lp E 2 μ) : Lp E 2 μ :=
  ((Lp.memLp f).indicator (he hA)).toLp ((energy ⁻¹' A).indicator f)

theorem coe_lpSpectralProjection (energy : Ω → ℝ) (he : Measurable energy)
    (A : Set ℝ) (hA : MeasurableSet A) (f : Lp E 2 μ) :
    lpSpectralProjection energy he A hA f =ᵐ[μ] (energy ⁻¹' A).indicator f :=
  MemLp.coeFn_toLp _

theorem lpSpectralProjection_eq_zero_of_null (energy : Ω → ℝ) (he : Measurable energy)
    (A : Set ℝ) (hA : MeasurableSet A) (f : Lp E 2 μ) (hn : μ (energy ⁻¹' A) = 0) :
    lpSpectralProjection energy he A hA f = 0 := by
  have hae : ∀ᵐ x ∂μ, x ∉ energy ⁻¹' A := by simpa only [ae_iff, not_not] using hn
  apply Lp.ext
  filter_upwards [coe_lpSpectralProjection energy he A hA f,
    hae, Lp.coeFn_zero E 2 μ] with x hx hn hzero
  exact hx.trans ((Set.indicator_of_notMem hn _).trans hzero.symm)

end SpectralProjection

section SharpBody

variable {Q : Type*} {Coeff : Q → ℕ → Type*} [∀ q n, NormedAddCommGroup (Coeff q n)]

/-- The vacuum coefficients and every positive particle-number wavefunction.
Symmetric square-summable Fock vectors have this representation. -/
def SharpSectorState (Coeff : Q → ℕ → Type*) [∀ q n, NormedAddCommGroup (Coeff q n)] :=
  (∀ q, Coeff q 0) × (∀ q n, Lp (Coeff q (n + 1)) 2 (radiationFrequencies (n + 1)))

/-- The free spectral projection of the sharp-body and free-field sum.
It acts on every particle sector while leaving coefficient indices intact. -/
def sharpEnergyProjection (mass : Q → ℝ) (A : Set ℝ) (hA : MeasurableSet A)
    (ψ : SharpSectorState Coeff) : SharpSectorState Coeff :=
  (fun q => if mass q ∈ A then ψ.1 q else 0,
    fun q n => lpSpectralProjection (fun ω => mass q + radiationEnergy ω)
      (measurable_const.add (radiationEnergy_measurable _)) A hA (ψ.2 q n))

theorem sharpEnergyProjection_singleton (mass : Q → ℝ) (E : ℝ) (ψ : SharpSectorState Coeff) :
    sharpEnergyProjection mass {E} (measurableSet_singleton E) ψ =
      (fun q => if mass q = E then ψ.1 q else 0, fun _ _ => 0) := by
  apply Prod.ext
  · rfl
  · funext q n
    refine lpSpectralProjection_eq_zero_of_null _ (measurable_const.add (radiationEnergy_measurable _))
      {E} (measurableSet_singleton E) _ ?_
    have he : (fun ω : Fin (n + 1) → ℝ => mass q + radiationEnergy ω) ⁻¹' {E} =
        {ω | radiationEnergy ω = E - mass q} := by
      ext ω
      simp [add_comm (mass q), eq_sub_iff_add_eq]
    rw [he]
    exact radiationEnergy_level_null n _

/-- Strongly free-energy-conserving evolution on a sharp initial shell
cannot create any nonvacuum component. The representation can retain every
body, polarization and reference coefficient in any particle sector. -/
theorem sharp_body_remains_vacuum {State : Type*} (mass : Q → ℝ) (q₀ : Q)
    (sector : State → SharpSectorState Coeff) (P : (A : Set ℝ) → MeasurableSet A → State → State)
    (projection : ∀ A hA ψ, sector (P A hA ψ) = sharpEnergyProjection mass A hA (sector ψ))
    (V : State → State) (conserves : ∀ A hA ψ, P A hA (V ψ) = V (P A hA ψ))
    (hsector : Function.Injective sector) (input : State)
    (vacuum : ∀ q n, (sector input).2 q n = 0)
    (shell : ∀ q, mass q ≠ mass q₀ → (sector input).1 q = 0) :
    (∀ q n, (sector (V input)).2 q n = 0) ∧
      (∀ q, mass q ≠ mass q₀ → (sector (V input)).1 q = 0) := by
  have hinput : P {mass q₀} (measurableSet_singleton (mass q₀)) input = input := by
    apply hsector
    rw [projection, sharpEnergyProjection_singleton]
    apply Prod.ext
    · funext q
      by_cases h : mass q = mass q₀ <;> simp [h, shell]
    · funext q n
      exact (vacuum q n).symm
  have h := projection {mass q₀} (measurableSet_singleton (mass q₀)) (V input)
  rw [conserves, hinput, sharpEnergyProjection_singleton] at h
  constructor
  · intro q n
    exact congrArg (fun ψ : SharpSectorState Coeff => ψ.2 q n) h
  · intro q hq
    simpa only [hq, if_false] using congrArg (fun ψ : SharpSectorState Coeff => ψ.1 q) h

end SharpBody

section FiniteWidth

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The declared band has half-width one quarter of its central gap. -/
def finiteEnergyBand (gap : ℝ) : Measure ℝ :=
  volume.restrict (Icc (gap - gap / 4) (gap + gap / 4))

private instance (gap : ℝ) : SigmaFinite (finiteEnergyBand gap) :=
  inferInstanceAs (SigmaFinite (volume.restrict (Icc (gap - gap / 4) (gap + gap / 4))))

def bandFrequencies (gap : Fin (n + 1) → ℝ) : Measure (Fin (n + 1) → ℝ) :=
  Measure.pi (fun i => finiteEnergyBand (gap i))

def emittedBandFrequencies (gap : Fin (n + 1) → ℝ) : Measure (ℝ × (Fin n → ℝ)) :=
  (finiteEnergyBand (gap 0)).prod (Measure.pi (fun i => finiteEnergyBand (gap i.succ)))

private def separateFrequency (n : ℕ) : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
  MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0

private theorem separateFrequency_measurePreserving (gap : Fin (n + 1) → ℝ) :
    MeasurePreserving (separateFrequency n) (bandFrequencies gap) (emittedBandFrequencies gap) := by
  simpa [bandFrequencies, emittedBandFrequencies, separateFrequency]
    using measurePreserving_piFinSuccAbove (fun i => finiteEnergyBand (gap i)) (0 : Fin (n + 1))

private theorem joinFrequency_measurePreserving (gap : Fin (n + 1) → ℝ) :
    MeasurePreserving (separateFrequency n).symm (emittedBandFrequencies gap) (bandFrequencies gap) :=
  (separateFrequency_measurePreserving gap).symm _

/-- The coordinate reassignment transfers the outgoing band while leaving
every body, polarization and reference amplitude in the coefficient space. -/
def emitFrequency (gap : Fin (n + 1) → ℝ) :
    Lp E 2 (bandFrequencies gap) →ₗᵢ[ℂ] Lp E 2 (emittedBandFrequencies gap) :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (joinFrequency_measurePreserving gap)

theorem coe_emitFrequency (gap : Fin (n + 1) → ℝ) (ψ : Lp E 2 (bandFrequencies gap)) :
    emitFrequency gap ψ =ᵐ[emittedBandFrequencies gap] ψ ∘ (separateFrequency n).symm :=
  Lp.coeFn_compMeasurePreserving ψ (joinFrequency_measurePreserving gap)

theorem emitFrequency_surjective (gap : Fin (n + 1) → ℝ) :
    Function.Surjective (emitFrequency (E := E) gap) := by
  intro ψ
  let pre := Lp.compMeasurePreserving (separateFrequency n) (separateFrequency_measurePreserving gap) ψ
  refine ⟨pre, Lp.ext ?_⟩
  filter_upwards [coe_emitFrequency gap pre,
    (joinFrequency_measurePreserving gap).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving ψ (separateFrequency_measurePreserving gap))] with x hx hpre
  exact hx.trans (hpre.trans (by simp))

/-- The outgoing photon receives its literal frequency coordinate, so the
sum of the remaining body energy and the photon energy has exactly the same
Borel spectral projections, with every coefficient retained. -/
theorem emitFrequency_intertwines (gap : Fin (n + 1) → ℝ) (base : ℝ)
    (A : Set ℝ) (hA : MeasurableSet A) (ψ : Lp E 2 (bandFrequencies gap)) :
    emitFrequency gap (lpSpectralProjection (fun ω => base + radiationEnergy ω)
      (measurable_const.add (radiationEnergy_measurable _)) A hA ψ) =
      lpSpectralProjection (fun p => base + (p.1 + radiationEnergy p.2))
        (measurable_const.add (measurable_fst.add ((radiationEnergy_measurable _).comp measurable_snd)))
        A hA (emitFrequency gap ψ) := by
  let left (ω : Fin (n + 1) → ℝ) := base + radiationEnergy ω
  let right (p : ℝ × (Fin n → ℝ)) := base + (p.1 + radiationEnergy p.2)
  have hl : Measurable left := measurable_const.add (radiationEnergy_measurable _)
  have hr : Measurable right := (measurable_const.add
    (measurable_fst.add ((radiationEnergy_measurable _).comp measurable_snd)))
  change emitFrequency gap (lpSpectralProjection left hl A hA ψ) =
    lpSpectralProjection right hr A hA (emitFrequency gap ψ)
  apply Lp.ext
  filter_upwards [coe_emitFrequency gap (lpSpectralProjection left hl A hA ψ),
    (joinFrequency_measurePreserving gap).quasiMeasurePreserving.ae
      (coe_lpSpectralProjection left hl A hA ψ), coe_emitFrequency gap ψ,
    coe_lpSpectralProjection right hr A hA (emitFrequency gap ψ)] with p hp hleft hψ hright
  have he (ω : Fin (n + 1) → ℝ) : left ω = right (separateFrequency n ω) := by
    simp [left, right, radiationEnergy, separateFrequency, Fin.sum_univ_succ, Fin.tail]
  have he' : left ((separateFrequency n).symm p) = right p := by simpa using he ((separateFrequency n).symm p)
  rw [hp, hright]
  change lpSpectralProjection left hl A hA ψ ((separateFrequency n).symm p) = _
  rw [hleft]
  by_cases hh : right p ∈ A
  · rw [Set.indicator_of_mem (show p ∈ right ⁻¹' A from hh), hψ,
      Set.indicator_of_mem (show (separateFrequency n).symm p ∈ left ⁻¹' A from by
        change left ((separateFrequency n).symm p) ∈ A
        rwa [he'])]
    rfl
  · rw [Set.indicator_of_notMem (show p ∉ right ⁻¹' A from hh),
      Set.indicator_of_notMem (show (separateFrequency n).symm p ∉ left ⁻¹' A from by
        change left ((separateFrequency n).symm p) ∉ A
        rwa [he'])]

/-- Reassigning frequency commutes with every bounded operation on the
coefficient space, which can include arbitrary external reference factors. -/
theorem emitFrequency_commutes_coefficients {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (gap : Fin (n + 1) → ℝ) (T : E →L[ℂ] F) (ψ : Lp E 2 (bandFrequencies gap)) :
    T.compLp (emitFrequency gap ψ) = emitFrequency gap (T.compLp ψ) := by
  apply Lp.ext
  filter_upwards [T.coeFn_compLp (emitFrequency gap ψ), coe_emitFrequency gap ψ,
    coe_emitFrequency gap (T.compLp ψ),
    (joinFrequency_measurePreserving gap).quasiMeasurePreserving.ae (T.coeFn_compLp ψ)] with p hp hψ hT ht
  exact hp.trans ((congrArg T hψ).trans (ht.symm.trans hT.symm))

end FiniteWidth

#print axioms radiationEnergy_absolutelyContinuous
#print axioms sharpEnergyProjection_singleton
#print axioms sharp_body_remains_vacuum
#print axioms emitFrequency_surjective
#print axioms emitFrequency_intertwines
#print axioms emitFrequency_commutes_coefficients

end SixBirdsBH.Replica.Gravitational
