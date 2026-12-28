import SixBirdsBH.Closure.Smoothness.RawBareReadouts
import SixBirdsBH.Closure.Smoothness.RegisteredBothRecords

/-! The three words on the single prepared member. The reference filter
is evaluated on the ordered field state. The actual Bell device and both
registered alternatives receive the same physical producer output. -/
noncomputable section
open scoped Matrix ComplexOrder Kronecker Matrix.Norms.L2Operator InnerProductSpace
namespace SixBirdsBH.Closure.Smoothness.MatchedObservationReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling SixBirdsBH.Instruments
open FilteredPortSource CompletedFlaggedBell GroupedBellRecords RegisteredBellControl
open MatchedPortReadouts FieldPortCalibration OrderedBareHistory FourDReadouts
open InstalledReadouts ReadoutReplacements
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

theorem finite_choice {I : Type} [Fintype I] (cap : I → ℝ)
    (hc : ∀ i, 0 < cap i) (N : ℕ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1/1024 ∧
      (∀ i, share N u < cap i) ∧
      N * share N u ≤ u ∧
      0 < CalibratedPulses.periods (share N u) ∧ 4 ∣ CalibratedPulses.periods (share N u) ∧
      ∃ d : ℝ, 0 < d ∧ 1/(1+Real.exp d) = CalibratedPulses.flip (share N u) := by
  obtain ⟨u,hu,hs,hle,hc'⟩ := simultaneous cap hc N (by norm_num : (0:ℝ) < 1/1024)
  obtain ⟨hp,hq,hr⟩ := allocate N hu hle
  have hh := CalibratedPulses.period_budget hp
  exact ⟨u,hu,hs,hc',hr,hh.1,hh.2.1,(CalibratedPulses.thermal hp hq).2.2⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    {T F : Type} [LinearOrder T] [Fintype T] [Fintype F] [DecidableEq F]
    {R K J B : Type} [Fintype R] [DecidableEq R] [Fintype K] [Fintype J] [Fintype B]
    {N : ℕ} {u : ℝ}

theorem shared (π : Algebra H) (J₀ : Ports → L → H) (hj : Chart π J₀)
    (v w : L) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪v,w⟫_ℂ = 0)
    (x : H) (hx : ‖x‖ = 1) (ρ σ : Density (Port R))
    (hρ : ∀ A, (A * (ports ρ).matrix).trace = ⟪x,π A x⟫_ℂ)
    (V V₀ : Matrix (Fin 4) (Fin 4) ℝ)
    (hV : ∀ i j, |V i j - V₀ i j| < (1/400-energy V₀)/4)
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : HasSum p 1)
    (he : HasSum (fun i : ℕ => (i:ℝ)*p i) (energy V))
    (h0 : p 0 = (⟪x,filtered J₀ v w⟫_ℂ).re^2)
    (hu : 0 < u) (hs : u ≤ 1/1024)
    (M : Instrument (Port R) (Port R) Fine K)
    (h : Observations N u (33/64000) (blocks M σ) (blocks (test R) ρ))
    (scale step reference actual : ℝ) (hM : 0 < scale)
    (hstep : 8*step < 21/100) (hr : reference < 5*step) (ha : actual-reference ≤ 3*step)
    (f : F) (P : T → ℝ) (receipt diary : T)
    (hcal : RawBareReadouts.Calendar N u (outer (ports ρ)) f P receipt diary)
    (Z : Instrument (Port R) (Port R) Qubit J) (bell : Instrument (Port R) (Port R) Fine B) :
    let E := selected M completedRecords
    let εZ := halfDistance (blocks Z σ) (blocks (prior R) σ)
    let εB := halfDistance (blocks (Z.comp bell) σ) (blocks (Z.comp (test R)) σ)
    E.PosSemidef ∧ (1-E).PosSemidef ∧
    mass completedRecords (blocks M σ) = (E*σ.matrix).trace.re ∧
    7/10 < (147559/207360:ℝ) ∧ 147559/207360 < (E*σ.matrix).trace.re ∧
    scale*actual < 21/100*scale ∧
    mass RegisteredBellControl.yes (blocks ((prior R).comp (test R)) σ) ≤ 1/2 ∧
    mass RegisteredBellControl.yes (blocks (Z.comp bell) σ) ≤ 1/2 + εZ + εB ∧
    2/3 < k11EarlyPurityFloor ∧ k11LatePurityCeil < 15/32 ∧
    (∀ t ≤ receipt, k11EarlyPurityFloor < P t ∧ floorBits (P t) = 0) ∧
    (0 < P diary ∧ P diary < k11LatePurityCeil ∧ 1 ≤ floorBits (P diary)) ∧
    receipt < diary ∧
    ∃ t, receipt < t ∧ (∀ s, floorBits (P s) ≤ floorBits (P t)) ∧
      ∀ s < t, floorBits (P s) < floorBits (P t) := by
  have hc := calibrated π J₀ hj v w hv hw ho x hx (ports ρ) hρ V V₀ hV p hp ht he h0
  obtain ⟨hpos,hcap,hm,hq,hy,hclock⟩ :=
    InstalledReadouts.yes ρ hc σ M hu hs h scale step reference actual hM hstep hr ha
  exact ⟨hpos,hcap,hm,hq,hy,hclock,ideal σ,serial σ Z bell,by norm_num [k11EarlyPurityFloor],
    by norm_num [k11LatePurityCeil],
    RawBareReadouts.return_calendar (ports ρ) f P receipt diary hu hs hc hcal⟩

#print axioms finite_choice
#print axioms shared
end SixBirdsBH.Closure.Smoothness.MatchedObservationReturn
