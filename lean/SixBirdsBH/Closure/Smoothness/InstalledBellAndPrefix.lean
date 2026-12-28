import SixBirdsBH.Closure.Smoothness.JointWordErrors
import SixBirdsBH.Closure.Smoothness.WholeBareCalendar
import SixBirdsBH.Closure.Smoothness.MatchedObservationReturn
/-! No product assumption on the actual live parity bank. The measured
instrument acts on the entire input that includes the assigned resources.
Every bare cut uses the same producer and actual readout calendar. -/
noncomputable section
open scoped Matrix ComplexOrder Kronecker Matrix.Norms.L2Operator InnerProductSpace
namespace SixBirdsBH.Closure.Smoothness.InstalledBellAndPrefix
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling SixBirdsBH.Instruments
open FilteredPortSource CompletedFlaggedBell GroupedBellRecords NormalRecordPrices
open MatchedPortReadouts FieldPortCalibration OrderedBareHistory FourDReadouts
open InstalledReadouts WholeRadiationChart ActiveBareLimits JointWordErrors
open SixBirdsBH.Access.TerminalField RawBareReadouts
set_option synthInstance.maxSize 1850
set_option maxHeartbeats 1900000

variable {N : ℕ} {u : ℝ} {S : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {I : Type} [Fintype I] [DecidableEq I]

def observing (N : ℕ) (u : ℝ) (A : ∀ n, Frame I (S n)) (τ : Density I) (p : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (n m : ℕ) (ρ : Density (S n × Fin (m+1))) (k : Fin (m+1) → ℕ),
    |p - purity ρ| ≤ ε ∧ (∀ s, s ≠ 0 → 1 ≤ k s) ∧ RawBareReadouts.energy ρ k ≤ limit ∧
    record N u (1/256+ε) (fun _ : Unit => partialTraceSpec ρ.matrix)
      (fun _ => ((A n).push τ).matrix)

theorem active {A : ∀ n, Frame I (S n)} {τ : Density I} {p : ℝ}
    (hu : u ≤ 1/1024) (h : observing N u A τ p) : RawAt A τ p := by
  intro ε hε
  obtain ⟨n,m,ρ,k,hp,hk,ho,h⟩ := h ε hε
  refine ⟨n,m,ρ,k,hp,hk,ho,?_⟩
  have hh := record_bound h
  simp only [halfDistance,Fintype.sum_unique] at hh
  unfold base
  linarith

variable {T : Type} [LinearOrder T] [Fintype T]

def schedule (N : ℕ) (u : ℝ) (τ : Density Flags) (φ : Density Qubit)
    (P : T → ℝ) (receipt release : T) : Prop :=
  (∀ t < receipt, WholeBareCalendar.Quiet (P t) ∨ observing N u signal τ.marginalRight (P t) ∨
    observing N u pair τ (P t)) ∧ observing N u pair τ (P receipt) ∧
    observing N u diary (WholeRadiationChart.joint τ φ).marginalRight (P release)

omit [Fintype T] in
theorem timeline {τ : Density Flags} {φ : Density Qubit} {P : T → ℝ} {receipt release : T}
    (hu : u ≤ 1/1024) (h : schedule N u τ φ P receipt release) :
    WholeBareCalendar.Calendar τ φ P receipt release := by
  refine ⟨fun t ht => ?_,active hu h.2.1,active hu h.2.2⟩
  exact (h.1 t ht).imp_right (Or.imp (active hu) (active hu))

variable {R K : Type} [Fintype R] [DecidableEq R] [Fintype K]

theorem measured (ρ : Density (Port R))
    (hc : (1/2:ℝ)*traceNorm ((ports ρ).matrix-source.matrix) < 1/20)
    (σ : Density I) (M : Instrument I (Port R) Fine K) (hu : u ≤ 1/1024)
    (h : record N u (33/64000) (blocks M σ) (blocks (test R) ρ))
    (scale step reference actual : ℝ) (hM : 0 < scale)
    (hstep : 8*step < 21/100) (hr : reference < 5*step) (ha : actual-reference ≤ 3*step) :
    let E := selected M completedRecords
    E.PosSemidef ∧ (1-E).PosSemidef ∧
    mass completedRecords (blocks M σ) = (E*σ.matrix).trace.re ∧
    7/10 < (147559/207360:ℝ) ∧ 147559/207360 < (E*σ.matrix).trace.re ∧
    scale*actual < 21/100*scale := by
  have hp := record_bound h
  have hh := (abs_le.mp (mass_stability completedRecords (blocks M σ) (blocks (test R) ρ)
    ((normalized _ _).trans (normalized _ _).symm))).1
  have eq : mass completedRecords (blocks M σ) =
      (selected M completedRecords * σ.matrix).trace.re := event_mass _ _ _
  rw [marginal,eq] at hh
  refine ⟨(selected_effect _ _).1,(selected_effect _ _).2,eq,by norm_num,?_,?_⟩
  · linarith [ideal_mass (ports ρ) hc]
  · rw [mul_comm scale]
    exact mul_lt_mul_of_pos_right (by linarith) hM

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]

theorem same_member (π : Algebra H) (J₀ : Ports → L → H) (hj : Chart π J₀)
    (v w : L) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪v,w⟫_ℂ = 0)
    (x : H) (hx : ‖x‖ = 1) (ρ : Density (Port R))
    (hρ : ∀ A, (A * (ports ρ).matrix).trace = ⟪x,π A x⟫_ℂ)
    (V V₀ : Matrix (Fin 4) (Fin 4) ℝ)
    (hV : ∀ i j, |V i j - V₀ i j| < (1/400-FieldPortCalibration.energy V₀)/4)
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : HasSum p 1)
    (he : HasSum (fun i : ℕ => (i:ℝ)*p i) (FieldPortCalibration.energy V))
    (h0 : p 0 = (⟪x,filtered J₀ v w⟫_ℂ).re^2)
    (σ : Density I) (M : Instrument I (Port R) Fine K) (hu : u ≤ 1/1024)
    (h : record N u (33/64000) (blocks M σ) (blocks (test R) ρ))
    (scale step reference actual : ℝ) (hM : 0 < scale)
    (hstep : 8*step < 21/100) (hr : reference < 5*step) (ha : actual-reference ≤ 3*step)
    (f : Qubit → ℂ) (hf : ∑ i, f i * star (f i) = 1) (P : T → ℝ) (receipt release : T)
    (hcal : schedule N u (outer (ports ρ)) (Density.pure f hf) P receipt release) :
    let E := selected M completedRecords
    E.PosSemidef ∧ (1-E).PosSemidef ∧
    mass completedRecords (blocks M σ) = (E*σ.matrix).trace.re ∧
    7/10 < (147559/207360:ℝ) ∧ 147559/207360 < (E*σ.matrix).trace.re ∧
    scale*actual < 21/100*scale ∧
    2/3 < k11EarlyPurityFloor ∧ k11LatePurityCeil < 15/32 ∧
    (∀ t ≤ receipt, k11EarlyPurityFloor < P t ∧ floorBits (P t) = 0) ∧
    (0 < P release ∧ P release < k11LatePurityCeil ∧ 1 ≤ floorBits (P release)) ∧
    receipt < release ∧
    ∃ t, receipt < t ∧ (∀ s, floorBits (P s) ≤ floorBits (P t)) ∧
      ∀ s < t, floorBits (P s) < floorBits (P t) := by
  have hc := calibrated π J₀ hj v w hv hw ho x hx (ports ρ) hρ V V₀ hV p hp ht he h0
  obtain ⟨hpos,hcap,hm,hq,hy,hclock⟩ :=
    measured ρ hc σ M hu h scale step reference actual hM hstep hr ha
  exact ⟨hpos,hcap,hm,hq,hy,hclock,by norm_num [k11EarlyPurityFloor],
    by norm_num [k11LatePurityCeil],
    WholeBareCalendar.margins (ports ρ) f hf P receipt release hc (timeline hu hcal)⟩

/-- A direct return when the field is given by a normal state and
its visible blocks. No channel on a reduced ideal bank is required. -/
theorem normal_output (ρ : Density (Port R))
    (hc : (1/2:ℝ)*traceNorm ((ports ρ).matrix-source.matrix) < 1/20)
    (X : CQ Fine (Port R)) (hn : ∑ c, (X c).trace.re = 1) (hu : u ≤ 1/1024)
    (h : record N u (33/64000) X (blocks (test R) ρ))
    (scale step reference actual : ℝ) (hM : 0 < scale)
    (hstep : 8*step < 21/100) (hr : reference < 5*step) (ha : actual-reference ≤ 3*step)
    (f : Qubit → ℂ) (hf : ∑ i, f i * star (f i) = 1) (P : T → ℝ) (receipt release : T)
    (hcal : schedule N u (outer (ports ρ)) (Density.pure f hf) P receipt release) :
    147559/207360 < mass completedRecords X ∧ scale*actual < 21/100*scale ∧
    (∀ t ≤ receipt, k11EarlyPurityFloor < P t ∧ floorBits (P t) = 0) ∧
    (0 < P release ∧ P release < k11LatePurityCeil ∧ 1 ≤ floorBits (P release)) ∧
    receipt < release ∧
    ∃ t, receipt < t ∧ (∀ s, floorBits (P s) ≤ floorBits (P t)) ∧
      ∀ s < t, floorBits (P s) < floorBits (P t) := by
  have hh := (abs_le.mp (mass_stability completedRecords X (blocks (test R) ρ)
    (hn.trans (normalized _ _).symm))).1
  rw [marginal] at hh
  refine ⟨?_,?_,WholeBareCalendar.margins (ports ρ) f hf P receipt release hc
    (timeline hu hcal)⟩
  · linarith [record_bound h,ideal_mass (ports ρ) hc]
  · rw [mul_comm scale]
    exact mul_lt_mul_of_pos_right (by linarith) hM

#print axioms normal_output

#print axioms same_member
#print axioms active
#print axioms timeline
#print axioms measured
