import SixBirdsBH.Closure.Smoothness.FieldPortCalibration
import SixBirdsBH.Closure.Smoothness.RegisteredBellControl
import SixBirdsBH.Closure.Smoothness.ProtectedModes

/-! Common finite return on one prepared field. The bare prefix word and
completed Bell word are alternatives after their common logical producer.
The intervening comparisons below test all contractions of the full
history. No event price, copied outer port or early purity is assumed. -/
noncomputable section
open scoped Matrix ComplexOrder Kronecker Matrix.Norms.L2Operator InnerProductSpace
namespace SixBirdsBH.Closure.Smoothness.MatchedPortReadouts
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling SixBirdsBH.Instruments
open SixBirdsBH.Access.TerminalField FilteredPortSource CompletedFlaggedBell GroupedBellRecords
open FieldPortCalibration OrderedBareHistory FourDReadouts
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate

def outer (ρ : Density Ports) := (ρ.reindex bChart).marginalRight

theorem outer_bound (ρ : Density Ports) :
    traceNorm ((outer ρ).matrix - bBlock.matrix) ≤ traceNorm (ρ.matrix-source.matrix) := by
  have he : (outer ρ).matrix-bBlock.matrix =
      partialTraceRight (relocate bChart (ρ.matrix-source.matrix)) := by
    ext a b
    simp [outer, bBlock, Density.marginalRight, Density.reindex, partialTraceRight,
      relocate, Finset.sum_sub_distrib]
  rw [he]
  exact partial_traceNorm_le bChart _

theorem ideal_mass (ρ : Density Ports)
    (hc : (1/2:ℝ)*traceNorm (ρ.matrix-source.matrix) < 1/20) :
    1199/1620 < mass completedRecords (history fineInstrument ρ) := by
  have hd := event_effect_bounds fineInstrument completedRecords
  have h := terminal_cq_effect_expectation_bound (fun _ : Unit => yesEffect fineInstrument completedRecords)
    (fun _ => ρ.matrix) (fun _ => source.matrix) (fun _ => hd.1) (fun _ => hd.2)
    (by simp [ρ.trace_one, source.trace_one])
  simp only [Fintype.sum_unique, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
    fine_nominal_effect, nominal_yes] at h
  rw [history_mass, fine_nominal_effect]
  linarith [(abs_le.mp h).1]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev RecordChart (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :=
  CMatrix Fine Fine →⋆ₐ[ℂ] (H →L[ℂ] H)
abbrev State (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  (H →L[ℂ] H) → ℝ

variable {O I K : Type} [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I] [Fintype K]

/-- Restriction of a full normal history to its six visible bits. The
hidden Kraus sum stays inside each observed block, even at zero weight. -/
def Observed (π : RecordChart H) (ω : State H) (Y : Fine → CMatrix O O) :=
  ∀ T, ω (π T) = ∑ c, (T c c).re * (Y c).trace.re

def signTest : CMatrix Fine Fine :=
  Matrix.diagonal fun c => if c ∈ completedRecords then 1 else -1

theorem sign_bound (π : RecordChart H) : ‖π signTest‖ ≤ 1 := by
  letI : CStarAlgebra (Matrix Fine Fine ℂ) := {}
  apply (NonUnitalStarAlgHom.norm_apply_le π _).trans
  rw [signTest, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  split <;> simp

omit [DecidableEq O] in
theorem signed_record (π : RecordChart H) (ω : State H) (Y : Fine → CMatrix O O)
    (h : Observed π ω Y) (ht : ∑ c, (Y c).trace.re = 1) :
    ω (π signTest) = 2 * mass completedRecords Y - 1 := by
  rw [h]
  have hterm (c : Fine) : (signTest c c).re * (Y c).trace.re =
      2 * (if c ∈ completedRecords then (Y c).trace.re else 0) - (Y c).trace.re := by
    by_cases hc : c ∈ completedRecords <;> simp [signTest,hc]; ring
  simp only [hterm, Finset.sum_sub_distrib, ht, ← Finset.mul_sum, Finset.sum_ite_mem,
    Finset.univ_inter, mass]

/-- A segment of operation replacements in the actual field history.
Use the same future processing after each replacement. A zero-cost
identity can occupy an unused slot. Prices are half distances. -/
def Segment (ω : ℕ → State H) (start count : ℕ) (e : ℝ) :=
  ∀ i < count, ∀ T, ‖T‖ ≤ 1 → |ω (start+i) T - ω (start+i+1) T| ≤ 2*e

omit [CompleteSpace H] in
theorem segment_bound {ω : ℕ → State H} {start count : ℕ} {e : ℝ}
    (h : Segment ω start count e) (T : H →L[ℂ] H) (ht : ‖T‖ ≤ 1) :
    ω start T - ω (start+count) T ≤ 2 * count * e := by
  induction count with
  | zero => simp
  | succ n ih =>
    have hs : Segment ω start n e := fun i hi => h i (by omega)
    have hu := (abs_le.mp (h n (by omega) T ht)).2
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith [ih hs]

/-- Price the original capture reservations and the distinct complete
hardware return. The 42 consists of 28 native calls, six reads and eight
preparations. Two mirror charges below 2^(-88), 2^(-1240) can each use
the looser 1/2048 cap. The 33 includes at most 6 ticks, 8 gates, 14 reads,
2 fine calls, preparation, source and hold. -/
structure Operations (ω : ℕ → State H) : Prop where
  capture : Segment ω 0 5 (1/250)
  calls : Segment ω 5 (28+6+8) (1/6500)
  mirrors : Segment ω 47 2 (1/2048)
  hardware : Segment ω 49 (1+1+6+8+14+2+1) (1/64000)

omit [CompleteSpace H] in
theorem bill {ω : ℕ → State H} (h : Operations ω) (T : H →L[ℂ] H) (ht : ‖T‖ ≤ 1) :
    ω 0 T - ω 49 T < 2*(7/250) ∧ ω 49 T - ω 82 T ≤ 2*(33/64000) := by
  have h1 := segment_bound h.capture T ht
  have h2 := segment_bound h.calls T ht
  have h3 := segment_bound h.mirrors T ht
  have h4 := segment_bound h.hardware T ht
  norm_num at h1 h2 h3 h4
  constructor <;> linarith

theorem completed_mass (ρ : Density Ports) (hc : (1/2:ℝ)*traceNorm (ρ.matrix-source.matrix) < 1/20)
    (π : RecordChart H) (ω : ℕ → State H) (h : Operations ω)
    (hi : Observed π (ω 0) (history fineInstrument ρ))
    (M : Instrument I O Fine K) (σ : Density I) (hf : Observed π (ω 82) (blocks M σ)) :
    let E := selected M completedRecords
    E.PosSemidef ∧ (1-E).PosSemidef ∧
    mass completedRecords (blocks M σ) = (E * σ.matrix).trace.re ∧
    147559/207360 < mass completedRecords (blocks M σ) := by
  have hb := bill h _ (sign_bound π)
  rw [signed_record π _ _ hi (history_trace _ _),
    signed_record π _ _ hf (normalized M σ)] at hb
  exact ⟨(selected_effect _ _).1,(selected_effect _ _).2,event_mass _ _ _,
    by linarith [hb.1, hb.2, ideal_mass ρ hc]⟩


/-- The probability read by the handler on the full history. The signed
record test is twice the completed projection minus identity. This also
identifies the result with the grouped law of any implementation. -/
def probability (π : RecordChart H) (ω : State H) := (1 + ω (π signTest))/2

theorem physical_probability (π : RecordChart H) (ω : State H)
    (M : Instrument I O Fine K) (σ : Density I) (hf : Observed π ω (blocks M σ)) :
    probability π ω = (selected M completedRecords * σ.matrix).trace.re := by
  rw [probability, signed_record π _ _ hf (normalized M σ)]
  have he : mass completedRecords (blocks M σ) =
      (selected M completedRecords * σ.matrix).trace.re := event_mass _ _ _
  rw [he]
  ring

/-- An optional additional physical calibration between the two-mode
comparison and the early bare read. This is applied before the partial
trace and is absent when the common producer already uses the same rows. -/
theorem bare_price (π : Algebra H) (x : H) (ρ ρ' : Density Ports) (ω : State H)
    (hρ : ∀ T, (T * ρ.matrix).trace = ⟪x,π T x⟫_ℂ)
    (hρ' : ∀ T, (T * ρ'.matrix).trace.re = ω (π T))
    (hδ : ∀ A, ‖A‖ ≤ 1 → ω A - (⟪x,A x⟫_ℂ).re ≤ 2*(3/200))
    (hc : (1/2:ℝ)*traceNorm (ρ.matrix-source.matrix) < 1/20) :
    (1/2:ℝ)*traceNorm ((outer ρ').matrix-bBlock.matrix) < 13/200 := by
  letI : CStarAlgebra (Matrix Ports Ports ℂ) := {}
  obtain ⟨T,hT,h⟩ := traceNorm_attained (ρ'.matrix-ρ.matrix)
  rw [Matrix.mul_sub, Matrix.trace_sub, hρ, Complex.sub_re, hρ'] at h
  have he := hδ _ ((NonUnitalStarAlgHom.norm_apply_le π T).trans hT)
  have ht := traceNorm_add_le (ρ'.matrix-ρ.matrix) (ρ.matrix-source.matrix)
  rw [sub_add_sub_cancel] at ht
  linarith [outer_bound ρ']

/-- Use the total spectator occupation on the selected reader. -/
def allowance (n : ℝ) := Real.sqrt n + n/2

theorem spectator (n : ℝ) (hn : 0 ≤ n) (hu : n ≤ 1/4194304) :
    allowance n < 1/1024 := by
  have hs : Real.sqrt n ≤ 1/2048 := by
    nlinarith [Real.sq_sqrt hn]
  unfold allowance
  linarith

variable {L G : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {T F : Type} [LinearOrder T] [Fintype T] [Fintype F] [DecidableEq F]

/-- Receipt, original unconditional probability, all early bare cuts,
later diary and first maximum. Both words consume a single field
calibration, without ever copying B. The proper time is measured from
the anchor. The order on T is the order of the designated optical bands. -/
theorem joint (π : Algebra H) (J : Ports → L → H) (hj : Chart π J)
    (v w : L) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (ho : ⟪v,w⟫_ℂ = 0)
    (x : H) (hx : ‖x‖ = 1) (ρ : Density Ports)
    (hρ : ∀ A, (A * ρ.matrix).trace = ⟪x,π A x⟫_ℂ)
    (V V₀ : Matrix (Fin 4) (Fin 4) ℝ)
    (hV : ∀ i j, |V i j - V₀ i j| < (1/400-energy V₀)/4)
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : HasSum p 1)
    (he : HasSum (fun i : ℕ => (i:ℝ)*p i) (energy V))
    (h0 : p 0 = (⟪x,filtered J v w⟫_ℂ).re^2)
    (r : RecordChart G) (ω : ℕ → State G) (h : Operations ω)
    (hi : Observed r (ω 0) (history fineInstrument ρ))
    (M step clock : ℝ) (hM : 0 < M) (hstep : 8*step < 21/100)
    (hclock : 4*step < clock ∧ clock < 5*step)
    (ρ' : Density Ports) (bare : State H)
    (hρ' : ∀ A, (A * ρ'.matrix).trace.re = bare (π A))
    (hδ : ∀ A, ‖A‖ ≤ 1 → bare A - (⟪x,A x⟫_ℂ).re ≤ 2*(3/200))
    (P : T → ℝ) (receipt diary : T) (f : F) (n : ℝ) (hn : 0 ≤ n) (hu : n ≤ 1/4194304)
    (hearly : ∀ t < receipt, Early (outer ρ') (1/256+allowance n) (P t))
    (hreceipt : Read (outer ρ') (1/256+allowance n) (P receipt))
    (hlate : Read (late (outer ρ') f) (1/256+allowance n) (P diary)) :
    M*clock < (21/100)*M ∧
    7/10 < (147559/207360:ℝ) ∧ 147559/207360 < probability r (ω 82) ∧
    2/3 < k11EarlyPurityFloor ∧ k11LatePurityCeil < 15/32 ∧
    (∀ t ≤ receipt, k11EarlyPurityFloor < P t ∧ floorBits (P t) = 0) ∧
    (0 < P diary ∧ P diary < k11LatePurityCeil ∧ 1 ≤ floorBits (P diary)) ∧
    receipt < diary ∧
    ∃ t, receipt < t ∧ (∀ s, floorBits (P s) ≤ floorBits (P t)) ∧
      ∀ s < t, floorBits (P s) < floorBits (P t) := by
  have hc := calibrated π J hj v w hv hw ho x hx ρ hρ V V₀ hV p hp ht he h0
  have hb := bill h _ (sign_bound r)
  rw [signed_record r _ _ hi (history_trace _ _)] at hb
  have hc' := bare_price π x ρ ρ' bare hρ hρ' hδ hc
  have hi' : ∀ t ≤ receipt, Early (outer ρ') (1/256+allowance n) (P t) := by
    intro t hle
    rcases hle.eq_or_lt with rfl|hlt
    · exact Or.inr (Or.inr hreceipt)
    · exact hearly t hlt
  refine ⟨?_,by norm_num,?_,by norm_num [k11EarlyPurityFloor],
    by norm_num [k11LatePurityCeil],
    ordered P receipt diary (outer ρ') f (allowance n) hc' (spectator _ hn hu) hi' hlate⟩
  · rw [mul_comm M]
    exact mul_lt_mul_of_pos_right (by linarith [hclock.1,hclock.2]) hM
  · unfold probability
    linarith [hb.1,hb.2,ideal_mass ρ hc]

#print axioms physical_probability
#print axioms bare_price
#print axioms spectator
#print axioms joint

#print axioms outer_bound
#print axioms ideal_mass
#print axioms sign_bound
#print axioms signed_record
#print axioms segment_bound
#print axioms bill
#print axioms completed_mass
end SixBirdsBH.Closure.Smoothness.MatchedPortReadouts
