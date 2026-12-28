import SixBirdsBH.Closure.Smoothness.ExecutedSector
import SixBirdsBH.Closure.Smoothness.OccupiedWindows

/-! The three nonempty bare faces, with arbitrary repeated passive
marks. The receipt is evaluated at its own mark on the paired face.
The complete true registered measurement uses the same accuracy. -/
noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator
namespace SixBirdsBH.Closure.Smoothness.Executed
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

variable {I J R G C O K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G] [Fintype C]
    [Fintype O] [DecidableEq O] [Fintype K] [Fintype L]
open SixBirdsBH.Access.TerminalField FilteredPortSource FourDReadouts OrderedBareHistory
  InstalledReadouts InstalledBellAndPrefix RawBareReadouts AppendedHandler
  SixBirdsBH.Replica.Scrambling MatchedPortReadouts

variable {N : ℕ} {u : ℝ} {S : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]
    {T : Type} [Fintype T] [LinearOrder T]

/-- At fixed settings retain all normal correlations. Only the
full-field compression error tends to zero as the chart grows. -/
def Working (p : Accuracy) (N : ℕ) (cap : ℝ) (X Y : CQ C O) :=
  ∀ ε : ℝ, 0 < ε → ∃ (Z : CQ C O) (n : ℕ) (r s : ℝ),
    physical X Z r ∧ Runs p Z Y n s ∧ n ≤ N ∧ r+s ≤ cap+ε

theorem compiled {hu : 0 < u} {hs : u ≤ 1} {cap : ℝ} {X Y : CQ C O}
    (h : Working (dial N hu hs) N cap X Y) : record N u cap X Y := by
  refine ⟨hu,hs,?_⟩
  intro ε hε
  obtain ⟨Z,n,r,s,f,hq,hn,hc⟩ := h ε hε
  refine ⟨n,r+s,?_,hn,hc⟩
  simpa only [zero_add] using Passage.link (.field f) (passage hq)

def Emitted (p : Accuracy) (N : ℕ) (A : ∀ n, Frame I (S n)) (τ : Density I) (P : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (n m : ℕ) (ρ : Density (S n × Fin (m+1))) (k : Fin (m+1) → ℕ),
    |P-purity ρ| ≤ ε ∧ (∀ s, s ≠ 0 → 1 ≤ k s) ∧ RawBareReadouts.energy ρ k ≤ limit ∧
    Working p N (1/256+ε) (fun _ : Unit => partialTraceSpec ρ.matrix)
      (fun _ => ((A n).push τ).matrix)

theorem measured_face {hu : 0 < u} {hs : u ≤ 1} {A : ∀ n, Frame I (S n)} {τ : Density I}
    {P : ℝ} (h : Emitted (dial N hu hs) N A τ P) : observing N u A τ P := by
  intro ε hε
  obtain ⟨n,m,ρ,k,hp,hk,ho,hq⟩ := h ε hε
  exact ⟨n,m,ρ,k,hp,hk,ho,compiled hq⟩

omit [Fintype T] in
theorem calendar {hu : 0 < u} {hs : u ≤ 1} (τ : Density Flags) (φ : Density Qubit)
    (P : T → ℝ) (first both receipt release : T) (hf : first ≤ both) (hb : both ≤ receipt)
    (idle : ∀ t < first, WholeBareCalendar.Quiet (P t))
    (early : ∀ t, first ≤ t → t < both → Emitted (dial N hu hs) N signal τ.marginalRight (P t))
    (paired : ∀ t, t ∈ Set.Icc first receipt → both ≤ t → Emitted (dial N hu hs) N pair τ (P t))
    (last : Emitted (dial N hu hs) N diary (joint τ φ).marginalRight (P release)) :
    schedule N u τ φ P receipt release := by
  refine ⟨?_,measured_face (paired receipt ⟨hf.trans hb,le_rfl⟩ hb),measured_face last⟩
  intro t ht
  rcases lt_or_ge t both with h|h
  · rcases lt_or_ge t first with a|a
    · exact .inl (idle t a)
    · exact .inr (.inl (measured_face (early t a h)))
  · exact .inr (.inr (measured_face (paired t ⟨hf.trans h,ht.le⟩ h)))

theorem installed {hu : 0 < u} {hs : u ≤ 1} (small : u ≤ 1/1024)
    (ρ : Density (Port R))
    (hc : (1/2:ℝ)*traceNorm ((ports ρ).matrix-source.matrix) < 1/20)
    (σ : Density G) (M : Instrument G (Port R) Delivered K)
    (bell : Working (dial N hu hs) N (33/64000) (deliver M σ.matrix)
      (appendIdeal (blocks (test R) ρ)))
    (scale step reference actual : ℝ) (hM : 0 < scale)
    (hstep : 8*step < 21/100) (hr : reference < 5*step) (ha : actual-reference ≤ 3*step)
    (f : Qubit → ℂ) (hf : ∑ i, f i * star (f i) = 1) (P : T → ℝ)
    (first both receipt release : T) (hfirst : first ≤ both) (hboth : both ≤ receipt)
    (idle : ∀ t < first, WholeBareCalendar.Quiet (P t))
    (early : ∀ t, first ≤ t → t < both →
      Emitted (dial N hu hs) N signal (outer (ports ρ)).marginalRight (P t))
    (paired : ∀ t, t ∈ Set.Icc first receipt → both ≤ t →
      Emitted (dial N hu hs) N pair (outer (ports ρ)) (P t))
    (last : Emitted (dial N hu hs) N diary
      (joint (outer (ports ρ)) (Density.pure f hf)).marginalRight (P release)) :
    (∀ b, 147559/207360 < mass (AppendedHandler.yes b) (deliver M σ.matrix)) ∧ scale*actual < 21/100*scale ∧
    (∀ t ≤ receipt, k11EarlyPurityFloor < P t ∧ floorBits (P t) = 0) ∧
    (0 < P release ∧ P release < k11LatePurityCeil ∧ 1 ≤ floorBits (P release)) ∧
    receipt < release ∧
    ∃ t, receipt < t ∧ (∀ s, floorBits (P s) ≤ floorBits (P t)) ∧
      ∀ s < t, floorBits (P s) < floorBits (P t) := by
  exact with_prefix ρ hc _ (total σ M) small (compiled bell)
    _ _ _ _ hM hstep hr ha f hf P receipt release
    (calendar _ _ _ _ _ _ _ hfirst hboth idle early paired last)

#print axioms compiled
#print axioms measured_face
#print axioms calendar
#print axioms installed
end SixBirdsBH.Closure.Smoothness.Executed
