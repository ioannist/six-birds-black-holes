import SixBirdsBH.Closure.Smoothness.GuardedArrival
import SixBirdsBH.Closure.Smoothness.OccupiedWindows
import SixBirdsBH.Closure.Smoothness.NormalProgrammeCopy

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.ProtectedReader
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
open SixBirdsBH.Closure.Approximate.SelectedEarlyEstimate
open Filter
open scoped Topology
set_option synthInstance.maxSize 2000
set_option maxHeartbeats 1650000
variable {F R J : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] {n m : ℕ} {u d δ : ℝ}
variable {C I O K : Type} [Fintype C] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] {N : ℕ}

open NormalProgramme NormalProgramme.Console
open SixBirdsBH.Decoding PhysicalProcessor SpectralContact

namespace Mail

open SixBirdsBH.Closure TemporalProgram TemporalSource
open SixBirdsBH.Architecture.SelectiveTomography
attribute [local instance] Classical.propDecidable
variable {f cap a : ℕ} {Z V W Y : Type}
attribute [local instance] readSet readEq spentSet spentEq
open Contexts

open OccupiedWindows

/-- Receiver coordinates are lower bounds on the supported receiving pad.
The send coordinates already include the trailing edge of the final tap. -/
structure Leg where
  p : ℝ
  v : ℝ
  p' : ℝ
  v' : ℝ
  forwardP : p < p'
  forwardV : v < v'

def leg (p v p' v' : ℝ) (hp : p < p') (hv : v < v') : Leg := ⟨p,v,p',v',hp,hv⟩

/-- s_i = iw in the literal geodesic chart. The same receiver can serve
both arms, and has the opposite optical order from the last exterior face. -/
theorem literal {p v : ℕ → ℝ} (hp : StrictMono p) (hv : StrictMono v)
    {pa va pb vb pe ve w : ℝ} (ha : pa < p 2) (ha' : va < v 1)
    (hb : pb < p 0) (hb' : vb < v 3) (he : pe < p 0) (he' : v 6 < ve)
    (hw : 0 < w) (hc : 8*w < 21/100) :
    pa < p 4 ∧ va < v 4 ∧ pb < p 4 ∧ vb < v 4 ∧ pe < p 4 ∧ v 5 < ve ∧
    4*w < 5*w ∧ 5*w < 21/100 :=
  ⟨ha.trans (hp (by decide)),ha'.trans (hv (by decide)),hb.trans (hp (by decide)),
    hb'.trans (hv (by decide)),he.trans (hp (by decide)),(hv (by decide)).trans he',
    by linarith, by linarith⟩

theorem wide {pa va pb vb pe ve p v x : ℝ} (hx : 0 < x)
    (ha : pa-p ≤ x/2+x/64) (ha' : va ≤ v+x/4) (hb : pb < p) (hb' : vb ≤ v+3*x/4)
    (he : pe < p) (he' : v+5*x/4-x/32 ≤ ve) :
    pa < p+3*x/4 ∧ va < v+x ∧ pb < p+3*x/4 ∧ vb < v+x ∧
    pe < p+3*x/4 ∧ v+9*x/8 < ve := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

/-- A buffered radial segment has positive speed in both coordinates,
including allowance for bounded tracking errors at both ends. -/
def slack (l : Leg) := min (l.p'-l.p) (l.v'-l.v)/8

theorem timelike (l : Leg) :
    0 < slack l ∧
    ∀ x y x' y' H : ℝ, 0 < H → x ≤ l.p+slack l → y ≤ l.v+slack l →
      l.p'-slack l ≤ x' → l.v'-slack l ≤ y' →
      0 < x'-x ∧ 0 < y'-y ∧ 0 < H*((x'-x)/(y'-y)) := by
  have h := l.forwardP
  have k := l.forwardV
  have hs : 0 < slack l := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
  refine ⟨hs,?_⟩
  have u : 8*slack l ≤ l.p'-l.p := by
    unfold slack; linarith [min_le_left (l.p'-l.p) (l.v'-l.v)]
  have w : 8*slack l ≤ l.v'-l.v := by
    unfold slack; linarith [min_le_right (l.p'-l.p) (l.v'-l.v)]
  intro x y x' y' H hh hx hy hx' hy'
  have h1 : 0 < x'-x := by linarith
  have h2 : 0 < y'-y := by linarith
  exact ⟨h1,h2,mul_pos hh (div_pos h1 h2)⟩

/-- W is the usable proper duration on the selected body after buffering.
The command uses the middle of the allowed duration interval. The rate
is calibrated to the actual proper clock, including for the last unload. -/
theorem slot {W : ℝ} (hw : 0 < W) (p : Accuracy) (i : Fin n)
    (A : CMatrix I I) (ha : A.IsHermitian) (t : ℝ) :
    let d := OccupiedWindows.width W n
    let a := (2*i.val+1:ℝ)*d
    0 < a ∧ a < a+d ∧ a+d < W/2 ∧
    (∀ j : Fin n, i < j → a+d < (2*j.val+1:ℝ)*d) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ g : ℝ, |g-t/d| ≤ r →
      Issued p (run A 0 (g*d)) (run A 0 t) := by
  intro d a
  have hd : 0 < d := (guard hw n).1
  obtain ⟨h1,h2,h3⟩ := proper hw n i d hd (le_refl _)
  have hr := open_area p A ha t
  refine ⟨h1,h2,h3,fun j hij => apart hw i j hij (le_refl _),_,div_pos hr hd,?_⟩
  intro g hg
  apply Issued.spin
  rw [show g*d-t = (g-t/d)*d by rw [sub_mul,div_mul_cancel₀ _ hd.ne'],abs_mul,abs_of_pos hd]
  exact (le_div_iff₀ hd).mp hg

end Mail

#print axioms Mail.literal
#print axioms Mail.wide
#print axioms Mail.timelike
#print axioms Mail.slot
end SixBirdsBH.Closure.Smoothness.ProtectedReader
