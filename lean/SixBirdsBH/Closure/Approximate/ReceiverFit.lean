import SixBirdsBH.Closure.Approximate.ReceiverLetters
import SixBirdsBH.Closure.Approximate.ReceiverReturnClock

noncomputable section
namespace SixBirdsBH.Closure.Approximate.ReceiverClock
open Filter Set Real
open scoped Topology ContDiff
set_option maxHeartbeats 1300000
variable {M T t x y s V w u v d : ℝ}

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding SixBirdsBH.Prediction
open SixBirdsBH.Recovery SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Replica.Gravitational
open NativeLaw SelectedEntropy127 PolarReceiverAlignment PolarReceiverSpectrum
  PolarReceiverChannel PolarReceiverMetric PolarReceiverCalibration PolarReceiverNativeSynth ReceiverNumericCap
open scoped Matrix Kronecker Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
variable {W : Type} [Fintype W] [DecidableEq W]

def pad (G C : ℕ) := allot G 130 (C+16)

def Paid (M h : ℝ) (N : ℕ) :=
  let d := tick M N
  0 < d ∧ (N:ℝ)*d < M/10000 ∧
  (∀ i : ℕ, i < N →
    let t := side (beginA M) M N i
    let u := side (beginB M h) M N i
    (∫ y in t..t+d, rate (A M) t d y * A M y) = 1 ∧
    (∫ y in u..u+d, rate (fun _ => B M) u d y * B M) = 1 ∧
    (∀ g : NativeLetter W, ∀ y ∈ Icc t (t+d), 0 ≤ rate (A M) t d y ∧
      cost g * rate (A M) t d y ≤ 16*π/d) ∧
    (∀ g : NativeLetter W, ∀ y, 0 ≤ rate (fun _ => B M) u d y ∧
      cost g * rate (fun _ => B M) u d y ≤ 16*π/(d*B M))) ∧
  (∀ i j : ℕ, i ≤ N → j ≤ N →
    ReturnClock M h (side (beginA M) M N i) (side (beginB M h) M N j) (M/100))

omit [Fintype W] [DecidableEq W] in
theorem paid (hm : 0 < M) (h : ℝ) (N : ℕ) (hn : 0 < N) : Paid (W:=W) M h N := by
  obtain ⟨hd,_,hu⟩ := duration hm hn
  refine ⟨hd,hu,?_,?_⟩
  · intro i hi t u
    obtain ⟨_,_,_,ha,hc⟩ := letter hm hi
    obtain ⟨hb,he⟩ := outside_pulse hm hd u
    refine ⟨ha,hb,?_,?_⟩
    · intro g y hy
      exact hc _ hy _ (local_cost g).1 (local_cost g).2
    · intro g y
      exact he y _ (local_cost g).1 (local_cost g).2
  intro i j hi hj
  obtain ⟨ha,hb,_⟩ := both hm hn hi h
  obtain ⟨_,_,hc,he⟩ := both hm hn hj h
  exact arrive hm ha hb hc he (by positivity) le_rfl

theorem fits (hm : 0 < M) (h : ℝ) (G C : ℕ)
    (w : List (NativeLetter W)) (hw : w.length ≤ G) :
    let N := pad G C
    w.length + 130 + C + 16 < N ∧
    Paid (W:=W) M h N ∧ run w = nativeListMatrix w := by
  obtain ⟨hn, hu⟩ := reserves G 130 (C+16) w.length hw
  rw [← Nat.add_assoc] at hu
  exact ⟨hu,paid hm h _ hn,word w⟩

#print axioms paid
#print axioms fits
end SixBirdsBH.Closure.Approximate.ReceiverClock
