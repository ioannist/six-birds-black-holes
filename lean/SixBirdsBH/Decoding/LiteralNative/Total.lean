import SixBirdsBH.Decoding.LiteralNative.Bill

noncomputable section
set_option maxHeartbeats 1800000
namespace SixBirdsBH.Decoding.LiteralNative
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Decoding
open SixBirdsBH.Decoding.NativeOutput
variable {W : Type} [Fintype W] [DecidableEq W]

/-- Exact TOTAL instruction depth of the same coherent code, in addition to
its separately proved serial gate depth and zero measurement rounds. -/
theorem swapOnOne_exact_total (p q : Pauli W) (qs : List W) :
    multiDepth (nativeOutputCode (swapOnOne p q qs)).1.2.1.val=
      2*controlCost p qs+controlCost q qs+2 := by
  change multiDepth (nativeProgram (swapOnOne p q qs))=_
  rw [nativeProgram_depth,swapOnOne_length]

#print axioms swapOnOne_exact_total
end SixBirdsBH.Decoding.LiteralNative
