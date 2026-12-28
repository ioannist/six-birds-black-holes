import SixBirdsBH.Decoding.CoherentCircuit
import SixBirdsBH.Limits.NativeEscapeDepth
import SixBirdsBH.Limits.NativeSaturationTime
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
Literal coherent-code count, independent scrambling budget, and a constructed
sufficient native initial word length. Source candidate only; no compiler
receipt is asserted.

This arithmetic leaf assumes neither a source success probability nor a
decoder-complexity law. The count is the Fintype cardinal of the actual
gate-only language. The independent native two-copy mixing coordinate is
fixed before this count and the new initial word length are selected.
The BB polynomial construction and finite polynomial-pool union are separate
source obligations; they are not duplicated or supplied as target fields here.

No comparison to the realized word length or minimum whole-operator depth is
claimed. Every length above the constructed ceiling satisfies the same bill.
-/

noncomputable section
open scoped Topology

namespace SixBirdsBH.Limits.Depth.NativeDepthThreshold

open Filter
open SixBirdsBH.Decoding
open NativeEscapeDepth NativeSaturationTime

/-- Exact count of the original coherent language: bounded fresh ancillas,
gate-only layers, selected quantum outputs and their wire chart. -/
def literalCodeCount (W D : Type*) [Fintype W] [DecidableEq W]
    [Fintype D] [DecidableEq D] (cap budget : ℕ) : ℕ :=
  Fintype.card (CoherentCircuit.Code W D cap budget)

theorem literalCodeCount_eq_card (W D : Type*) [Fintype W] [DecidableEq W]
    [Fintype D] [DecidableEq D] (cap budget : ℕ) :
    literalCodeCount W D cap budget =
      Fintype.card (CoherentCircuit.Code W D cap budget) := rfl

/-- The adopted independent scrambling coordinate, enlarged by physical size
so the selected decoder budget genuinely diverges on growing carriers. -/
def scramblingBudget (W : Type*) [Fintype W] [DecidableEq W] [Nonempty W] : ℕ :=
  max (Fintype.card W) (nativeMixingDepth W)

theorem card_le_scramblingBudget (W : Type*)
    [Fintype W] [DecidableEq W] [Nonempty W] :
    Fintype.card W ≤ scramblingBudget W := le_max_left _ _

theorem mixingDepth_le_scramblingBudget (W : Type*)
    [Fintype W] [DecidableEq W] [Nonempty W] :
    nativeMixingDepth W ≤ scramblingBudget W := le_max_right _ _

/-- The chosen budget retains the accepted actual native second-moment
criterion; that criterion is not a supplied decoder-depth hypothesis. -/
theorem scramblingBudget_mixes (W : Type*)
    [Fintype W] [DecidableEq W] [Nonempty W] :
    NativeMomentRepresentation.nativeRate (W := W) ^ scramblingBudget W ≤
      (2 : ℝ) ^ (-5 * (Fintype.card W : ℤ)) :=
  nativeMixingDepth_larger W (scramblingBudget W) (mixingDepth_le_scramblingBudget W)

/-- Explicit natural ceiling paying a literal finite-code union and exp(-N).
The real max keeps log defined at C=0, without changing the count itself. -/
def decoderEscapeDepth (N C : ℕ) (B decay : ℝ) : ℕ :=
  ⌈(alphabetSize N / decay) *
    (Real.log B + Real.log (max 1 (C : ℝ)) + (N : ℝ))⌉₊

theorem decoderEscapeDepth_ceil_spec (N C : ℕ) (B decay : ℝ) :
    (alphabetSize N / decay) *
      (Real.log B + Real.log (max 1 (C : ℝ)) + (N : ℝ)) ≤
        (decoderEscapeDepth N C B decay : ℝ) := Nat.le_ceil _

theorem decoderEscapeDepth_pos (N C : ℕ) (hN : 0 < N)
    (B decay : ℝ) (hB : 1 ≤ B) (hd : 0 < decay) :
    0 < decoderEscapeDepth N C B decay := by
  apply Nat.ceil_pos.mpr
  have hs := alphabetSize_pos N hN
  have hlogB := Real.log_nonneg hB
  have hlogC := Real.log_nonneg (le_max_left (1 : ℝ) (C : ℝ))
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  exact mul_pos (div_pos hs hd) (by linarith)

/-- All larger actual initial lengths pay the same exponent. This is an
arithmetic statement, not monotonicity of any word-law event in L. -/
theorem decoderEscapeDepth_exponent (N C L : ℕ) (B decay : ℝ)
    (hN : 0 < N) (hd : 0 < decay)
    (hL : decoderEscapeDepth N C B decay ≤ L) :
    Real.log B + Real.log (max 1 (C : ℝ)) + (N : ℝ) ≤
      decay * (L : ℝ) / alphabetSize N := by
  have hs := alphabetSize_pos N hN
  have hcast : (decoderEscapeDepth N C B decay : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast hL
  have hx := (decoderEscapeDepth_ceil_spec N C B decay).trans hcast
  have hx' : alphabetSize N *
      (Real.log B + Real.log (max 1 (C : ℝ)) + (N : ℝ)) / decay ≤ (L : ℝ) := by
    convert hx using 1 <;> ring
  have hm := (div_le_iff₀ hd).mp hx'
  apply (le_div_iff₀ hs).mpr
  simpa only [mul_comm] using hm

/-- The finite-code escape bill is at most exp(-N), including an empty code
pool. Only positivity, an actual finite cardinal and the ceiling enter. -/
theorem decoderEscapeDepth_failure_bound (N C L : ℕ) (B decay : ℝ)
    (hN : 0 < N) (hB : 1 ≤ B) (hd : 0 < decay)
    (hL : decoderEscapeDepth N C B decay ≤ L) :
    (C : ℝ) * B * Real.exp (-decay * (L : ℝ) / alphabetSize N) ≤
      Real.exp (-(N : ℝ)) := by
  by_cases hC : C = 0
  · simpa [hC] using (Real.exp_pos (-(N : ℝ))).le
  have hCn : 1 ≤ C := by omega
  have hCr : (0 : ℝ) < C := by exact_mod_cast (by omega : 0 < C)
  have hC1 : (1 : ℝ) ≤ C := by exact_mod_cast hCn
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hs := decoderEscapeDepth_exponent N C L B decay hN hd hL
  rw [max_eq_right hC1] at hs
  have he : Real.exp (-decay * (L : ℝ) / alphabetSize N) ≤
      Real.exp (-(Real.log B + Real.log (C : ℝ) + (N : ℝ))) := by
    apply Real.exp_le_exp.mpr
    calc
      -decay * (L : ℝ) / alphabetSize N =
          -(decay * (L : ℝ) / alphabetSize N) := by ring
      _ ≤ -(Real.log B + Real.log (C : ℝ) + (N : ℝ)) := neg_le_neg hs
  calc
    (C : ℝ) * B * Real.exp (-decay * (L : ℝ) / alphabetSize N) ≤
        (C : ℝ) * B * Real.exp (-(Real.log B + Real.log (C : ℝ) + (N : ℝ))) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg hCr.le hB0.le)
    _ = (Real.exp (Real.log (C : ℝ)) * Real.exp (Real.log B)) *
        Real.exp (-(Real.log B + Real.log (C : ℝ) + (N : ℝ))) := by
      rw [Real.exp_log hCr, Real.exp_log hB0]
    _ = Real.exp (Real.log (C : ℝ) + Real.log B +
        -(Real.log B + Real.log (C : ℝ) + (N : ℝ))) := by
      rw [Real.exp_add, Real.exp_add]
    _ = Real.exp (-(N : ℝ)) := by congr 1; ring

/-- Actual sufficient decoder-exclusion initial length, constructed in the
order source mixing coordinate -> budget -> actual syntax count -> length. -/
def requiredDecoderDepth (W D : Type*) [Fintype W] [DecidableEq W] [Nonempty W]
    [Fintype D] [DecidableEq D] (cap : ℕ) (B decay : ℝ) : ℕ :=
  decoderEscapeDepth (Fintype.card W)
    (literalCodeCount W D cap (scramblingBudget W)) B decay

theorem requiredDecoderDepth_failure_bound (W D : Type*)
    [Fintype W] [DecidableEq W] [Nonempty W] [Fintype D] [DecidableEq D]
    (cap L : ℕ) (B decay : ℝ) (hB : 1 ≤ B) (hd : 0 < decay)
    (hL : requiredDecoderDepth W D cap B decay ≤ L) :
    (literalCodeCount W D cap (scramblingBudget W) : ℝ) * B *
        Real.exp (-decay * (L : ℝ) / alphabetSize (Fintype.card W)) ≤
      Real.exp (-(Fintype.card W : ℝ)) :=
  decoderEscapeDepth_failure_bound _ _ _ B decay Fintype.card_pos hB hd hL

/-- Choosing a maximum with any prior accepted initial-depth requirement
preserves the new bill, on the same actual initial length. -/
theorem requiredDecoderDepth_max_failure_bound (W D : Type*)
    [Fintype W] [DecidableEq W] [Nonempty W] [Fintype D] [DecidableEq D]
    (cap prior L : ℕ) (B decay : ℝ) (hB : 1 ≤ B) (hd : 0 < decay)
    (hL : max prior (requiredDecoderDepth W D cap B decay) ≤ L) :
    (literalCodeCount W D cap (scramblingBudget W) : ℝ) * B *
        Real.exp (-decay * (L : ℝ) / alphabetSize (Fintype.card W)) ≤
      Real.exp (-(Fintype.card W : ℝ)) :=
  requiredDecoderDepth_failure_bound W D cap L B decay hB hd
    ((le_max_right _ _).trans hL)

/-- The explicit scalar failure vanishes along every growing physical-size
family. No probability-convergence premise is supplied. -/
theorem exp_failure_tendsto {α : Type*} {l : Filter α}
    (N : α → ℕ) (hN : Tendsto N l atTop) :
    Tendsto (fun i => Real.exp (-(N i : ℝ))) l (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.comp hN)

theorem exp_failure_nat_tendsto :
    Tendsto (fun N : ℕ => Real.exp (-(N : ℝ))) atTop (𝓝 0) :=
  exp_failure_tendsto id tendsto_id

/-- The actual decoder budget diverges when physical cardinality does, even
without any separate lower bound on the source's actual contraction rate. -/
theorem scramblingBudget_tendsto {α : Type*} {l : Filter α}
    (W : α → Type*) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    [∀ i, Nonempty (W i)]
    (hcard : Tendsto (fun i => Fintype.card (W i)) l atTop) :
    Tendsto (fun i => scramblingBudget (W i)) l atTop :=
  tendsto_atTop_mono (fun i => card_le_scramblingBudget (W i)) hcard

#print axioms literalCodeCount
#print axioms literalCodeCount_eq_card
#print axioms scramblingBudget
#print axioms card_le_scramblingBudget
#print axioms mixingDepth_le_scramblingBudget
#print axioms scramblingBudget_mixes
#print axioms decoderEscapeDepth
#print axioms decoderEscapeDepth_ceil_spec
#print axioms decoderEscapeDepth_pos
#print axioms decoderEscapeDepth_exponent
#print axioms decoderEscapeDepth_failure_bound
#print axioms requiredDecoderDepth
#print axioms requiredDecoderDepth_failure_bound
#print axioms requiredDecoderDepth_max_failure_bound
#print axioms exp_failure_tendsto
#print axioms exp_failure_nat_tendsto
#print axioms scramblingBudget_tendsto

end SixBirdsBH.Limits.Depth.NativeDepthThreshold
