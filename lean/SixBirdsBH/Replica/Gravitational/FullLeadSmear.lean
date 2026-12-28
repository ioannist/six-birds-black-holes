import SixBirdsBH.Replica.Gravitational.FullLeadChannel
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.FullLead
open SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter Set
open scoped Matrix Matrix.Norms.L2Operator Topology InnerProductSpace
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {Λ I R E G : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {l : Filter Λ}

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap Real ComplexConjugate ContDiff

structure Gap where
  val : ℝ
  pos : 0 < val

def bump (s : ℝ) := expNegInvGlue (1 - s^2)

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem off {s : ℝ} (h : 1 ≤ |s|) : bump s = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  nlinarith [sq_abs s]

theorem bump_compact : HasCompactSupport bump := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 1)) fun s hs => off ?_
  exact le_of_not_gt (fun h => hs (abs_le.mp h.le))

def mass := ∫ s, bump s

theorem mass_pos : 0 < mass := by
  apply bump_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    bump_compact (fun s => expNegInvGlue.nonneg _) (x := 0)
  exact (expNegInvGlue.pos_of_pos (by norm_num : (0:ℝ) < 1 - (0:ℝ)^2)).ne'

namespace Gap
variable (d : Gap)

def width := 1 / (4 * d.val)
theorem width_pos : 0 < d.width := by
  have := d.pos
  unfold width
  positivity

def g (x : ℝ) := bump (x / d.width) / (d.width * mass)

theorem positive (x : ℝ) : 0 ≤ d.g x :=
  div_nonneg (expNegInvGlue.nonneg _) (mul_pos d.width_pos mass_pos).le

theorem smooth : ContDiff ℝ ∞ d.g :=
  (bump_smooth.comp (contDiff_id.div_const d.width)).div_const _

theorem edge {x : ℝ} (h : d.width ≤ |x|) : d.g x = 0 := by
  have hh : 1 ≤ |x / d.width| := by
    rw [abs_div,abs_of_pos d.width_pos]
    exact (one_le_div d.width_pos).mpr h
  rw [g,off hh,zero_div]

theorem even_g (x : ℝ) : d.g (-x) = d.g x := by simp [g,bump,neg_div]

theorem compact : HasCompactSupport d.g :=
  HasCompactSupport.intro (isCompact_Icc (a := -d.width) (b := d.width))
    (fun _ hx => d.edge (le_of_not_gt fun h => hx (abs_le.mp h.le)))

theorem unit : ∫ x, d.g x = 1 := by
  unfold g
  rw [integral_div, Measure.integral_comp_div,abs_of_pos d.width_pos,smul_eq_mul]
  exact div_self (mul_pos d.width_pos mass_pos).ne'

def light : 𝓢(ℝ,ℂ) :=
  HasCompactSupport.toSchwartzMap (f := fun x => (d.g x : ℂ))
    (HasCompactSupport.intro (isCompact_Icc (a := -d.width) (b := d.width))
      (fun x hx => by rw [d.edge (le_of_not_gt fun h => hx (abs_le.mp h.le)),Complex.ofReal_zero]))
    (Complex.ofRealCLM.contDiff.comp d.smooth)
end Gap

#print axioms Gap
#print axioms bump
#print axioms bump_smooth
#print axioms off
#print axioms bump_compact
#print axioms mass
#print axioms mass_pos
#print axioms Gap.width
#print axioms Gap.width_pos
#print axioms Gap.g
#print axioms Gap.positive
#print axioms Gap.smooth
#print axioms Gap.edge
#print axioms Gap.even_g
#print axioms Gap.compact
#print axioms Gap.unit
#print axioms Gap.light
end SixBirdsBH.Replica.Gravitational.FullLead
