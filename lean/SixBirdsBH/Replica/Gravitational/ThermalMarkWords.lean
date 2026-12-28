import SixBirdsBH.Replica.Gravitational.ThermalMarkPath
import SixBirdsBH.Replica.Gravitational.ThermalMarkSpectrum

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Path
structure Ready (c : Path H) : Prop where
  flat : c.Flat
  live : c.Quiet (fun μ => (c.B μ).L)
  both : c.Quiet (fun μ => (c.B μ).S)

variable {c : Path H} {f g : ℝ → H}

theorem Seed.raised (hf : c.Seed f) (h : c.Ready) :
    c.Seed (fun μ => (c.B μ).L (f μ)) := by
  apply hf.pass h.live
  intro i
  filter_upwards [h.flat i 1 zero_lt_one] with μ hx
  intro x hxi
  exact ⟨(c.B μ).raised hxi, ((c.B μ).forward hxi hx zero_le_one).trans (by linarith [norm_nonneg x])⟩

theorem Seed.walk (hf : c.Seed f) (h : c.Ready) (n : ℕ) :
    c.Seed (fun μ => (c.B μ).step (f μ) n) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    apply ih.pass h.both
    intro i
    filter_upwards [h.flat i 1 zero_lt_one] with μ hx
    exact fun _ hy => ⟨(c.B μ).shifted hy,(c.B μ).bounded hy hx⟩

theorem Seed.poly (hf : c.Seed f) (h : c.Ready)
    (a : ∀ μ, Polar (c.B μ)) (p : Polynomial ℝ) :
    c.Seed (fun μ => (a μ).act p (f μ)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polar.plus] using hp.add hq
  | monomial n r => simpa only [Polar.mono] using (hf.walk h (2*n)).scale r

theorem Ready.even (h : c.Ready) (n : ℕ) : c.Seed (fun μ => (c.B μ).even n) := by
  induction n with
  | zero => exact c.init
  | succ n ih =>
    simpa only [Bands.even,neg_one_smul] using ((ih.raised h).raised h).scale (-1)

theorem Ready.partialSum (h : c.Ready) (n : ℕ) :
    c.Seed (fun μ => (c.B μ).partialSum n) := by
  induction n with
  | zero => exact c.empty
  | succ n ih => exact ih.add ((h.even n).raised h)

theorem Ready.trial (h : c.Ready) (n : ℕ) : c.Seed (fun μ => (c.B μ).trial n) := by
  have hh (m : ℕ) : c.Seed (fun μ => ∑ i ∈ Finset.range m, (c.B μ).partialSum i) := by
    induction m with
    | zero => simpa using c.empty
    | succ m ih => simpa only [Finset.sum_range_succ] using ih.add (h.partialSum m)
  exact (hh n).scale (n:ℝ)⁻¹
end Path

#print axioms Path.Seed.raised
#print axioms Path.Seed.walk
#print axioms Path.Seed.poly
#print axioms Path.Ready.even
#print axioms Path.Ready.partialSum
#print axioms Path.Ready.trial
end SixBirdsBH.Replica.Gravitational.ThermalMark
