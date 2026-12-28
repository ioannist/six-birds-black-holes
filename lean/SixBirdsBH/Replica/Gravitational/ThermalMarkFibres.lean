import SixBirdsBH.Replica.Gravitational.ThermalMarkUniform
import SixBirdsBH.Replica.Gravitational.ThermalMarkAppend

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open ThermalWindow
variable {κ x y s a : ℝ} {i : ℕ} {ι : Type*} {l : Filter ι} {m S X Y : ι → ℝ}
variable {z : ℝ≥0∞} {q p : ℝ}

/-- Absolute direct integral. λ is the incoming squared norm measure
(or total variation of the paired vector functional). The values f are
the actual loop, fresh-column or transposition integrands. -/
def Disintegrates (P : ℝ≥0∞ → Prop) (q p : ℝ) :=
  ∃ (I : Type) (_ : MeasurableSpace I) (ν : Measure I) (f : I → ℝ≥0∞),
    ν Set.univ ≤ ENNReal.ofReal q ∧ (∀ᵐ i ∂ν, P (f i)) ∧ ENNReal.ofReal p ≤ ∫⁻ i, f i ∂ν

theorem Disintegrates.bound {P : ℝ≥0∞ → Prop} (d : Disintegrates P q p) (hq : 0 ≤ q)
    (hp : 0 ≤ a) (h : ∀ z, P z → z ≤ ENNReal.ofReal a) : p ≤ a*q := by
  obtain ⟨I,_,ν,f,hν,hf,hl⟩ := d
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hp hq)).mp
  have he := lintegral_mono_ae (g := fun _ => ENNReal.ofReal a) (hf.mono fun i hi => h _ hi)
  apply (hl.trans he).trans
  rw [lintegral_const,ENNReal.ofReal_mul hp]
  exact mul_le_mul_right hν _

def globalAtom (κ μ : ℝ) (z : ℝ≥0∞) := ∃ (u : ℝ) (ν : Measure ℝ)
    (d : Option ℝ) (ψ : ℝ → ℝ → ℝ → ℝ), 3*π*μ ≤ u ∧
    (∀ᵐ t ∂ν, 3*π*μ ≤ t) ∧ ν Set.univ = ENNReal.ofReal (vol μ) ∧
    (∀ a ∈ d, 2 ≤ a) ∧ z = ∫⁻ h, tagged κ μ u d ψ h ∂ν

def swapAtom (μ : ℝ) (z : ℝ≥0∞) := ∃ u h y x φ : ℝ, 3*π*μ ≤ h ∧ 3*π*μ ≤ x ∧
    z = ENNReal.ofReal (vol μ * ‖Racah 2 u h y x φ‖)

def loopAtom (κ μ : ℝ) (z : ℝ≥0∞) := ∃ i x y, keep μ i ∧ x ∈ patch μ i ∧ y ∈ patch μ i ∧
    z = ENNReal.ofReal |relative κ μ (point μ (2*i)) x y - 1|

def localAtom (κ μ : ℝ) (z : ℝ≥0∞) := ∃ i u h x y a φ,
    keep μ i ∧ 3*π*μ ≤ u ∧ 3*π*μ ≤ h ∧ x ∈ patch μ i ∧ y ∈ patch μ i ∧ 2 ≤ a ∧
    z = ENNReal.ofReal (relative κ μ (point μ (2*i)) x y * (vol μ * ‖Racah a u h y x φ‖)^2)

theorem loop_price (h : Level κ μ δ) (hz : loopAtom κ μ z) : z ≤ ENNReal.ofReal δ := by
  obtain ⟨i,x,y,hi,hx,hy,rfl⟩ := hz
  exact ENNReal.ofReal_le_ofReal (h i hi x hx y hy)

#print axioms Disintegrates
#print axioms Disintegrates.bound
#print axioms globalAtom
#print axioms swapAtom
#print axioms loopAtom
#print axioms localAtom
#print axioms loop_price
end SixBirdsBH.Replica.Gravitational.ThermalMark
