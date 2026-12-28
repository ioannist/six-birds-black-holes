import SixBirdsBH.Replica.Gravitational.ThermalMarkAdjoint
import SixBirdsBH.Replica.Gravitational.ThermalMarkPolar

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The extra vacuum eigenvalue is removed before coupling to the field. -/
structure Cell (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  b : Bands H
  r : Resolve b.toGrades
  start : r.Q 0 b.e = b.e

namespace Cell
variable (c : Cell H) {x : H}

/-- Only the fresh mark. All old ones commute through the ordered append. -/
def Birth (D : ℕ) (δ : ℝ) :=
  ∀ i ≤ D, ∀ u ∈ c.b.row i,
    ‖c.r.Q (i+1) (c.b.L u) - c.b.L (c.r.Q i u)‖ ≤ δ*‖u‖

theorem upper (h : c.Birth D δ) (hp : 0 ≤ δ) (hx : x ∈ c.b.cap D) :
    ‖bracket c.r.Y c.b.L x‖ ≤ 2*δ*‖x‖ := by
  refine c.b.toGrades.up _ hx ?_ (by positivity)
  intro i hi u hu
  exact ⟨Submodule.sub_mem _ (c.r.reduce (c.b.rise hu)) (c.b.rise (c.r.reduce hu)),
    c.r.commute hu hp (fun _ hw => c.b.rise hw) (h i hi)⟩

theorem pair (h : c.Birth D δ) (hp : 0 ≤ δ) (hx : x ∈ c.b.cap D) :
    ‖bracket c.r.Y c.b.S x‖ ≤ 4*δ*‖x‖ := by
  rw [show (4:ℝ)*δ = 2*(2*δ) by ring]
  refine full_bracket c.r.symmetric c.b.adj (by positivity) (c.upper h hp hx) (c.upper h hp ?_)
  exact Submodule.sub_mem _ (c.r.keep (c.b.lowered hx)) (c.b.lowered (c.r.keep hx))

variable (f : ℝ → Cell H)
def path : Path H where
  B μ := (f μ).b
  Z μ := (f μ).r.Y
  vacuum μ := (f μ).r.one (f μ).b.start (f μ).start
  grades μ _ _ hx := (f μ).r.keep hx

theorem path_ready (hf : (path f).Flat)
    (hb : ∀ D ε, 0 < ε → ∀ᶠ μ in atTop, (f μ).Birth D ε) :
    (path f).Ready := by
  refine ⟨hf,?_,?_⟩
  · intro i ε he
    filter_upwards [hb i _ (half_pos he)] with μ hu
    intro x hx
    simpa only [show 2*(ε/2)=ε by ring] using (f μ).upper hu (half_pos he).le hx
  · intro i ε he
    have hh : 0 < ε/4 := by positivity
    filter_upwards [hb i _ hh] with μ hu
    intro x hx
    simpa only [show 4*(ε/4)=ε by ring] using (f μ).pair hu hh.le hx
end Cell

#print axioms Cell.Birth
#print axioms Cell.upper
#print axioms Cell.pair
#print axioms Cell.path
#print axioms Cell.path_ready
end SixBirdsBH.Replica.Gravitational.ThermalMark
