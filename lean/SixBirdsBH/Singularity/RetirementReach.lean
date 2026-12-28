import SixBirdsBH.Singularity.RetirementAxis

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Wide
open Real
variable {p : Frozen} {b r a u : ℝ} {w : Clock} (h : Wide p b)
variable {K : ℝ}
variable (hw : w.Fits) (hp : Priced p b) (ha : 0 ≤ a) (hk : a < p.k) (hs : MaxSlope K)

def joins (b a : ℝ) (w : Clock) (p : Frozen) (r₀ u₀ : ℝ) (U : ℝ → ℝ) :=
  U r₀ = u₀ ∧
  (∀ r ≥ r₀, u₀ ≤ U r ∧ w.q (U r) < 1/2 ∧ DifferentiableAt ℝ U r ∧
    let N := B p b a w (U r) r
    let K := C p b a w (U r) r
    let v := deriv U r + switch b r*(N*K)⁻¹
    0 < v ∧ -(N^2*K)*v^2 + K⁻¹ ≤ 0) ∧
  (∀ r ≥ b, U r = U b) ∧
  (∀ r ≥ max r₀ b, enclosed p b a w (U r) r = Readout.enclosed p b a w (U r) r) ∧
  Tendsto (fun r => ∫ s in (max r₀ b)..r, B p b a w (U (max r₀ b)) s) atTop atTop

/- At fixed radius there is one first exterior chart date
V(seam)-2*x. After crossing, wait in u itself. This needs no
rate assumption or late inversion of the old advance. -/
include h hw in
theorem reach (a : ℝ) (hr : 0 ≤ r) (V : ℝ → ℝ)
    (v₀ seam x t₀ H uStart uLate : ℝ) :
    ∃ v u t : ℝ, v₀ ≤ v ∧ seam ≤ v ∧ uStart ≤ u ∧ uLate ≤ u ∧
      V v - 2*x ≤ u ∧ t₀ ≤ t ∧ t-H = u ∧
      ∃ U, joins b a w p r u U ∧
        Tendsto (B p b a w (U (max r b))) atTop (𝓝 1) ∧
        Tendsto (C p b a w (U (max r b))) atTop (𝓝 1) := by
  let v := max v₀ seam
  obtain ⟨u,he,hu,ht,h₁,h₂⟩ :=
    ((h.escape a hw).and ((eventually_ge_atTop uStart).and
    ((eventually_ge_atTop uLate).and ((eventually_ge_atTop (V v - 2*x)).and
    (eventually_ge_atTop (t₀-H)))))).exists
  obtain ⟨U,hU⟩ := he r hr
  exact ⟨v,u,u+H,le_max_left _ _,le_max_right _ _,hu,ht,h₁,by linarith,
    add_sub_cancel_right _ _,U,hU,h.lapse_end a w _,h.compact_end hw a _⟩
end Wide

#print axioms Wide.reach
end SixBirdsBH.Singularity.Retirement
