import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryCancel

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalOrdinary
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
open ThermalMark ThermalWindow
variable {x y u h s a b d φ κ β C R q : ℝ}
variable {μ t T δ ε : ℝ} {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {η Ω : ℝ}

def qscale (η μ : ℝ) := η/μ^44
def width (μ : ℝ) := 1/μ^12
def duration (κ β η μ : ℝ) := clock κ β μ (qscale η μ)
def error (κ β η μ : ℝ) := budget (qscale η μ) (duration κ β η μ) (μ^8)
    (width μ) (strip κ β μ (width μ))

theorem vanish (x : ℝ) (n : ℕ) (hn : n ≠ 0) :
    Tendsto (fun μ : ℝ => x / μ^n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop hn)

theorem final_span (hk : 0 < κ) (hb : 0 < β) (hη : 0 < η) :
    ∀ᶠ μ in atTop, μ^8 ≤ duration κ β η μ := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (vanish (η^2) 84 (by decide)).eventually (gt_mem_nhds (candidate_pos hk hb))] with μ hm ha
  change η^2/μ^84 < candidate κ β at ha
  unfold duration clock qscale
  field_simp at ha ⊢
  exact ha.le

theorem strip_scaled (hk : 0 < κ) (hb : 0 < β) (hm : 0 < μ) :
    μ^4 * strip κ β μ (width μ) = √(4*envelope κ β/μ^3) := by
  have he := envelope_pos hk hb
  unfold strip width
  rw [←sqrt_sq (show 0 ≤ μ^4 by positivity),←Real.sqrt_mul (sq_nonneg _)]
  congr 1;field_simp

theorem scaled (hk : 0 < κ) (hb : 0 < β) (hη : 0 < η) (hm : 0 < μ) :
    error κ β η μ =
    candidate κ β * (2*η*π/μ^32 + 8/μ^4 + π * √(4*envelope κ β/μ^3) +
      η*π/μ^28 + η^2*π^2/μ^72) +
    2*η^2*π/μ^76 + η/μ^36 + η^2*π/μ^80 := by
  rw [←strip_scaled hk hb hm]
  unfold error duration clock budget drift toll qscale width
  field_simp;ring

theorem error_zero (hk : 0 < κ) (hb : 0 < β) (hη : 0 < η) :
    Tendsto (error κ β η) atTop (𝓝 0) := by
  have hh := ((((vanish (2*η*π) 32 (by decide)).add (vanish 8 4 (by decide))).add
    ((vanish (4*envelope κ β) 3 (by decide)).sqrt.const_mul π)).add
    (vanish (η*π) 28 (by decide))).add (vanish (η^2*π^2) 72 (by decide))
  have ht := (((hh.const_mul (candidate κ β)).add (vanish (2*η^2*π) 76 (by decide))).add
    (vanish η 36 (by decide))).add (vanish (η^2*π) 80 (by decide))
  simp only [sqrt_zero,mul_zero,add_zero] at ht
  exact ht.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ hm => (scaled hk hb hη hm).symm)

#print axioms qscale
#print axioms width
#print axioms duration
#print axioms error
#print axioms vanish
#print axioms final_span
#print axioms strip_scaled
#print axioms scaled
#print axioms error_zero
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
