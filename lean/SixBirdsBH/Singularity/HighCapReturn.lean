import SixBirdsBH.Singularity.HighCapLine

/-! The shorter attained cap of the Type-A obstruction. Constants
are fixed before the small-scale cutoff. The ray is chosen afterwards. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace SixBirdsBH.Singularity.HighCap
set_option maxHeartbeats 1300000


def jet (v σ : ℝ) (i : Fin 2) := if i = 0 then v+σ else v-σ

theorem radius {B s c I K η x r d f : ℝ}
    (h : Ready B s c I K η x) (hr : 0 < r) (hf : |f| ≤ B)
    (hd : |d| ≤ η * x ^ (-(15/2) : ℝ) * r) :
    2*d*f ≤ (c/8*K/4)*x ^ (-(15/2) : ℝ)*r := by
  have hx := h.1
  have hη := h.2.1
  have hb := h.2.2.2.2.2.2.2
  calc
    _ ≤ |2*d*f| := le_abs_self _
    _ = 2 * |d| * |f| := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    _ ≤ 2*(η*x ^ (-(15/2) : ℝ)*r)*B := by gcongr
    _ = 2*η*B*x ^ (-(15/2) : ℝ)*r := by ring
    _ ≤ _ := by gcongr

/-- Each price, including the transverse and lapse losses, may be
bounded by one fixed polylogarithmic factor times the square root.
The geometric multipliers include the two distinct coordinate rates. -/
theorem attained {B s c I K C R : ℝ} (n : ℝ)
    (hB : 0 ≤ B) (hs : 0 < s) (hc : 0 < c) (hi : 0 < I)
    (hk : 0 < K) (hC : 0 ≤ C) (hR : 0 < R) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ (T ε r f σ : ℝ) (g v dv a : ℝ → ℝ)
        (response affine dr : Fin 2 → ℝ),
      let η := price C n x
      0 < T → 0 ≤ ε → ε ≤ η → ε*T ≤ η → 4*(I/Real.sqrt x) ≤ Real.exp T →
      Continuous a → ContinuousOn v (Icc 0 T) →
      (∀ t ∈ Icc 0 T, 1-ε ≤ a t ∧ a t ≤ 1+ε) →
      (∀ t ∈ Icc 0 T, HasDerivAt g (v t) t) →
      (∀ t ∈ Icc 0 T, HasDerivAt v (dv t) t) →
      (∀ t ∈ Icc 0 T, |g t| ≤ B) →
      (∀ t ∈ Icc 0 T, Coframe B s η c T t (v t) (dv t) (a t)) →
      0 < r → r ≤ R * x ^ (3/2 : ℝ) → |f| ≤ B →
      (∀ i, K * x ^ (-(15/2) : ℝ) ≤ affine i) →
      (∀ i, |response i| ≤ η) →
      (∀ i, |dr i| ≤ η * x ^ (-(15/2) : ℝ) * r) →
      v T ≤ -(c/8) ∧ ∃ i : Fin 2,
        let slope := affine i * (jet (v T) σ i + response i)
        let current := (r ^ 2 * slope + 2 * r * dr i * f) / r ^ 4
        slope ≤ -(c/8 * K / 2) * x ^ (-(15/2) : ℝ) ∧
        current ≤ -(c/8 * K / (4 * R ^ 2)) * x ^ (-(21/2) : ℝ) := by
  filter_upwards [uniform (B := B) (s := s) n hc hi hk hC] with x ready
  intro T ε r f σ g v dv a response affine dr η ht he he' hslow hd ha hv hcoeff
    hg hdv hmean hcf hr hr' hf haff hw hd'
  have hl := line hB hs hc ready ht he he' hslow hd ha hv hcoeff hg hdv hmean hcf
  refine ⟨hl, typeA_same_ray_endpoint x r R (c/8) K f ready.1 hr hR (by positivity)
    hk hr' (fun _ => 1/2) (jet (v T) σ) response affine dr (fun _ => by norm_num)
    ?_ ?_ haff (fun i => (le_abs_self _).trans ((hw i).trans ready.2.2.2.2.2.2.1))
    (fun i => radius ready hr hf (hd' i))⟩
  · norm_num [Fin.sum_univ_two]
  · norm_num [Fin.sum_univ_two,jet]
    linarith

#print axioms radius
#print axioms attained
end SixBirdsBH.Singularity.HighCap
