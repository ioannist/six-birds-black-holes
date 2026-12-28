import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryDiagonal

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
variable {H : Type} [NormedAddCommGroup H]

def stripAtom (κ β μ δ : ℝ) (z : ℝ≥0∞) := ∃ x l : ℝ, 0 ≤ x ∧
  z = ∫⁻ y in Set.Icc (l-δ) (l+δ),
    ENNReal.ofReal (rate κ β μ x (√(4*β*μ*y)))

def strip (κ β μ δ : ℝ) := √(4*δ*(envelope κ β*μ))

theorem strip_price (hk : 0 < κ) (hb : 0 < β) (hm : 1 ≤ μ) (hd : 0 < δ)
    {z : ℝ≥0∞} (h : stripAtom κ β μ δ z) : z ≤ ENNReal.ofReal (envelope κ β*μ*(2*δ)) := by
  obtain ⟨x,l,hx,rfl⟩ := h
  have he := envelope_pos hk hb
  have hp := one_pos.trans_le hm
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (envelope κ β*μ))
    fun _ => ENNReal.ofReal_le_ofReal (rate_flat hk hb hm hx (sqrt_nonneg _))).trans ?_
  rw [setLIntegral_const,Real.volume_Icc,show l+δ-(l-δ) = 2*δ by ring,
    ENNReal.ofReal_mul (by positivity : 0 ≤ envelope κ β*μ)]

theorem short_strip (hk : 0 < κ) (hb : 0 < β) (hm : 1 ≤ μ) (hd : 0 < δ)
    {x y : H} (hx : ‖x‖ ≤ 1) (h : Disintegrates (stripAtom κ β μ δ) (2*‖x‖^2) (‖y‖^2)) :
    ‖y‖ ≤ strip κ β μ δ := by
  have he := envelope_pos hk hb
  have hp := one_pos.trans_le hm
  have ha := h.bound (by positivity) (by positivity : 0 ≤ envelope κ β*μ*(2*δ))
    (fun z hz => strip_price hk hb hm hd hz)
  apply Real.le_sqrt_of_sq_le
  apply ha.trans
  have ht := pow_le_pow_left₀ (norm_nonneg _) hx 2
  calc
    _ ≤ envelope κ β*μ*(2*δ)*(2*(1:ℝ)^2) := by gcongr
    _ = _ := by ring

def remoteAtom (δ : ℝ) (z : ℝ≥0∞) := ∃ x : ℝ, δ ≤ |x| ∧ z = ENNReal.ofReal (1/x^2)

theorem remote (hd : 0 < δ) {x y : H}
    (h : Disintegrates (remoteAtom δ) (‖x‖^2) (‖y‖^2)) : ‖y‖ ≤ ‖x‖/δ := by
  have h₀ : ∀ z, remoteAtom δ z → z ≤ ENNReal.ofReal (1/δ^2) := by
    rintro z ⟨u,hu,rfl⟩
    rw [←sq_abs u]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  refine le_of_sq_le_sq ?_ (by positivity)
  exact (h.bound (by positivity) (by positivity) h₀).trans (by rw [div_pow];exact le_of_eq (by ring))

#print axioms stripAtom
#print axioms strip
#print axioms strip_price
#print axioms short_strip
#print axioms remoteAtom
#print axioms remote
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
