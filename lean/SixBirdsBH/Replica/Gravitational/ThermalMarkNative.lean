import SixBirdsBH.Replica.Gravitational.ThermalMarkLocal
import SixBirdsBH.Replica.Gravitational.ThermalMarkChannel

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Series
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (s : Series H F)
variable {κ η : ℝ}

/-- The two actual decompositions, using the same projected channels.
The unfiltered physical append has both input and output integrations
on the entire half-line. The vacuum block has only one integration. -/
structure Native (s : Series H F) (κ η : ℝ) : Prop where
  fixed : ∀ᶠ μ in atTop, Nonempty (Ordered κ μ (s.cell μ))
  full : ∀ᶠ μ in atTop, ∀ n : ℕ, ∀ x ∈ (s.full μ).row n,
    Disintegrates (globalAtom κ μ) (((n+1:ℕ):ℝ)*‖x‖^2)
      (‖(s.meter μ).test.Q (n+1) ((s.body μ).L x) -
        (s.body μ).L ((s.meter μ).test.Q n x)‖^2)
  coupling : ∀ᶠ μ in atTop, |(s.air μ).q| = η / μ^44

theorem all_grades (hk : 0 < κ) (h : s.Native κ η) :
    ∀ᶠ μ in atTop, (s.body μ).Birth := by
  filter_upwards [h.full,all_prices κ hk] with μ hx hu
  intro i x hi
  have he := (hx i x hi).bound (by positivity) (show 0 ≤ (rate μ)^4 by positivity) hu
  refine le_of_sq_le_sq (he.trans ?_) (by positivity)
  have hc : (1:ℝ) ≤ ((i+1:ℕ):ℝ) := by simp
  have hp := mul_le_mul_of_nonneg_right (show ((i+1:ℕ):ℝ) ≤ (((i+1:ℕ):ℝ))^2 by nlinarith)
    (show 0 ≤ (rate μ)^4 * ‖x‖^2 by positivity)
  linarith

theorem weak (h : s.Native κ η) : ∀ᶠ μ in atTop, |(s.air μ).q| ≤ 1 := by
  filter_upwards [h.coupling,eventually_ge_atTop η,eventually_ge_atTop (1:ℝ)] with μ hh he h1
  rw [hh,div_le_one (by positivity)]
  exact he.trans (le_self_pow₀ h1 (by decide : 44 ≠ 0))

/-- Whole-channel conclusion with preassigned positive heat and coupling,
retaining every permitted completion. -/
theorem native (hk : 0 < κ) (hη : 0 < η) (h : s.Native κ η) :
    s.Return share ∧
    ∀ C : ℝ, 0 ≤ C → ∀ᶠ μ in atTop,
      C / |(s.air μ).q|^2 * μ^5 ≤ window μ := by
  have hc := Cell.ready s.cell hk h.fixed
  refine ⟨s.channel share limit_share ((eventually_ge_atTop (1:ℝ)).mono fun _ hm => share_unit hm)
    hc (s.all_grades hk h) (s.weak h),?_⟩
  intro C _
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (93:ℕ) (π^2/4)
    (by positivity)).const_mul (C/η^2)
  filter_upwards [h.coupling,eventually_gt_atTop (0:ℝ),ht.eventually
    (gt_mem_nhds (show C/η^2*0 < 1 by simp))] with μ hh hm h₁
  rw [hh,window]
  change C/η^2*(μ ^ ((93:ℕ):ℝ)*exp (-(π^2/4)*μ)) < 1 at h₁
  rw [Real.rpow_natCast,show -(π^2/4)*μ = -(π^2*μ/4) by ring,exp_neg] at h₁
  field_simp at h₁ ⊢
  nlinarith
end Series

#print axioms Series.all_grades
#print axioms Series.weak
#print axioms Series.native
end SixBirdsBH.Replica.Gravitational.ThermalMark
