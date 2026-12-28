import SixBirdsBH.Singularity.RetirementClock

noncomputable section
namespace SixBirdsBH.Singularity.Retirement
open scoped Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 1100000

namespace Clock
variable (p : Clock)
open Real
variable {u : ℝ}

def c := p.ε/p.U^2
def phase (u : ℝ) := 8*(u+p.U/4)/p.U
def frozen (u : ℝ) := min u (-p.U/8)
def g (u : ℝ) := φ (p.phase u)*(p.ε/(p.frozen u)^2) + (1-φ (p.phase u))*p.c
def price (u : ℝ) := p.g u * φ (u-p.u₁)
def early := -p.U/4
def lam (u : ℝ) := 1-(4*p.ε/p.U + ∫ v in p.early..u, p.price v)
def star := p.lam p.u₂

theorem frozen_neg (u : ℝ) : p.frozen u < 0 :=
  lt_of_le_of_lt (min_le_right _ _) (by linarith [p.start])
theorem c_pos : 0 < p.c := div_pos p.loss (pow_pos p.start _)

theorem exact_rate (hu : u ≤ p.early) : p.g u = p.ε/u^2 := by
  have h : p.phase u ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (by unfold early at hu; linarith) p.start.le
  unfold early at hu
  simp [g,φ_first h,frozen,min_eq_left (show u ≤ -p.U/8 by linarith [p.start])]
theorem constant_rate (hu : -p.U/8 ≤ u) : p.g u = p.c := by
  have h : 1 ≤ p.phase u := (one_le_div p.start).mpr (by linarith)
  simp [g,φ_last h]

theorem g_cont : Continuous p.g := by
  have hh : Continuous p.phase :=
    (continuous_const.mul (continuous_id'.add continuous_const)).div_const _
  have hx : Continuous p.frozen := continuous_id'.min continuous_const
  have hf := φ_cont.comp hh
  exact (hf.mul (continuous_const.div (hx.pow 2)
    (fun x => pow_ne_zero _ (p.frozen_neg x).ne))).add
      ((continuous_const.sub hf).mul continuous_const)
theorem price_cont : Continuous p.price :=
  p.g_cont.mul (φ_cont.comp (continuous_id'.sub continuous_const))

theorem g_pos (u : ℝ) : 0 < p.g u := by
  have hv := φ_range (p.phase u)
  have he := div_pos p.loss (sq_pos_of_ne_zero (p.frozen_neg u).ne)
  rcases hv.1.eq_or_lt with h|h
  · simpa only [g,← h,zero_mul,sub_zero,one_mul,zero_add] using p.c_pos
  exact add_pos_of_pos_of_nonneg (mul_pos h he)
    (mul_nonneg (sub_nonneg.mpr hv.2) p.c_pos.le)

theorem budget (u : ℝ) : p.g u ≤ 64*p.c := by
  have hf : -p.U/8 ≥ p.frozen u := min_le_right _ _
  have h : p.U^2 ≤ 64*(p.frozen u)^2 := by nlinarith [p.start]
  have hn := sq_pos_of_ne_zero (p.frozen_neg u).ne
  have hb : p.ε/(p.frozen u)^2 ≤ 64*p.c := by
    rw [c,mul_div_assoc',div_le_div_iff₀ hn (pow_pos p.start _)]
    nlinarith only [mul_le_mul_of_nonneg_left h p.loss.le]
  have hv := φ_range (p.phase u)
  unfold g
  nlinarith [mul_le_mul_of_nonneg_left hb hv.1,
    mul_nonneg (sub_nonneg.mpr hv.2) p.c_pos.le]

theorem price_range (u : ℝ) : p.price u ∈ Icc (0:ℝ) (64*p.c) :=
  ⟨mul_nonneg (p.g_pos u).le (φ_range _).1,
   (mul_le_of_le_one_right (p.g_pos u).le (φ_range _).2).trans (p.budget u)⟩

theorem taper (hu : p.u₂ ≤ u) : p.price u = 0 := by
  have h : 1 ≤ u-p.u₁ := by unfold u₂ at hu; unfold u₁; linarith
  simp [price,φ_last h]

theorem live (hu : u ≤ p.u₁) : p.price u = p.g u := by
  simp [price,φ_first (sub_nonpos.mpr hu)]
theorem lam_rate (u : ℝ) : HasDerivAt p.lam (-p.price u) u :=
  ((primitive p.price_cont p.early u).const_add _).const_sub _
end Clock

#print axioms Clock.frozen_neg
#print axioms Clock.c_pos
#print axioms Clock.exact_rate
#print axioms Clock.constant_rate
#print axioms Clock.g_cont
#print axioms Clock.price_cont
#print axioms Clock.g_pos
#print axioms Clock.budget
#print axioms Clock.price_range
#print axioms Clock.taper
#print axioms Clock.live
#print axioms Clock.lam_rate
end SixBirdsBH.Singularity.Retirement
