import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! Actual two-branch cut/free-energy model for Dictionary T4.2.
All scalar functions are Mathlib real log/exp/tanh. No thermal adapter,
replica/quenched entropy interpretation, or closure-deficit premise is hidden
in these statements. Quantitative identities hold on all real t; the physical
interval restriction is returned separately under 0 ≤ S₀. -/
noncomputable section
open scoped Topology
open Filter Real
namespace SixBirdsBH.Dictionary.SoftMin

def branchCost (S₀ t : ℝ) (island : Bool) : ℝ := if island then S₀-t else t
def tropical (S₀ t : ℝ) : ℝ := min t (S₀-t)
def margin (S₀ t : ℝ) : ℝ := |S₀-2*t|
def minimizer (S₀ t : ℝ) (b : Bool) : Prop := branchCost S₀ t b=tropical S₀ t
def partition (S₀ ε t : ℝ) : ℝ := exp (-t/ε)+exp (-(S₀-t)/ε)
def freeEnergy (S₀ ε t : ℝ) : ℝ := -ε*log (partition S₀ ε t)
def deficit (S₀ ε t : ℝ) : ℝ := tropical S₀ t-freeEnergy S₀ ε t
def islandWeight (S₀ ε t : ℝ) : ℝ := exp (-(S₀-t)/ε)/partition S₀ ε t
def noIslandWeight (S₀ ε t : ℝ) : ℝ := exp (-t/ε)/partition S₀ ε t

theorem margin_nonnegative (S₀ t : ℝ) : 0≤margin S₀ t := abs_nonneg _
theorem margin_zero_iff (S₀ t : ℝ) : margin S₀ t=0 ↔ t=S₀/2 := by
  rw [margin,abs_eq_zero]
  constructor <;> intro h <;> linarith

theorem tropical_pre (S₀ t : ℝ) (ht : t<S₀/2) : tropical S₀ t=t :=
  min_eq_left (by linarith)
theorem tropical_post (S₀ t : ℝ) (ht : S₀/2<t) : tropical S₀ t=S₀-t :=
  min_eq_right (by linarith)
theorem tropical_tie (S₀ : ℝ) : tropical S₀ (S₀/2)=S₀/2 := by
  unfold tropical
  rw [show S₀-S₀/2=S₀/2 by ring,min_self]

theorem pre_unique_minimizer (S₀ t : ℝ) (ht : t<S₀/2) (b : Bool) :
    minimizer S₀ t b ↔ b=false := by
  rw [minimizer,tropical_pre S₀ t ht]
  cases b <;> simp [branchCost] <;> linarith

theorem post_unique_minimizer (S₀ t : ℝ) (ht : S₀/2<t) (b : Bool) :
    minimizer S₀ t b ↔ b=true := by
  rw [minimizer,tropical_post S₀ t ht]
  cases b <;> simp [branchCost] <;> linarith

theorem both_minimize_iff_tie (S₀ t : ℝ) :
    (minimizer S₀ t false ∧ minimizer S₀ t true) ↔ t=S₀/2 := by
  constructor
  · rintro ⟨h₀,h₁⟩
    simp only [minimizer,branchCost,Bool.false_eq_true,ite_false,ite_true] at h₀ h₁
    linarith
  · rintro rfl
    simp [minimizer,branchCost,tropical_tie]
    ring

theorem tropical_pre_derivative (S₀ t : ℝ) (ht : t<S₀/2) :
    HasDerivAt (tropical S₀) 1 t := by
  apply (hasDerivAt_id t).congr_of_eventuallyEq
  filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
  exact tropical_pre S₀ u hu

theorem tropical_post_derivative (S₀ t : ℝ) (ht : S₀/2<t) :
    HasDerivAt (tropical S₀) (-1) t := by
  apply ((hasDerivAt_id t).const_sub S₀).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
  exact tropical_post S₀ u hu

theorem partition_positive (S₀ ε t : ℝ) : 0<partition S₀ ε t := by
  unfold partition
  positivity

/-- Exact log-sum factorization around the FIRST candidate, before selection. -/
theorem log_sum_factor (a b ε : ℝ) :
    log (exp (-a/ε)+exp (-b/ε))=(-a/ε)+log (1+exp (-(b-a)/ε)) := by
  have hf : exp (-a/ε)+exp (-b/ε)=exp (-a/ε)*(1+exp (-(b-a)/ε)) := by
    rw [mul_add,mul_one,← exp_add]
    congr 1
    congr 1
    ring
  rw [hf,log_mul (exp_ne_zero _) (by positivity),log_exp]

theorem log_sum_selected (a b ε : ℝ) :
    log (exp (-a/ε)+exp (-b/ε))=-(min a b)/ε+log (1+exp (-|b-a|/ε)) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab,abs_of_nonneg (sub_nonneg.mpr hab),log_sum_factor]
  · rw [min_eq_right hba,abs_of_nonpos (sub_nonpos.mpr hba),add_comm (exp (-a/ε)) (exp (-b/ε)),log_sum_factor]
    congr 3
    ring

/-- Exact defect of the ORIGINAL exponential/log definition, not a supplied field. -/
theorem deficit_exact (S₀ ε t : ℝ) (hε : 0<ε) :
    deficit S₀ ε t=ε*log (1+exp (-margin S₀ t/ε)) := by
  unfold deficit freeEnergy partition tropical margin
  rw [log_sum_selected]
  rw [show S₀-t-t=S₀-2*t by ring]
  field_simp [ne_of_gt hε]
  ring

theorem deficit_positive (S₀ ε t : ℝ) (hε : 0<ε) : 0<deficit S₀ ε t := by
  rw [deficit_exact S₀ ε t hε]
  apply mul_pos hε
  exact log_pos (by have := exp_pos (-margin S₀ t/ε); linarith)

theorem deficit_bounds (S₀ ε t : ℝ) (hε : 0<ε) :
    0≤deficit S₀ ε t ∧ deficit S₀ ε t≤ε*log 2 ∧
      deficit S₀ ε t≤ε*exp (-margin S₀ t/ε) := by
  have hp := exp_pos (-margin S₀ t/ε)
  have hle : exp (-margin S₀ t/ε)≤1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (margin_nonnegative S₀ t)) hε.le)
  rw [deficit_exact S₀ ε t hε]
  refine ⟨mul_nonneg hε.le (log_nonneg (by linarith)),?_,?_⟩
  · exact mul_le_mul_of_nonneg_left (log_le_log (by positivity) (by linarith)) hε.le
  · have hlog := log_le_sub_one_of_pos (show 0<1+exp (-margin S₀ t/ε) by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le

theorem free_energy_sandwich (S₀ ε t : ℝ) (hε : 0<ε) :
    tropical S₀ t-ε*log 2≤freeEnergy S₀ ε t ∧ freeEnergy S₀ ε t≤tropical S₀ t := by
  have hb := deficit_bounds S₀ ε t hε
  unfold deficit at hb
  constructor <;> linarith [hb.1,hb.2.1]

theorem tie_deficit (S₀ ε : ℝ) (hε : 0<ε) : deficit S₀ ε (S₀/2)=ε*log 2 := by
  rw [deficit_exact S₀ ε (S₀/2) hε,(margin_zero_iff S₀ (S₀/2)).mpr rfl]
  norm_num

theorem deficit_strict_off_tie (S₀ ε t : ℝ) (hε : 0<ε) (ht : t≠S₀/2) :
    deficit S₀ ε t<ε*log 2 := by
  have hm : 0<margin S₀ t := lt_of_le_of_ne (margin_nonnegative S₀ t)
    (fun h => ht ((margin_zero_iff S₀ t).mp h.symm))
  have hr : exp (-margin S₀ t/ε)<1 := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hm) hε)
  rw [deficit_exact S₀ ε t hε]
  exact mul_lt_mul_of_pos_left (log_lt_log (by positivity) (by linarith)) hε

theorem unique_deficit_maximum (S₀ ε t : ℝ) (hε : 0<ε) :
    deficit S₀ ε t≤deficit S₀ ε (S₀/2) ∧
      (deficit S₀ ε t=deficit S₀ ε (S₀/2) ↔ t=S₀/2) := by
  rw [tie_deficit S₀ ε hε]
  refine ⟨(deficit_bounds S₀ ε t hε).2.1,?_⟩
  constructor
  · intro h
    by_contra ht
    exact (ne_of_lt (deficit_strict_off_tie S₀ ε t hε ht)) h
  · rintro rfl
    exact tie_deficit S₀ ε hε

/-- Both weights are ACTUAL normalized Boltzmann weights of the declared cuts. -/
theorem normalized_weights (S₀ ε t : ℝ) :
    0 < islandWeight S₀ ε t ∧ islandWeight S₀ ε t<1 ∧
    0<noIslandWeight S₀ ε t ∧ noIslandWeight S₀ ε t<1 ∧
      islandWeight S₀ ε t+noIslandWeight S₀ ε t=1 := by
  have ha := exp_pos (-t/ε)
  have hb := exp_pos (-(S₀-t)/ε)
  have hz := partition_positive S₀ ε t
  unfold islandWeight noIslandWeight
  refine ⟨div_pos hb hz,(div_lt_one hz).mpr (by unfold partition; linarith),
    div_pos ha hz,(div_lt_one hz).mpr (by unfold partition; linarith),?_⟩
  rw [← add_div]
  unfold partition
  rw [add_comm]
  exact div_self (by positivity)

theorem island_weight_logistic (S₀ ε t : ℝ) :
    islandWeight S₀ ε t=1/(1+exp ((S₀-2*t)/ε)) := by
  have hx : exp ((S₀-2*t)/ε)=exp (-t/ε)/exp (-(S₀-t)/ε) := by
    rw [← exp_sub]
    congr 1
    ring
  have hden : 1+exp ((S₀-2*t)/ε)=partition S₀ ε t/exp (-(S₀-t)/ε) := by
    rw [hx]
    unfold partition
    field_simp
    ring
  rw [islandWeight,hden]
  field_simp [ne_of_gt (partition_positive S₀ ε t)]

theorem free_hasDerivAt_ratio (S₀ ε t : ℝ) (hε : 0<ε) :
    HasDerivAt (freeEnergy S₀ ε)
      ((exp (-t/ε)-exp (-(S₀-t)/ε))/partition S₀ ε t) t := by
  have ha := (((hasDerivAt_id t).neg).div_const ε).exp
  have hb := ((((hasDerivAt_id t).const_sub S₀).neg).div_const ε).exp
  have hd := ((ha.add hb).log (ne_of_gt (partition_positive S₀ ε t))).const_mul (-ε)
  convert hd using 1
  simp only [Pi.add_apply,Pi.neg_apply,id_eq,neg_neg]
  change (exp (-t/ε)-exp (-(S₀-t)/ε))/partition S₀ ε t =
    -ε*((exp (-t/ε)*(-1/ε)+exp (-(S₀-t)/ε)*(1/ε))/partition S₀ ε t)
  field_simp [ne_of_gt hε,ne_of_gt (partition_positive S₀ ε t)]
  ring

theorem ratio_eq_tanh (S₀ ε t : ℝ) (hε : 0<ε) :
    (exp (-t/ε)-exp (-(S₀-t)/ε))/partition S₀ ε t=tanh ((S₀-2*t)/(2*ε)) := by
  have ha : exp (-t/ε)=exp (-S₀/(2*ε))*exp ((S₀-2*t)/(2*ε)) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  have hb : exp (-(S₀-t)/ε)=exp (-S₀/(2*ε))*exp (-((S₀-2*t)/(2*ε))) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  unfold partition
  rw [ha,hb,← mul_sub,← mul_add,mul_div_mul_left _ _ (exp_ne_zero _)]
  exact (tanh_eq _).symm

theorem free_hasDerivAt_tanh (S₀ ε t : ℝ) (hε : 0<ε) :
    HasDerivAt (freeEnergy S₀ ε) (tanh ((S₀-2*t)/(2*ε))) t := by
  rw [← ratio_eq_tanh S₀ ε t hε]
  exact free_hasDerivAt_ratio S₀ ε t hε

theorem free_derivative (S₀ ε t : ℝ) (hε : 0<ε) :
    deriv (freeEnergy S₀ ε) t=tanh ((S₀-2*t)/(2*ε)) :=
  (free_hasDerivAt_tanh S₀ ε t hε).deriv

theorem derivative_weight_identity (S₀ ε t : ℝ) (hε : 0<ε) :
    deriv (freeEnergy S₀ ε) t=1-2*islandWeight S₀ ε t := by
  rw [(free_hasDerivAt_ratio S₀ ε t hε).deriv]
  unfold islandWeight partition
  field_simp [ne_of_gt (partition_positive S₀ ε t)]
  ring

theorem tie_derivative_and_weight (S₀ ε : ℝ) (hε : 0<ε) :
    deriv (freeEnergy S₀ ε) (S₀/2)=0 ∧ islandWeight S₀ ε (S₀/2)=1/2 := by
  rw [free_derivative S₀ ε (S₀/2) hε,island_weight_logistic]
  rw [show S₀-2*(S₀/2)=0 by ring]
  norm_num

theorem endpoints_negative (S₀ ε : ℝ) (hS : 0≤S₀) (hε : 0<ε) :
    freeEnergy S₀ ε 0=freeEnergy S₀ ε S₀ ∧ freeEnergy S₀ ε 0<0 ∧ freeEnergy S₀ ε S₀<0 := by
  have he : freeEnergy S₀ ε 0=freeEnergy S₀ ε S₀ := by
    simp [freeEnergy,partition,add_comm]
  have hf := deficit_positive S₀ ε 0 hε
  have ht : tropical S₀ 0=0 := by simp [tropical,min_eq_left hS]
  rw [deficit,ht] at hf
  refine ⟨he,by linarith,?_⟩
  rw [← he]
  linarith

/-- Centered cosh form is another exact chart of the ORIGINAL partition. -/
theorem partition_centered (S₀ ε t : ℝ) :
    partition S₀ ε t=2*exp (-S₀/(2*ε))*cosh ((S₀-2*t)/(2*ε)) := by
  have ha : exp (-t/ε)=exp (-S₀/(2*ε))*exp ((S₀-2*t)/(2*ε)) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  have hb : exp (-(S₀-t)/ε)=exp (-S₀/(2*ε))*exp (-((S₀-2*t)/(2*ε))) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  unfold partition
  rw [ha,hb,cosh_eq]
  ring

/-- The smooth Page curve itself also has its strict global maximum at the tie. -/
theorem free_strict_maximum (S₀ ε t : ℝ) (hε : 0<ε) (ht : t≠S₀/2) :
    freeEnergy S₀ ε t<freeEnergy S₀ ε (S₀/2) := by
  have hx : (S₀-2*t)/(2*ε)≠0 :=
    div_ne_zero (by intro h; apply ht; linarith) (by positivity)
  have hc : 0<2*exp (-S₀/(2*ε)) := by positivity
  have hz : partition S₀ ε (S₀/2)<partition S₀ ε t := by
    rw [partition_centered,partition_centered]
    rw [show S₀-2*(S₀/2)=0 by ring]
    simp only [zero_div,cosh_zero,mul_one]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (one_lt_cosh.mpr hx) hc
  have hl := log_lt_log (partition_positive S₀ ε (S₀/2)) hz
  unfold freeEnergy
  nlinarith

theorem unique_free_maximum (S₀ ε t : ℝ) (hε : 0<ε) :
    freeEnergy S₀ ε t≤freeEnergy S₀ ε (S₀/2) ∧
      (freeEnergy S₀ ε t=freeEnergy S₀ ε (S₀/2) ↔ t=S₀/2) := by
  by_cases ht : t=S₀/2
  · subst t
    exact ⟨le_rfl,iff_of_true rfl rfl⟩
  · have hs := free_strict_maximum S₀ ε t hε ht
    exact ⟨hs.le,iff_of_false (ne_of_lt hs) ht⟩

theorem interval_unique_maximum (S₀ ε : ℝ) (hS : 0≤S₀) (hε : 0<ε) :
    S₀/2∈Set.Icc (0:ℝ) S₀ ∧
    ∀ t∈Set.Icc (0:ℝ) S₀,deficit S₀ ε t≤deficit S₀ ε (S₀/2) ∧
      (deficit S₀ ε t=deficit S₀ ε (S₀/2) ↔ t=S₀/2) := by
  refine ⟨⟨by linarith,by linarith⟩,?_⟩
  intro t _
  exact unique_deficit_maximum S₀ ε t hε

end SixBirdsBH.Dictionary.SoftMin
