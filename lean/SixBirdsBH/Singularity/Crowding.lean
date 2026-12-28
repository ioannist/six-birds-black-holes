import SixBirdsBH.Foundation.FiniteLaw
import Mathlib.Tactic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Lattice.Fold

/-! Total variation and the Dobrushin estimate for genuine stochastic rows.
The minimum-row reference keeps every coefficient nonnegative; an arbitrary
reference row cannot be used when discarding negative signed masses. -/

noncomputable section
namespace SixBirdsBH.Singularity.Crowding

open scoped BigOperators

/-- API adapter: upstream Law.ext expects equality of mass functions; the owned
FiniteLaw.ext expects pointwise equality. No probability fact is assumed. -/
theorem law_ext {α : Type*} [Fintype α] {p q : FiniteLaw α}
    (h : p.mass=q.mass) : p=q := FiniteLaw.ext (fun a => congrFun h a)

noncomputable def TV {α : Type*} [Fintype α] (p q : FiniteLaw α) : ℝ :=
  (∑ a, |p.mass a - q.mass a|) / 2

theorem TV_nonneg {α : Type*} [Fintype α] (p q : FiniteLaw α) : 0 ≤ TV p q :=
  div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by norm_num)

theorem TV_symm {α : Type*} [Fintype α] (p q : FiniteLaw α) : TV p q = TV q p := by
  simp only [TV, abs_sub_comm]

theorem TV_self {α : Type*} [Fintype α] (p : FiniteLaw α) : TV p p = 0 := by
  simp [TV]

theorem TV_eq_zero_iff {α : Type*} [Fintype α] (p q : FiniteLaw α) :
    TV p q = 0 ↔ p = q := by
  constructor
  · intro h
    have hz : ∑ a, |p.mass a - q.mass a| = 0 := by
      unfold TV at h
      linarith
    have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => abs_nonneg
      (p.mass a - q.mass a))).mp hz
    apply law_ext
    funext a
    exact sub_eq_zero.mp (abs_eq_zero.mp (heach a (Finset.mem_univ a)))
  · intro h; subst q; exact TV_self p

theorem TV_triangle {α : Type*} [Fintype α] (p q r : FiniteLaw α) :
    TV p r ≤ TV p q + TV q r := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => abs_sub_le (p.mass a)
    (q.mass a) (r.mass a))
  rw [Finset.sum_add_distrib] at h
  unfold TV
  linarith

theorem positivePart_formula (x : ℝ) : max x 0 = (|x| + x) / 2 := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx, abs_of_nonneg hx]; ring
  · have hx' := le_of_not_ge hx
    rw [max_eq_right hx', abs_of_nonpos hx']; ring

theorem TV_positivePart {α : Type*} [Fintype α] (p q : FiniteLaw α) :
    TV p q = ∑ a, max (p.mass a - q.mass a) 0 := by
  simp_rw [positivePart_formula]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    p.total, q.total]
  simp [TV]

noncomputable def eventMass {α : Type*} [Fintype α] (p : FiniteLaw α) (s : Finset α) : ℝ :=
  ∑ a ∈ s, p.mass a

theorem eventDifference_le_TV {α : Type*} [Fintype α] (p q : FiniteLaw α) (s : Finset α) :
    eventMass p s - eventMass q s ≤ TV p q := by
  classical
  rw [TV_positivePart]
  unfold eventMass
  rw [← Finset.sum_sub_distrib]
  apply le_trans (Finset.sum_le_sum (fun a _ => le_max_left (p.mass a - q.mass a) 0))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
    (fun a _ _ => le_max_right _ _)

noncomputable def positiveSet {α : Type*} [Fintype α] (p q : FiniteLaw α) : Finset α := by
  classical
  exact Finset.univ.filter (fun a => 0 < p.mass a - q.mass a)

theorem TV_attained {α : Type*} [Fintype α] (p q : FiniteLaw α) :
    TV p q = eventMass p (positiveSet p q) - eventMass q (positiveSet p q) := by
  classical
  rw [TV_positivePart]
  unfold eventMass positiveSet
  rw [← Finset.sum_sub_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs with h
  · exact max_eq_left (le_of_lt h)
  · exact max_eq_right (le_of_not_gt h)

theorem eventMass_mixture {α β : Type*} [Fintype α] [Fintype β]
    (w : FiniteLaw α) (K : α → FiniteLaw β) (s : Finset β) :
    eventMass (FiniteLaw.mixture w K) s = ∑ a, w.mass a * eventMass (K a) s := by
  unfold eventMass FiniteLaw.mixture
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

theorem signed_product_bound {x t rho : ℝ} (ht : 0 ≤ t) (hrho : t ≤ rho) :
    x * t ≤ max x 0 * rho := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]; exact mul_le_mul_of_nonneg_left hrho hx
  · rw [max_eq_right (le_of_not_ge hx), zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx) ht

/-- The event proof of Dobrushin contraction, before taking the row maximum. -/
theorem TV_mixture_contraction {α β : Type*} [Fintype α] [Nonempty α] [Fintype β]
    (p q : FiniteLaw α) (K : α → FiniteLaw β) (rho : ℝ)
    (hrows : ∀ i j, TV (K i) (K j) ≤ rho) :
    TV (FiniteLaw.mixture p K) (FiniteLaw.mixture q K) ≤ rho * TV p q := by
  classical
  let s := positiveSet (FiniteLaw.mixture p K) (FiniteLaw.mixture q K)
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ
    (fun i => eventMass (K i) s) Finset.univ_nonempty
  have hcoeff (i : α) : 0 ≤ eventMass (K i) s - eventMass (K j) s :=
    sub_nonneg.mpr (hj i (Finset.mem_univ i))
  have hcoeff' (i : α) : eventMass (K i) s - eventMass (K j) s ≤ rho :=
    le_trans (eventDifference_le_TV (K i) (K j) s) (hrows i j)
  have hsum : (∑ i, (p.mass i - q.mass i) * eventMass (K i) s) =
      ∑ i, (p.mass i - q.mass i) * (eventMass (K i) s - eventMass (K j) s) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
      p.total, q.total]
    ring
  rw [TV_attained, eventMass_mixture, eventMass_mixture, ← Finset.sum_sub_distrib]
  change (∑ i, (p.mass i * eventMass (K i) s - q.mass i * eventMass (K i) s)) ≤ _
  simp_rw [← sub_mul]
  rw [hsum, TV_positivePart, mul_comm rho, Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => signed_product_bound (hcoeff i) (hcoeff' i))

noncomputable def dobrushin {α : Type*} [Fintype α] [Nonempty α]
    (K : α → FiniteLaw α) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun ij : α × α => TV (K ij.1) (K ij.2))

theorem TV_row_le_dobrushin {α : Type*} [Fintype α] [Nonempty α]
    (K : α → FiniteLaw α) (i j : α) : TV (K i) (K j) ≤ dobrushin K :=
  by
  unfold dobrushin
  exact Finset.le_sup' (fun ij : α × α => TV (K ij.1) (K ij.2)) (Finset.mem_univ (i, j))

theorem dobrushin_contraction {α : Type*} [Fintype α] [Nonempty α]
    (K : α → FiniteLaw α) (p q : FiniteLaw α) :
    TV (FiniteLaw.mixture p K) (FiniteLaw.mixture q K) ≤ dobrushin K * TV p q :=
  TV_mixture_contraction p q K (dobrushin K) (TV_row_le_dobrushin K)

/-- The full real total-variation epsilon-stability separation theorem. -/
theorem contractive_separation {α : Type*} [Fintype α] [Nonempty α]
    (K : α → FiniteLaw α) (hrho : dobrushin K < 1) (p q : FiniteLaw α) (ε : ℝ)
    (hp : TV p (FiniteLaw.mixture p K) ≤ ε) (hq : TV q (FiniteLaw.mixture q K) ≤ ε) :
    TV p q ≤ 2 * ε / (1 - dobrushin K) := by
  have htriangle := TV_triangle p (FiniteLaw.mixture p K) q
  have htriangle' := TV_triangle (FiniteLaw.mixture p K) (FiniteLaw.mixture q K) q
  have hcon := dobrushin_contraction K p q
  rw [TV_symm (FiniteLaw.mixture q K) q] at htriangle'
  apply (le_div_iff₀ (sub_pos.mpr hrho)).mpr
  nlinarith

theorem contractive_stationary_unique {α : Type*} [Fintype α] [Nonempty α]
    (K : α → FiniteLaw α) (hrho : dobrushin K < 1) (p q : FiniteLaw α)
    (hp : FiniteLaw.mixture p K = p) (hq : FiniteLaw.mixture q K = q) : p = q := by
  have h := contractive_separation K hrho p q 0 (by rw [hp, TV_self])
    (by rw [hq, TV_self])
  simp only [mul_zero, zero_div] at h
  exact (TV_eq_zero_iff p q).mp (le_antisymm h (TV_nonneg p q))

/-- Probability normalization bounds the actual row coefficient; neither
bound is a freely supplied kernel parameter. -/
theorem TV_le_one {α : Type*} [Fintype α] (p q : FiniteLaw α) : TV p q≤1 := by
  have h : (∑a,|p.mass a-q.mass a|)≤∑a,(p.mass a+q.mass a) :=
    Finset.sum_le_sum (fun a _ => abs_sub_le_iff.mpr ⟨by linarith [p.nonneg a,q.nonneg a],
      by linarith [p.nonneg a,q.nonneg a]⟩)
  rw [Finset.sum_add_distrib,p.total,q.total] at h
  unfold TV
  linarith

theorem dobrushin_nonneg {α : Type*} [Fintype α] [Nonempty α]
    (K : α → FiniteLaw α) : 0≤dobrushin K := by
  classical
  let a : α := Classical.choice inferInstance
  simpa only [TV_self] using TV_row_le_dobrushin K a a

theorem dobrushin_le_one {α : Type*} [Fintype α] [Nonempty α]
    (K : α → FiniteLaw α) : dobrushin K≤1 := by
  unfold dobrushin
  apply Finset.sup'_le
  intro pair _
  exact TV_le_one (K pair.1) (K pair.2)

/-- All parameters are real, including irrational biases. -/
def biasLaw (d : ℝ) (hl : -(1/2 : ℝ)≤d) (hh : d≤1/2) : FiniteLaw Bool where
  mass b := if b then 1/2-d else 1/2+d
  nonneg b := by cases b <;> dsimp <;> linarith
  total := by simp [Fintype.sum_bool] <;> ring

def averagingKernel (b : Bool) : FiniteLaw Bool :=
  biasLaw (if b then -1/4 else 1/4) (by cases b <;> norm_num) (by cases b <;> norm_num)

theorem TV_bias_distance (d e : ℝ) (hdl : -(1/2 : ℝ)≤d) (hdh : d≤1/2)
    (hel : -(1/2 : ℝ)≤e) (heh : e≤1/2) :
    TV (biasLaw d hdl hdh) (biasLaw e hel heh)=|d-e| := by
  have hm (b : Bool) : (biasLaw d hdl hdh).mass b-(biasLaw e hel heh).mass b=
      if b then -(d-e) else d-e := by
    cases b <;> dsimp [biasLaw] <;> ring
  unfold TV
  simp_rw [hm]
  simp [Fintype.sum_bool,abs_neg]
  rw [abs_sub_comm e d]
  ring

theorem averaging_step (d : ℝ) (hl : -(1/2 : ℝ)≤d) (hh : d≤1/2) :
    FiniteLaw.mixture (biasLaw d hl hh) averagingKernel=
      biasLaw (d/2) (by linarith) (by linarith) := by
  apply FiniteLaw.ext
  intro b
  cases b <;> simp [FiniteLaw.mixture,biasLaw,averagingKernel,Fintype.sum_bool] <;> ring

theorem averaging_dobrushin : dobrushin averagingKernel=1/2 := by
  apply le_antisymm
  · unfold dobrushin
    apply Finset.sup'_le
    rintro ⟨i,j⟩ _
    cases i <;> cases j <;> norm_num [TV,averagingKernel,biasLaw,Fintype.sum_bool]
  · have h := TV_row_le_dobrushin averagingKernel false true
    norm_num [TV,averagingKernel,biasLaw,Fintype.sum_bool] at h
    exact h

theorem bias_stability (d : ℝ) (hl : -(1/2 : ℝ)≤d) (hh : d≤1/2) :
    TV (biasLaw d hl hh) (FiniteLaw.mixture (biasLaw d hl hh) averagingKernel)=|d|/2 := by
  rw [averaging_step,TV_bias_distance]
  have he : d-d/2=d/2 := by ring
  rw [he,abs_div]
  norm_num

def positiveLaw (d : ℝ) (hd : 0≤d) (hh : d≤1/2) : FiniteLaw Bool :=
  biasLaw d (by linarith) hh

def negativeLaw (d : ℝ) (hd : 0≤d) (hh : d≤1/2) : FiniteLaw Bool :=
  biasLaw (-d) (by linarith) (by linarith)

theorem actual_epsilon_stability (d : ℝ) (hd : 0≤d) (hh : d≤1/2) :
    TV (positiveLaw d hd hh) (FiniteLaw.mixture (positiveLaw d hd hh) averagingKernel)=d/2 ∧
    TV (negativeLaw d hd hh) (FiniteLaw.mixture (negativeLaw d hd hh) averagingKernel)=d/2 := by
  constructor
  · simpa [positiveLaw,abs_of_nonneg hd] using bias_stability d (by linarith) hh
  · simpa [negativeLaw,abs_neg,abs_of_nonneg hd] using bias_stability (-d) (by linarith) (by linarith)

theorem actual_separation (d : ℝ) (hd : 0≤d) (hh : d≤1/2) :
    TV (positiveLaw d hd hh) (negativeLaw d hd hh)=2*d := by
  unfold positiveLaw negativeLaw
  rw [TV_bias_distance]
  have he : d-(-d)=2*d := by ring
  rw [he,abs_mul,abs_of_nonneg hd]
  norm_num

theorem actual_sharp_floor (d : ℝ) (hd : 0≤d) (hh : d≤1/2) :
    TV (positiveLaw d hd hh) (negativeLaw d hd hh)=
      2*(d/2)/(1-dobrushin averagingKernel) := by
  rw [actual_separation,averaging_dobrushin]
  ring

def uniformLaw : FiniteLaw Bool := biasLaw 0 (by norm_num) (by norm_num)

theorem uniform_stationary : FiniteLaw.mixture uniformLaw averagingKernel=uniformLaw := by
  unfold uniformLaw
  rw [averaging_step]
  apply FiniteLaw.ext
  intro b
  simp [biasLaw]

theorem averaging_unique_stationary (p : FiniteLaw Bool)
    (hp : FiniteLaw.mixture p averagingKernel=p) : p=uniformLaw :=
  contractive_stationary_unique averagingKernel (by rw [averaging_dobrushin];norm_num)
    p uniformLaw hp uniform_stationary

def identityKernel (b : Bool) : FiniteLaw Bool := FiniteLaw.point b

theorem identity_step (p : FiniteLaw Bool) : FiniteLaw.mixture p identityKernel=p := by
  apply FiniteLaw.ext
  intro b
  simp [FiniteLaw.mixture,identityKernel,FiniteLaw.point,mul_ite]

theorem identity_dobrushin : dobrushin identityKernel=1 := by
  apply le_antisymm (dobrushin_le_one identityKernel)
  have h := TV_row_le_dobrushin identityKernel false true
  norm_num [TV,identityKernel,FiniteLaw.point,Fintype.sum_bool] at h
  exact h

theorem identity_two_distinct_stationary :
    FiniteLaw.mixture (FiniteLaw.point false) identityKernel=FiniteLaw.point false ∧
    FiniteLaw.mixture (FiniteLaw.point true) identityKernel=FiniteLaw.point true ∧
    FiniteLaw.point false≠FiniteLaw.point true := by
  refine ⟨identity_step _,identity_step _,?_⟩
  intro he
  have h := congrArg (fun p : FiniteLaw Bool => p.mass false) he
  norm_num [FiniteLaw.point] at h

/-- Removing the strict gate produces a false inequality under totalized real
division. The paper's positive-denominator theorem does not apply here. -/
theorem unguarded_identity_floor_false :
    ¬TV (FiniteLaw.point false) (FiniteLaw.point true)≤2*0/(1-dobrushin identityKernel) := by
  rw [identity_dobrushin]
  norm_num [TV,FiniteLaw.point,Fintype.sum_bool]

end SixBirdsBH.Singularity.Crowding
