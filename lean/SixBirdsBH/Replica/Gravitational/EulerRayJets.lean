import SixBirdsBH.Replica.Gravitational.EulerPhysicalDensity
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Directional derivatives and the normalized first Euler correction of the eight-packet receiver. -/
noncomputable section
namespace SixBirdsBH.Replica.Gravitational.EulerRayJets
open Set Filter
open scoped Topology
abbrev Row := Fin 8
abbrev R := Row → ℝ

def point (d : R) (t : ℝ) : R := 1 + t • d
def radius (d : R) := ∑ i, |d i|

def jet (f : R → ℝ) (m : ℕ) (d : R) (t : ℝ) :=
  iteratedFDeriv ℝ m f (point d t) (fun _ => d)

private theorem in_box {d : R} (hd : radius d ≤ 1/2) {s : ℝ} (hs : s ∈ Icc 0 1) :
    point d s ∈ Icc (fun _ => (1/2:ℝ)) (fun _ => (3/2:ℝ)) := by
  have he (i : Row) : |s * d i| ≤ 1/2 := by
    have hi := Finset.single_le_sum (f:=fun i => |d i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hi.trans hd)
  constructor <;> intro i <;>
    simp only [point, Pi.add_apply, Pi.one_apply,Pi.smul_apply, smul_eq_mul] <;> linarith [(abs_le.mp (he i)).1,(abs_le.mp (he i)).2]

private theorem ray_deriv (d : R) (s : ℝ) : HasDerivAt (point d) d s := by
  unfold point
  convert ((hasDerivAt_id s).smul_const d).const_add (1:R) using 1
  simp

theorem jet_derivative (f : R → ℝ) (d : R) (s : ℝ) (m : ℕ) (hm : m < 4)
    (hf : ContDiffAt ℝ 4 f (point d s)) : HasDerivAt (jet f m d) (jet f (m+1) d s) s := by
  have hd := (hf.differentiableAt_iteratedFDeriv (m:=m) (by exact_mod_cast hm)).hasFDerivAt
  exact (hd.continuousMultilinear_apply_const (fun _ => d)).comp_hasDerivAt s (ray_deriv d s)

theorem fourth_uniform (f : R → ℝ) (hf : ∀ r : R, (∀ i, 0 < r i) → ContDiffAt ℝ 4 f r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d : R, radius d ≤ 1/2 →
      ContinuousOn (jet f 4 d) (Icc 0 1) ∧
      ∀ s ∈ Icc 0 1, |jet f 4 d s| ≤ M * radius d ^ 4 := by
  let B := Icc (fun _ : Row => (1/2:ℝ)) (fun _ => (3/2:ℝ))
  have hc : ContinuousOn (iteratedFDeriv ℝ 4 f) B := by
    intro x hx
    have hh := hf x fun i => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hx.1 i)
    exact (hh.iteratedFDeriv_right (m:=0) (i:=4) (by norm_num)).continuousAt.continuousWithinAt
  have hB : B.Nonempty := ⟨1, fun _ => by norm_num, fun _ => by norm_num⟩
  obtain ⟨x,hx,hM⟩ := isCompact_Icc.exists_isMaxOn hB hc.norm
  refine ⟨‖iteratedFDeriv ℝ 4 f x‖,norm_nonneg _,?_⟩
  intro d hd
  have hC := hc.comp (fun s _ => (ray_deriv d s).continuousAt.continuousWithinAt) (fun s hs => in_box hd hs)
  constructor
  · exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 4 => R) ℝ (fun _ => d)).continuous.comp_continuousOn hC
  · intro s hs
    have hd' : ‖d‖ ≤ radius d := (pi_norm_le_iff_of_nonempty d).mpr fun i =>
      (Finset.single_le_sum (f:=fun i => |d i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))
    have h := (iteratedFDeriv ℝ 4 f (point d s)).le_opNorm (fun _ => d)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h.trans (mul_le_mul (hM (in_box hd hs)) (pow_le_pow_left₀ (norm_nonneg _) hd' 4)
      (by positivity) (norm_nonneg _))

def basis (i : Row) : R := Pi.single i 1

private theorem basis_sum (d : R) : ∑ i, d i • basis i = d := by
  ext j
  simp [basis, Finset.sum_apply, Pi.single_apply, mul_ite]

def coefficient (f : R → ℝ) {m : ℕ} (a : Fin m → Row) :=
  iteratedFDeriv ℝ m f 1 (fun j => basis (a j))

private theorem expand_jet (f : R → ℝ) (m : ℕ) (d : R) :
    jet f m d 0 = ∑ a : Fin m → Row, coefficient f a * ∏ j, d (a j) := by
  let M := (iteratedFDeriv ℝ m f 1).toMultilinearMap
  have he := M.map_sum (fun (_ : Fin m) (i : Row) => d i • basis i)
  simp only [basis_sum] at he
  simp only [jet, point, zero_smul, add_zero]
  change M (fun _ => d) = _
  rw [he]
  apply Finset.sum_congr rfl
  intro a _
  rw [M.map_smul_univ]
  exact mul_comm _ _

private theorem sum_cons {m : ℕ} (F : (Fin (m+1) → Row) → ℝ) :
    ∑ a, F a = ∑ i : Row, ∑ u : Fin m → Row, F (Fin.cons i u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Row)).sum_comp F, Fintype.sum_prod_type]
  rfl

open JtEowEulerQuotient

def grad (f : R → ℝ) (i : Row) := coefficient f (Fin.cons i default : Fin 1 → Row)
def hessian (f : R → ℝ) (i j : Row) := coefficient f (Fin.cons i (Fin.cons j default) : Fin 2 → Row)
def cubic (f : R → ℝ) (i j k : Row) :=
  coefficient f (Fin.cons i (Fin.cons j (Fin.cons k default)) : Fin 3 → Row)

private theorem last_cons (i : Row) (v : Fin 0 → Row) : Fin.cons i v = (fun _ : Fin 1 => i) := by
  funext j
  fin_cases j
  rfl

theorem first_jet (f : R → ℝ) (d : R) :
    jet f 1 d 0 = ∑ i, grad f i * d i := by
  rw [expand_jet, sum_cons]
  simp [grad, last_cons]

theorem second_jet (f : R → ℝ) (d : R) :
    jet f 2 d 0 = ∑ i, ∑ j, hessian f i j * (d i * d j) := by
  rw [expand_jet, sum_cons]
  simp_rw [sum_cons (m:=0)]
  simp [Fin.prod_univ_succ, hessian, last_cons]

theorem third_jet (f : R → ℝ) (d : R) :
    jet f 3 d 0 = ∑ i, ∑ j, ∑ k, cubic f i j k * (d i * d j * d k) := by
  rw [expand_jet, sum_cons]
  simp_rw [sum_cons (m:=1), sum_cons (m:=0)]
  simp [Fin.prod_univ_succ, mul_assoc, cubic, last_cons]

/-- The three tensors depend only on the observable at unit intensity.
The fourth-order price is common to all deviations in the half-radius ball. -/
theorem ray_taylor (f : R → ℝ) (hf : ∀ r : R, (∀ i, 0 < r i) → ContDiffAt ℝ 4 f r) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d : R, radius d ≤ 1/2 →
      |f (1+d) - cubicTaylorPoly (f 1) (grad f) (hessian f) (cubic f) d| ≤ M / 24 * radius d ^ 4 := by
  obtain ⟨M,hM,h⟩ := fourth_uniform f hf
  have hd' (d : R) (hd : radius d ≤ 1/2) (s : ℝ) (hs : s ∈ Icc 0 1) (m : ℕ) (hm : m < 4) :=
    jet_derivative f d s m hm (hf _ fun i =>
      lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ((in_box hd hs).1 i))
  refine ⟨M, hM, jt_directional_taylor3_ball_bound (fun d => f (1+d)) id radius (f 1)
    (grad f) (hessian f) (cubic f) (1/2) M hM (jet f 0) (jet f 1) (jet f 2) (jet f 3) (jet f 4)
    (fun d _ => ?_) (fun d _ => ?_) (fun d _ => first_jet f d) (fun d _ => second_jet f d)
    (fun d _ => third_jet f d) (fun d hd s hs => hd' d hd s hs 0 (by decide))
    (fun d hd s hs => hd' d hd s hs 1 (by decide)) (fun d hd s hs => hd' d hd s hs 2 (by decide))
    (fun d hd s hs => hd' d hd s hs 3 (by decide)) (fun d hd => (h d hd).1)
    (fun d hd => (h d hd).2)⟩ <;> simp [jet, point, iteratedFDeriv_zero_apply]

open EulerGaussianReceiver EulerPhysicalDensity

local instance : MeasurableSpace Physical := borel _
local instance : BorelSpace Physical := ⟨rfl⟩

/-- On the actual eight-packet receiver both hard-selected integrals admit a
uniform cubic approximation on the same packet ball. The tensors at the centre
and their prices are chosen before the spectral law and its intensity. -/
theorem receiver_taylor (g T : ℝ) (Φ : Physical → ℝ) (hm : Measurable Φ)
    (hb : ∀ X, |Φ X| ≤ 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f ∈ ({numerator g T Φ, denominator g T} : Set (R → ℝ)),
      ∀ d : R, radius d ≤ 1/2 →
        |f (1+d) - cubicTaylorPoly (f 1) (grad f) (hessian f) (cubic f) d| ≤ M / 24 * radius d ^ 4 := by
  obtain ⟨A,hA,hN⟩ := ray_taylor _ (numerator_smooth g T Φ hm hb)
  obtain ⟨B,hB,hD⟩ := ray_taylor _ (denominator_smooth g T)
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro f hf d hd
  rcases hf with he|he
  · subst f
    exact (hN d hd).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)) (by positivity))
  · change f = denominator g T at he
    subst f
    exact (hD d hd).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)) (by positivity))

open MeasureTheory

private theorem nominal_floor {g T : ℝ} (hg : 0 < g) (hT : 20*g < T) :
    0 < denominator g T 1 ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧
      ∀ d : R, radius d ≤ δ → (3/4:ℝ) * denominator g T 1 ≤ denominator g T (1+d) := by
  obtain ⟨d,hd,hd0,_⟩ := uniform_taylor_ball_floor hg hT
  have hp : 0 < denominator g T 1 := hd.trans_le hd0
  have hc := (denominator_smooth g T 1 (fun _ => by norm_num)).continuousAt
  obtain ⟨ε,hε,he⟩ := Metric.continuousAt_iff.mp hc _ (show 0 < denominator g T 1 / 4 by positivity)
  refine ⟨hp, min (1/2) (ε/2), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
  intro v hv
  have hn : ‖v‖ ≤ radius v := (pi_norm_le_iff_of_nonempty v).mpr fun i =>
    Finset.single_le_sum (f:=fun i => |v i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have he' : dist (1+v) (1:R) < ε := by
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (hn.trans (hv.trans (min_le_right _ _))).trans_lt (by linarith)
  have ha := he he'
  rw [Real.dist_eq] at ha
  linarith [(abs_lt.mp ha).1]

def eulerCoefficient (N D : R → ℝ) (m : R) (S : Row → Row → ℝ) :=
  (firstEulerOp m S (grad N) (hessian N) * D 1 -
    N 1 * firstEulerOp m S (grad D) (hessian D)) / D 1 ^ 2

/-- Given the spectral packet moments, the original bounded physical receiver
has its own first Euler coefficient, with a positive uniform denominator.
The prices are chosen before κ, the probability law and the packet sample. -/
theorem physical_euler_return {W : Type*} [MeasurableSpace W] {g T : ℝ}
    (hg : 0 < g) (hT : 20*g < T) (Φ : Physical → ℝ) (hm : Measurable Φ)
    (hb : ∀ X, |Φ X| ≤ 1) (m : R) (S : Row → Row → ℝ)
    (C8 c1 c2 c3 : ℝ) (hC : 0 ≤ C8) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    let N := numerator g T Φ
    let D := denominator g T
    ∃ K C : ℝ, ∀ κ ≥ K, ∀ (μ : Measure W) [IsProbabilityMeasure μ] (Δ : W → R),
      Measurable Δ →
      Integrable (fun w => radius (Δ w)^8) μ →
      (∫ w, radius (Δ w)^8 ∂μ) ≤ C8 * κ^(-8:ℤ) →
      (∀ i, |(∫ w, Δ w i ∂μ) - κ^(-2:ℤ)*m i| ≤ c1*κ^(-4:ℤ)) →
      (∀ i j, |(∫ w, (Δ w i - ∫ z, Δ z i ∂μ)*(Δ w j - ∫ z, Δ z j ∂μ) ∂μ)
        - κ^(-2:ℤ)*S i j| ≤ c2*κ^(-4:ℤ)) →
      (∀ i j k, |∫ w, (Δ w i - ∫ z, Δ z i ∂μ)*(Δ w j - ∫ z, Δ z j ∂μ)*
        (Δ w k - ∫ z, Δ z k ∂μ) ∂μ| ≤ c3*κ^(-4:ℤ)) →
      D 1 / 2 ≤ ∫ w, D (1+Δ w) ∂μ ∧
      |(∫ w, N (1+Δ w) ∂μ)/(∫ w, D (1+Δ w) ∂μ) - N 1 / D 1 -
        κ^(-2:ℤ)*eulerCoefficient N D m S| ≤ C * κ^(-4:ℤ) := by
  intro N D
  obtain ⟨hD0,δ,hδ,hle,hfloor⟩ := nominal_floor hg hT
  obtain ⟨M,hM,hTaylor⟩ := receiver_taylor g T Φ hm hb
  let tail (f : R → ℝ) := jetBill (f 1) (grad f) (hessian f) (cubic f) * Real.sqrt (1+C8)
  have htail (f : R → ℝ) : 0 ≤ tail f := by unfold tail jetBill; positivity
  let K := max 1 (3*C8/δ^8)
  let mb (i : Row) := |m i| + c1
  let sb (i j : Row) := |S i j| + c2
  let B (f : R → ℝ) :=
    (M/24 + tail f / δ^4) * Real.sqrt C8 + (∑ i, |grad f i| * c1) +
    (1/2:ℝ) * (∑ i, ∑ j, |hessian f i j| * (c2 + mb i * mb j)) +
    (1/6:ℝ) * (∑ i, ∑ j, ∑ k, |cubic f i j k| *
      (c3 + mb i * sb j k + mb j * sb i k + mb k * sb i j + mb i * mb j * mb k))
  let L (f : R → ℝ) := firstEulerOp m S (grad f) (hessian f)
  let C := (2 / D 1 ^ 3) * (D 1 * (B N * D 1 + |N 1| * B D) +
    |L N * D 1 - N 1 * L D| * (|L D| + B D))
  refine ⟨K, C, ?_⟩
  intro κ hκ μ hprob Δ hx hi h8 hmean hcov hk3
  have hk : 1 ≤ κ := (le_max_left _ _).trans hκ
  have hp : 0 < κ := zero_lt_one.trans_le hk
  have hpower : κ ≤ κ^8 := by simpa using pow_le_pow_right₀ hk (show 1 ≤ 8 by decide)
  have hsmall : (C8 / δ^8)*κ^(-8:ℤ) ≤ 1/3 := by
    have H := ((le_max_right _ _).trans hκ).trans hpower
    rw [zpow_neg, ← div_eq_mul_inv]
    apply (div_le_iff₀ (pow_pos hp 8)).mpr
    linarith [show 3*C8/δ^8=3*(C8/δ^8) by ring]
  have h8' : (∫ w, radius (Δ w)^8 ∂μ) ≤ C8 := by
    exact h8.trans (mul_le_of_le_one_right hC (zpow_le_one_of_nonpos₀ hk (by decide)))
  have hx' (i : Row) : Measurable (fun w => Δ w i) := (measurable_pi_apply i).comp hx
  have hr : Measurable (fun w => (1:R)+Δ w) := measurable_const.add hx
  obtain ⟨hn,hd,hpair⟩ := measured_receiver g T Φ hm hb
  obtain ⟨hNi,hDi,_⟩ := source_integrals μ _ hr g T Φ hm hb
  obtain ⟨h4,hmon⟩ := packet_moment_integrability μ Δ hx' hi
  have h1 (i : Row) := hmon 1 (by decide) ![i]
  have h2 (i j : Row) := hmon 2 (by decide) ![i,j]
  have h3 (i j k : Row) := hmon 3 (by decide) ![i,j,k]
  have err (f : R → ℝ) (hf : Measurable f) (hu : ∀ r, |f r| ≤ 1) :=
    original_taylor_tail μ (fun w => f (1+Δ w)) Δ (f 1) (grad f) (hessian f) (cubic f)
      (hf.comp hr) (fun w => hu _) hx' hC hi h8'
  have eN := err N hn fun r => (hpair r).1.trans (hpair r).2.2
  have eD := err D hd fun r => (abs_of_nonneg (hpair r).2.1).trans_le (hpair r).2.2
  have H := jt_eow_normalized_observable_first_euler_return μ
    (fun w => N (1+Δ w)) (fun w => D (1+Δ w)) Δ (fun w => radius (Δ w))
    (N 1) (D 1) (grad N) (grad D) (hessian N) (hessian D) (cubic N) (cubic D) m S
    (D 1) κ 1 δ M M (tail N) (tail D) C8 c1 c2 c3 hD0 le_rfl zero_lt_one hk hδ
    hM hM (htail N) (htail D) hC hc1 hc2 hc3 (fun w => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.measurable_sum _ fun i _ => (hx' i).abs) hi h4 hNi hDi (fun w => (hpair _).2.1)
    (fun i => by simpa [Fin.prod_univ_succ] using h1 i)
    (fun i j => by simpa [Fin.prod_univ_succ] using h2 i j)
    (fun i j k => by simpa [Fin.prod_univ_succ,mul_assoc] using h3 i j k)
    eN.1 eD.1 (fun w hw => hTaylor N (by simp [N]) _ (hw.trans hle))
    (fun w hw => hTaylor D (by simp [D]) _ (hw.trans hle))
    (fun w hw => hfloor _ hw) eN.2 eD.2 h8 hsmall hmean hcov hk3
  refine ⟨H.1, ?_⟩
  simpa only [C, B, L, mb, sb, eulerCoefficient, one_zpow, mul_one] using H.2.2

#print axioms physical_euler_return
#print axioms jet_derivative
#print axioms fourth_uniform
#print axioms first_jet
#print axioms second_jet
#print axioms third_jet
#print axioms receiver_taylor

end SixBirdsBH.Replica.Gravitational.EulerRayJets
