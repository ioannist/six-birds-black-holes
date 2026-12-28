import SixBirdsBH.Replica.Gravitational.SoftClockRadial

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SoftClock
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators
set_option maxHeartbeats 1500000

open Real

def kernel (b : ℝ) (F : ℝ → ℝ) (k l : ℝ) :=
  ∫ p, F p.1 * radial b p * leg (leftX p) k * leg (rightX b p) l ∂cells b

theorem kernel_meas {X : Type*} [MeasurableSpace X] {b k l : X → ℝ} {F : X → ℝ → ℝ}
    (hb : Measurable b) (hk : Measurable k) (hl : Measurable l)
    (hf : Measurable (fun z : X × ℝ => F z.1 z.2)) :
    Measurable (fun x => kernel (b x) (F x) (k x) (l x)) := by
  let G (x : X) (p : Cell) :=
    F x p.1 * radial (b x) p * leg (leftX p) (k x) * leg (rightX (b x) p) (l x)
  have he (x : X) : kernel (b x) (F x) (k x) (l x) =
      ∫ p : Cell, (Ioo 0 (b x) ×ˢ (univ : Set (ℝ × ℝ))).indicator
        (G x) p ∂(volume.prod (plus.prod plus)) := by
    rw [kernel,cells,Measure.restrict_prod_eq_prod_univ,integral_indicator
      (measurableSet_Ioo.prod MeasurableSet.univ)]
  simp_rw [he]
  let S := {z : X × Cell | z.2.1 ∈ Ioo 0 (b z.1)}
  have hs : MeasurableSet S := (measurableSet_lt measurable_const
      (measurable_fst.comp measurable_snd)).inter
        (measurableSet_lt (measurable_fst.comp measurable_snd) (hb.comp measurable_fst))
  have hg : Measurable (fun z : X × Cell => G z.1 z.2) := by
    have hh : Measurable (fun z : X × Cell => F z.1 z.2.1) :=
      hf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have hr : Measurable (fun z : X × Cell => radial (b z.1) z.2) := by
      unfold radial cotan
      fun_prop
    have ha : Measurable (fun z : X × Cell => leftX z.2) := by unfold leftX; fun_prop
    have hd : Measurable (fun z : X × Cell => rightX (b z.1) z.2) := by
      unfold rightX; fun_prop
    exact ((hh.mul hr).mul (leg_meas.comp (ha.prodMk (hk.comp measurable_fst)))).mul
      (leg_meas.comp (hd.prodMk (hl.comp measurable_fst)))
  have ht : Measurable fun z : X × Cell =>
      (Ioo 0 (b z.1) ×ˢ (univ : Set (ℝ × ℝ))).indicator (G z.1) z.2 := by
    have ee : (fun z : X × Cell =>
      (Ioo 0 (b z.1) ×ˢ (univ : Set (ℝ × ℝ))).indicator (G z.1) z.2) =
        S.indicator (fun z => G z.1 z.2) := by
      funext z
      simp only [indicator,mem_prod,mem_univ,and_true,S,mem_setOf_eq]
    rw [ee]
    exact hg.indicator hs
  exact ht.stronglyMeasurable.integral_prod_right.measurable

theorem kernel_le {b C : ℝ} (hb : 0 ≤ b) {F : ℝ → ℝ}
    (hf : ∀ d ∈ Ioo 0 b, |F d| ≤ C) (k l : ℝ) :
    |kernel b F k l| ≤ C * b := by
  obtain ⟨hi,he⟩ := major_int b
  rw [max_eq_left hb] at he
  rw [← norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul C) ?_).trans_eq ?_
  · filter_upwards [legal b] with p hp
    obtain ⟨hx,hy,hr⟩ := price_cell hp
    have : 0 < radial b p := exp_pos _
    simp only [norm_eq_abs,abs_mul, abs_of_pos (show 0 < radial b p from exp_pos _)]
    refine (mul_le_of_le_one_right (by positivity) (leg_bound hy l)).trans ?_
    refine (mul_le_of_le_one_right (by positivity) (leg_bound hx k)).trans ?_
    exact mul_le_mul (hf _ hp.1) hr (exp_pos _).le ((abs_nonneg _).trans (hf _ hp.1))
  · rw [integral_const_mul,he]

#print axioms kernel_meas
#print axioms kernel_le
end SixBirdsBH.Replica.Gravitational.SoftClock
