import SixBirdsBH.Replica.Gravitational.ThermalOrdinaryTail

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalOrdinary
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
open ThermalMark ThermalWindow
variable {x y u h s a b d φ κ β C R q : ℝ}
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι : Type*} {l : Filter ι} {m S : ι → ℝ} {ν : ℝ}

theorem real_pos (hk : 0 < κ) (hb : 0 < β) (hm : 1 ≤ μ) (hs : 0 ≤ s) :
    0 ≤ (strength κ β μ s).re := by
  rw [real_strength hk hb hm hs]
  apply mul_nonneg pi_pos.le
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
  exact mul_nonneg (weight_pos hν).le (gap_nonneg hk hb (one_pos.trans_le hm) _ _)

theorem thermal_coefficient [l.IsCountablyGenerated] (hk : 0 < κ) (hb : 0 < β)
    (hm : Tendsto m l atTop) (hs : Tendsto (fun j => S j/m j) l (𝓝 (4*π))) :
    Tendsto (fun j => 2 * m j^4 * (strength κ β (m j) (S j)).re) l (𝓝 (A κ β)) := by
  let f (i : ι) (ν : ℝ) := weight ν * (m i ^4 * conditional κ β (m i) (S i) ν)
  have hc : ∀ i, Continuous (f i) := by
    intro i
    exact Continuous.mul (by unfold weight;fun_prop) (continuous_const.mul (gap_cont ..))
  have he := (escaping hm hs).eventually (eventually_gt_atTop 0)
  have h₁ := hm.eventually (eventually_ge_atTop 1)
  have hh : Tendsto (fun i => ∫ ν in Set.Ioi (0:ℝ), f i ν) l
      (𝓝 (∫ ν in Set.Ioi (0:ℝ), weight ν * profile κ β ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ν => ‖weight ν‖ * price κ β)
      (Eventually.of_forall fun i => (hc i).aestronglyMeasurable) _
      (weight_int.norm.mul_const _) (Eventually.of_forall fun ν =>
        (gap_limit hk hb hm hs ν).const_mul _)
    filter_upwards [he,h₁,hs.eventually (gt_mem_nhds (show 4*π < 5*π by linarith [pi_pos]))]
      with i hi hi' hπ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ν hν
    have hu := gap_nonneg hk hb (one_pos.trans_le hi') (S i) ν
    unfold f
    rw [norm_mul,Real.norm_eq_abs (m i^4*_),
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (scale_bound hk hb hi' hi hπ.le (le_of_lt hν)) (norm_nonneg _)
  refine (hh.const_mul (2*π)).congr' ?_
  filter_upwards [he,h₁] with i hi hi'
  rw [real_strength hk hb hi' hi.le]
  simp only [f,mul_left_comm (weight _) (m i^4),integral_const_mul]
  ring

def diagProb (κ β μ s : ℝ) :=
  exp (-(candidate κ β * (2*μ^4*(strength κ β μ s).re)))

theorem half [l.IsCountablyGenerated] (hk : 0 < κ) (hb : 0 < β)
    (hm : Tendsto m l atTop) (hs : ∀ᶠ i in l, central (m i) (S i)) :
    Tendsto (fun i => diagProb κ β (m i) (S i)) l (𝓝 (1/2)) := by
  have he := ((thermal_coefficient hk hb hm (converges hm hs)).const_mul (candidate κ β)).neg.rexp
  rw [candidate,div_mul_cancel₀ _ (A_pos hk hb).ne',exp_neg,exp_log (by norm_num),←one_div] at he
  exact he

theorem around_countable {E : Type} (P : ℝ → E → Prop) (Q : ℝ → E → Prop)
    (h : ∀ {l : Filter (ℝ × E)} {m : ℝ × E → ℝ} {a : ℝ × E → E} [l.IsCountablyGenerated],
      Tendsto m l atTop → (∀ᶠ i in l, P (m i) (a i)) → ∀ᶠ i in l, Q (m i) (a i)) :
    ∀ᶠ μ in atTop, ∀ e, P μ e → Q μ e := by
  let k := Filter.comap (Prod.fst : ℝ × E → ℝ) atTop
  let A : Set (ℝ × E) := {i | P i.1 i.2}
  have hh : ∀ᶠ i : ℝ × E in k ⊓ Filter.principal A, Q i.1 i.2 :=
    h (a := Prod.snd) (m := Prod.fst) (tendsto_comap.mono_left inf_le_left)
      (eventually_inf_principal.mpr (Eventually.of_forall fun _ h => h))
  have hi := eventually_comap.mp (eventually_inf_principal.mp hh)
  exact hi.mono fun μ hx e => hx (μ,e) rfl


theorem diagonal (hk : 0 < κ) (hb : 0 < β) (he : 0 < ε) :
    ∀ᶠ μ : ℝ in atTop, ∀ s, central μ s → |diagProb κ β μ s - 1/2| < ε := by
  apply around_countable central
  intro l m a _ hm ha
  exact ((half hk hb hm ha).eventually (Metric.ball_mem_nhds _ he)).mono
    fun i hi => by simpa [Metric.mem_ball,Real.dist_eq] using hi

#print axioms real_pos
#print axioms thermal_coefficient
#print axioms diagProb
#print axioms half
#print axioms around_countable
#print axioms diagonal
end SixBirdsBH.Replica.Gravitational.ThermalOrdinary
