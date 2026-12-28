import SixBirdsBH.Replica.Gravitational.FrozenCentering

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {h : 0 < l} {R : ∀ d, Reference d} {n : ℕ → ℕ} {A : Actions l E}

theorem finite_slices (u : SquareTest l) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset (SingleTest l), ∀ x : Cell l, ∃ f ∈ S, ∀ y, |u (x,y) - f y| ≤ r := by
  classical
  obtain ⟨S,_,hs,hc⟩ := finite_cover_balls_of_compact (isCompact_univ.image u.curry.continuous) hr
  refine ⟨hs.toFinset,fun x => ?_⟩
  have he := hc (mem_image_of_mem u.curry (Set.mem_univ x))
  simp only [mem_iUnion,Metric.mem_ball] at he
  obtain ⟨f,hf,hd⟩ := he
  refine ⟨f,hs.mem_toFinset.mpr hf,fun y => ?_⟩
  rw [dist_eq_norm] at hd
  exact ((u.curry x - f).norm_coe_le_norm y).trans hd.le

def rowPrice (h : 0 < l) := (2*nativeB l)^2 + ‖nativeK h‖

theorem slice_bound (h : 0 < l) (R : Reference D) (u : SquareTest l) (i : Fin D)
    (f : SingleTest l) {r : ℝ} (hr : 0 ≤ r) (hf : ∀ y, |u (Sslot h R i,y) - f y| ≤ r) :
    |bareResidual h R u i - bareResidual h R (endpoint f) i| ≤ rowPrice h * r := by
  let B := bare l R
  let x := Sslot h R i
  have ht := weight_change B B (fun j => u (x,Sslot h R j)) (fun j => f (Sslot h R j))
    i (M := ‖u‖) (fun _ => u.norm_coe_le_norm _) (fun _ => hf _)
  rw [sub_self,norm_zero,zero_mul,zero_mul,zero_add] at ht
  have hb : ‖B‖^2 ≤ (2*nativeB l)^2 := pow_le_pow_left₀ (norm_nonneg _) (matter_le l R.e R.W) _
  unfold bareResidual residual
  rw [sub_sub_sub_comm,rowPrice,add_mul]
  exact (abs_sub _ _).trans (add_le_add (ht.trans (mul_le_mul_of_nonneg_right hb hr))
    (K_change h u (endpoint f) x hr hf))

theorem net_squares {I : Type*} (S : Finset I) (f : Fin D → ℝ) (g : I → Fin D → ℝ)
    (hg : ∀ i, ∃ v ∈ S, |f i-g v i| ≤ M) :
    squaredAverage f ≤ 2 * ∑ v ∈ S, squaredAverage (g v) + 2 * M^2 := by
  choose v hv he using hg
  refine (avg_le f (fun i => g (v i) i) he).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
  unfold squaredAverage
  rw [← Finset.mul_sum, Finset.sum_comm (s := S)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun i _ =>
    Finset.single_le_sum (f := fun z => g z i ^ 2) (fun _ _ => sq_nonneg _) (hv i)

theorem Native.square (H : Native h A) (hw : SourceWords h R n A.mass) (u : SquareTest l) :
    Tendsto (fun j => squaredAverage (bareResidual h (R (n j)) u)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hc : Continuous (fun r : ℝ => 2 * (rowPrice h * r)^2) := by fun_prop
  have hl := hc.continuousWithinAt (x := 0) (s := Ioi 0)
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), 2 * (rowPrice h * r)^2 < ε/2 :=
    hl.eventually_lt_const (by simpa using half_pos hε)
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,hb⟩ := (hp.and he).exists
  obtain ⟨S,hS⟩ := finite_slices u (show 0 < r from hr)
  have hs : Tendsto (fun j => ∑ f ∈ S, squaredAverage (bareResidual h (R (n j)) (endpoint f)))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finset_sum S (fun f _ => H.column hw f))
  filter_upwards [hs.eventually_lt_const (show 0 < ε/4 by positivity)] with j hj
  rw [dist_zero_right,Real.norm_of_nonneg (by unfold squaredAverage; positivity)]
  have hu := net_squares S (bareResidual h (R (n j)) u)
    (fun f => bareResidual h (R (n j)) (endpoint f)) (M := rowPrice h * r) (fun i => by
      obtain ⟨f,hf,ht⟩ := hS (Sslot h (R (n j)) i)
      exact ⟨f,hf,slice_bound h _ _ i f (le_of_lt hr) ht⟩)
  exact hu.trans_lt (by linarith)

#print axioms finite_slices
#print axioms slice_bound
#print axioms net_squares
#print axioms Native.square
end SixBirdsBH.Replica.Gravitational.SourceLimit
