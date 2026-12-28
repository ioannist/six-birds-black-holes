import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Real.Pi.Bounds

/-! A real-coordinate small-ball estimate via the volumes of consecutive
Euclidean balls. It applies to directions in a complex (m)-dimensional
space by using its real dimension (2m). -/
noncomputable section
open scoped ENNReal BigOperators InnerProductSpace
open Set MeasureTheory MeasureTheory.Measure Metric Real WithLp

namespace SixBirdsBH.Replica.Scrambling

private theorem gamma_half_step_volume (x : ℝ) (hx : 1 ≤ x) :
    Gamma (x+1) ≤ √π * √x * Gamma (x+1/2) := by
  let a := Gamma (x+1/2)
  have ha : 0 < a := Gamma_pos_of_pos (by linarith : 0 < x+1/2)
  have hg := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s:=x+1/2) (t:=(x+1/2)+1) (a:=1/2) (b:=1/2)
    (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1/2 : ℝ)*(x+1/2) + (1/2)*((x+1/2)+1) = x+1 by ring,
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,
    Gamma_add_one (by linarith : x+1/2 ≠ 0)] at hg
  change Gamma (x+1) ≤ √a * √((x+1/2)*a) at hg
  have hs := pow_le_pow_left₀ (Gamma_pos_of_pos (by linarith : 0 < x+1)).le hg 2
  rw [mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt (mul_nonneg (by linarith) ha.le)] at hs
  have hpx : x+1/2 ≤ π*x := by
    have h := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (show 0 ≤ x by linarith)
    linarith
  calc
    _ ≤ √((x+1/2)*a^2) := Real.le_sqrt_of_sq_le (by nlinarith only [hs])
    _ ≤ √(π*x*a^2) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hpx (sq_nonneg _))
    _ = _ := by
      rw [Real.sqrt_mul (mul_nonneg Real.pi_nonneg (by linarith)),Real.sqrt_mul Real.pi_nonneg,
        Real.sqrt_sq ha.le]

private abbrev CoordinateSpace (J : Type*) := EuclideanSpace ℝ (Unit ⊕ J)

private def splitCoordinates (J : Type*) [Fintype J] :
    CoordinateSpace J ≃ᵐ (ℝ × EuclideanSpace ℝ J) :=
  (MeasurableEquiv.toLp 2 ((Unit ⊕ J) → ℝ)).symm.trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Unit ⊕ J => ℝ)).trans
      ((MeasurableEquiv.funUnique Unit ℝ).prodCongr (MeasurableEquiv.toLp 2 (J → ℝ))))

private theorem splitCoordinates_preserves_volume (J : Type*) [Fintype J] :
    MeasurePreserving (splitCoordinates J) volume volume :=
  ((volume_preserving_funUnique Unit ℝ).prod (PiLp.volume_preserving_toLp J)).comp
    ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Unit ⊕ J => ℝ)).comp
      (PiLp.volume_preserving_ofLp (Unit ⊕ J)))

private theorem splitCoordinates_norm (J : Type*) [Fintype J] (v : CoordinateSpace J) :
    ‖(splitCoordinates J v).2‖ ≤ ‖v‖ := by
  have h : ‖(splitCoordinates J v).2‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fintype.sum_sum_type]
    simp only [Fintype.sum_unique]
    have hcoord (i : J) : (splitCoordinates J v).2 i = v (.inr i) := rfl
    simp_rw [hcoord]
    exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [norm_nonneg v,norm_nonneg (splitCoordinates J v).2]

private theorem coordinate_slab (J : Type*) [Fintype J] (t : ℝ) (ht : 0 ≤ t) :
    (volume : Measure (CoordinateSpace J)).real {v ∈ ball 0 1 | |v (.inl ())| ≤ t} ≤
      2*t*(volume : Measure (EuclideanSpace ℝ J)).real (ball 0 1) := by
  let e := splitCoordinates J
  let B : Set (ℝ × EuclideanSpace ℝ J) := Icc (-t) t ×ˢ ball 0 1
  have hB : MeasurableSet B := measurableSet_Icc.prod measurableSet_ball
  have he := splitCoordinates_preserves_volume J
  have hsub : {v ∈ ball (0 : CoordinateSpace J) 1 | |v (.inl ())| ≤ t} ⊆ e ⁻¹' B := by
    intro v hv
    have hb : ‖v‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right] using hv.1
    change (e v).1 ∈ Icc (-t) t ∧ (e v).2 ∈ ball 0 1
    refine ⟨abs_le.mp hv.2,?_⟩
    rw [Metric.mem_ball,dist_zero_right]
    exact (splitCoordinates_norm J v).trans_lt hb
  have hmass : (volume : Measure (ℝ × EuclideanSpace ℝ J)).real B =
      2*t*(volume : Measure (EuclideanSpace ℝ J)).real (ball 0 1) := by
    unfold B Measure.real
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ t - -t)]
    ring
  have hpre : (volume : Measure (CoordinateSpace J)) (e ⁻¹' B) ≠ ∞ := by
    rw [he.measure_preimage hB.nullMeasurableSet]
    unfold B
    rw [Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  calc
    _ ≤ (volume : Measure (CoordinateSpace J)).real (e ⁻¹' B) := measureReal_mono hsub hpre
    _ = _ := by rw [Measure.real,he.measure_preimage hB.nullMeasurableSet,← Measure.real,hmass]

private theorem unit_ball_real (J : Type*) [Fintype J] [Nonempty J] :
    (volume : Measure (EuclideanSpace ℝ J)).real (ball 0 1) =
      √π ^ Fintype.card J / Gamma ((Fintype.card J : ℝ)/2+1) := by
  have hg := Gamma_pos_of_pos (show (0 : ℝ) < (Fintype.card J : ℝ)/2+1 by positivity)
  rw [Measure.real,EuclideanSpace.volume_ball]
  simp only [ENNReal.ofReal_one,one_pow,one_mul,
    ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) hg.le)]

private theorem consecutive_ball_ratio (m : ℕ) (hm : 0 < m) :
    (volume : Measure (EuclideanSpace ℝ (Fin (2*m-1)))).real (ball 0 1) ≤
      √(m:ℝ) * (volume : Measure (CoordinateSpace (Fin (2*m-1)))).real (ball 0 1) := by
  have hj : 0 < 2*m-1 := by omega
  letI : Nonempty (Fin (2*m-1)) := Fin.pos_iff_nonempty.mp hj
  rw [unit_ball_real,unit_ball_real]
  simp only [Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]
  have hcard : (1 : ℕ) + (2*m-1) = 2*m := by omega
  have hcast : ((2*m-1 : ℕ) : ℝ)/2+1 = (m:ℝ)+1/2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hcast' : ((1 + (2*m-1) : ℕ) : ℝ)/2+1 = (m:ℝ)+1 := by
    rw [hcard]
    push_cast
    ring
  rw [hcast,hcast',pow_add,pow_one,← mul_div_assoc]
  have hΓ := gamma_half_step_volume (m:ℝ) (by exact_mod_cast hm)
  apply (div_le_div_iff₀ (Gamma_pos_of_pos (by positivity)) (Gamma_pos_of_pos (by positivity))).mpr
  calc
    _ ≤ √π ^ (2*m-1) * (√π * √(m:ℝ) * Gamma ((m:ℝ)+1/2)) :=
      mul_le_mul_of_nonneg_left hΓ (pow_nonneg (Real.sqrt_nonneg _) _)
    _ = _ := by ring

/-- In a real Hilbert space of dimension twice m, the unit-ball cone with
normalized real coordinate at most t has volume ratio at most 2 t sqrt(m). -/
theorem real_direction_cone_volume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {m : ℕ} (hm : 0 < m)
    (hdim : Module.finrank ℝ E = 2*m) (u : E) (hu : ‖u‖ = 1) (t : ℝ) (ht : 0 ≤ t) :
    (volume : Measure E).real {v ∈ ball 0 1 | |inner ℝ u v| ≤ t*‖v‖} ≤
      2*t*√(m:ℝ)*(volume : Measure E).real (ball 0 1) := by
  classical
  let J := Fin (2*m-1)
  let a : Unit ⊕ J := .inl ()
  let f (j : Unit ⊕ J) : E := if j = a then u else 0
  have hO : Orthonormal ℝ (({a} : Set (Unit ⊕ J)).restrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : Unit ⊕ J) = a := i.property
    have hj : (j : Unit ⊕ J) = a := j.property
    have hij := Subtype.ext (hi.trans hj.symm)
    simp [f,hj,hij,inner_self_eq_norm_sq_to_K,hu]
  obtain ⟨b,hb⟩ := hO.exists_orthonormalBasis_extension_of_card_eq (by
    simp [hdim,J]; omega)
  have ha : b a = u := by rw [hb a rfl]; simp [f]
  let S : Set (CoordinateSpace J) := {v ∈ ball 0 1 | |v a| ≤ t}
  have hs : MeasurableSet S := by
    exact measurableSet_ball.inter (measurableSet_le ((continuous_apply a).comp
      (PiLp.continuous_ofLp 2 (fun _ : Unit ⊕ J => ℝ))).abs.measurable measurable_const)
  have hsub : {v ∈ ball (0 : E) 1 | |inner ℝ u v| ≤ t*‖v‖} ⊆ b.repr ⁻¹' S := by
    intro v hv
    have hvn : ‖v‖ < 1 := by simpa [Metric.mem_ball,dist_zero_right] using hv.1
    change b.repr v ∈ ball 0 1 ∧ |b.repr v a| ≤ t
    rw [Metric.mem_ball,dist_zero_right,LinearIsometryEquiv.norm_map,b.repr_apply_apply,ha]
    exact ⟨hvn,hv.2.trans (mul_le_of_le_one_right ht hvn.le)⟩
  have hS : (volume : Measure (CoordinateSpace J)) S ≠ ∞ :=
    ((measure_mono (show S ⊆ ball 0 1 from fun _ hv => hv.1)).trans_lt measure_ball_lt_top).ne
  have hpre : (volume : Measure E) (b.repr ⁻¹' S) ≠ ∞ := by
    rw [b.measurePreserving_repr.measure_preimage hs.nullMeasurableSet]
    exact hS
  have hball : (volume : Measure (CoordinateSpace J)).real (ball 0 1) =
      (volume : Measure E).real (ball 0 1) := by
    rw [Measure.real,Measure.real,← b.measurePreserving_repr.measure_preimage measurableSet_ball.nullMeasurableSet]
    simp [LinearIsometryEquiv.preimage_ball]
  calc
    _ ≤ (volume : Measure E).real (b.repr ⁻¹' S) := measureReal_mono hsub hpre
    _ = (volume : Measure (CoordinateSpace J)).real S := by
      simp only [Measure.real,b.measurePreserving_repr.measure_preimage hs.nullMeasurableSet]
    _ ≤ _ := (coordinate_slab J t ht).trans (by
      have h := mul_le_mul_of_nonneg_left (consecutive_ball_ratio m hm) (by positivity : 0 ≤ 2*t)
      rw [hball] at h
      simpa only [mul_assoc] using h)

#print axioms real_direction_cone_volume

end SixBirdsBH.Replica.Scrambling
