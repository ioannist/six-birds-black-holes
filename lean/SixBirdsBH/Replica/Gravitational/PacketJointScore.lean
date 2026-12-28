import SixBirdsBH.Replica.Gravitational.PacketHistory
import SixBirdsBH.Replica.Gravitational.CanonicalPacketMoments

/-! The formed experiment under the product prior **before** selection.
The two time slices, cut indicators and normalizer share the spectrum and
the very same B,C draw. -/
noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Replica.Gravitational.PacketCircuit
open SixBirdsQGGR Evaporation EulerGaussianReceiver
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1500000

open Set MeasureTheory CanonicalFormationBall CanonicalPacketFrame EulerRayJets
open JtDysonAndEnsembleReturn CanonicalPacketMoments
local instance : MeasurableSpace Physical := borel _
local instance : BorelSpace Physical := ⟨rfl⟩
local instance : IsProbabilityMeasure (vecGaussian (Rows × Cols)) := isProbabilityMeasure_vecGaussian _

theorem zero_row {r : R} {g : ℝ} (hg : 0 < g) (T : ℝ) (i : Rows) (hi : r i = 0) :
    (formation (J:=Rows) (K:=Fin 2) r g T) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  let M : CMatrix Rows Rows := fun a b => weighted r x a (.inl b)
  have ht : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro v hv
    have hu := hx.1 (WithLp.toLp 2 v)
    change Real.sqrt g * ‖WithLp.toLp 2 v‖ ≤ ‖WithLp.toLp 2 (M *ᵥ v)‖ at hu
    rw [hv, WithLp.toLp_zero, norm_zero] at hu
    have hz : WithLp.toLp 2 v = 0 :=
      norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hu (Real.sqrt_pos.mpr hg))
    exact congrArg WithLp.ofLp hz
  obtain ⟨v,hv⟩ := LinearMap.injective_iff_surjective.mp ht (fun _ => 1)
  have h := congrFun hv i
  simp [Matrix.mulVec, dotProduct, M, weighted, hi] at h

theorem absent_row {r : R} {g : ℝ} (hg : 0 < g) (T : ℝ) (i : Rows) (hi : r i = 0)
    (p : Program) : numerator g T p.score r = 0 ∧ denominator g T r = 0 := by
  simp [numerator, denominator, cutProbability, zero_row hg T i hi]

abbrev Prior := Spectrum × Draw

def issued (κ : ℝ) (z : Prior) : Physical := weighted (weights κ z.1) z.2

def accepts (κ g T : ℝ) : Set Prior := {z | z.2 ∈ formation (weights κ z.1) g T}

def law (μ : Measure Spectrum) : Measure Prior := μ.prod (vecGaussian (Rows × Cols))

theorem common_measurable (κ g T : ℝ) :
    Measurable (issued κ) ∧ MeasurableSet (accepts κ g T) := by
  let r : Spectrum → R := weights κ
  have hr : Measurable r := measurable_pi_lambda _ (weights_measurable κ)
  have hc : Continuous (fun z : R × Draw => (weighted z.1 z.2 : Physical)) := by
    apply continuous_matrix
    intro i j
    exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
      ((continuous_apply i).comp continuous_fst))).mul
        ((PiLp.continuous_apply 2 _ (i,j)).comp continuous_snd)
  have hu : Measurable (fun z : Prior => (r z.1,z.2)) :=
    (hr.comp measurable_fst).prodMk measurable_snd
  exact ⟨hc.measurable.comp hu,hu ((formation_closed g T).measurableSet)⟩

theorem joint_integral (μ : Measure Spectrum) [IsProbabilityMeasure μ] (κ g T : ℝ)
    (f : Physical → ℝ) (hm : Measurable f) (hb : ∀ X, |f X| ≤ 1) :
    (∫ z in accepts κ g T, f (issued κ z) ∂law μ) =
      ∫ w, numerator g T f (weights κ w) ∂μ := by
  obtain ⟨hi,ha⟩ := common_measurable κ g T
  have ht : Integrable (fun z => f (issued κ z)) (μ.prod (vecGaussian (Rows × Cols))) :=
    Integrable.of_bound (hm.comp hi).aestronglyMeasurable 1
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hb (issued κ z))
  rw [← integral_indicator ha,law,integral_prod _ (ht.indicator ha)]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  have hw : MeasurableSet (formation (J:=Rows) (K:=Fin 2) (weights κ w) g T) :=
    measurable_prodMk_left (x:=w) ha
  exact integral_indicator hw (f:=fun x : Draw => f (weighted (weights κ w) x))

theorem joint_mass (μ : Measure Spectrum) [IsProbabilityMeasure μ] (κ g T : ℝ) :
    (law μ).real (accepts κ g T) = ∫ w, denominator g T (weights κ w) ∂μ := by
  simpa [numerator, denominator, cutProbability, setIntegral_const, Measure.real] using
    (joint_integral μ κ g T (fun _ => 1) measurable_const (fun _ => by simp))

theorem score_bound (p : Program) : Measurable p.score ∧ ∀ X, |p.score X| ≤ 1 :=
  ⟨p.complete_score.1.measurable, fun X =>
    (abs_of_pos (p.complete_score.2 X).1).trans_le (p.complete_score.2 X).2⟩

/-- No score premise. Both numerator and mass here are actual integrals
under the *same* full prior with the cut in place. The remaining estimate
hypotheses concern just the unconditioned packet statistics. -/
theorem two_cut_euler {g T ρ : ℝ}
    (hg : 0 < g) (hT : 20*g < T) (hρ : 0 < ρ) (p : Program)
    (m : R) (S : Row → Row → ℝ)
    (B U c1 c2 c3 : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    let N := numerator g T p.score
    let D := denominator g T
    ∃ K C : ℝ, ∀ κ ≥ K, ∀ (μ : Measure Spectrum) [IsProbabilityMeasure μ],
      let r (w : Spectrum) := weights (N := 8) κ w
      let Δ (w : Spectrum) := r w-1
      (∀ i, |κ*((∫ w, r w i ∂μ)-1)| ≤ U) →
      (∀ i, ∀ s ∈ ({-1,1} : Set ℝ),
        Integrable (fun w => Real.exp (s*ρ*κ*(r w i-∫ v, r v i ∂μ))) μ) →
      (∀ i, ∀ s ∈ ({-1,1} : Set ℝ),
        (∫ w, Real.exp (s*ρ*κ*(r w i-∫ v, r v i ∂μ)) ∂μ) ≤ Real.exp B) →
      (∀ i, |(∫ w, Δ w i ∂μ) - κ^(-2:ℤ)*m i| ≤ c1*κ^(-4:ℤ)) →
      (∀ i j, |(∫ w, (Δ w i - ∫ z, Δ z i ∂μ)*(Δ w j - ∫ z, Δ z j ∂μ) ∂μ)
        - κ^(-2:ℤ)*S i j| ≤ c2*κ^(-4:ℤ)) →
      (∀ i j k, |∫ w, (Δ w i - ∫ z, Δ z i ∂μ)*(Δ w j - ∫ z, Δ z j ∂μ)*
        (Δ w k - ∫ z, Δ z k ∂μ) ∂μ| ≤ c3*κ^(-4:ℤ)) →
      0 < D 1 ∧ D 1 / 2 ≤ (law μ).real (accepts κ g T) ∧
      |(∫ z in accepts κ g T, p.score (issued κ z) ∂law μ)/(law μ).real (accepts κ g T) - N 1 / D 1 -
        κ^(-2:ℤ)*eulerCoefficient N D m S| ≤ C * κ^(-4:ℤ) := by
  intro N D
  obtain ⟨hm,hb⟩ := score_bound p
  obtain ⟨K,C,ret⟩ := canonical_euler_from_packet_laplace hg hT hρ p.score hm hb
    m S B U c1 c2 c3 hc1 hc2 hc3
  obtain ⟨d,hpos,hfloor,_⟩ := uniform_taylor_ball_floor hg hT
  refine ⟨K,C,?_⟩
  intro κ hκ μ _ r Δ hMean hInt hMgf h1 h2 h3
  rw [joint_integral μ κ g T p.score hm hb,joint_mass]
  exact ⟨hpos.trans_le hfloor, ret κ hκ μ hMean hInt hMgf h1 h2 h3⟩

#print axioms two_cut_euler

#print axioms zero_row
#print axioms absent_row
#print axioms common_measurable
#print axioms joint_integral
#print axioms joint_mass
#print axioms score_bound

end SixBirdsBH.Replica.Gravitational.PacketCircuit
