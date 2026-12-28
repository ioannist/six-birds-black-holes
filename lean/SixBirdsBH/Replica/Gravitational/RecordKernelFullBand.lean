import SixBirdsBH.Replica.Gravitational.RecordKernelEdits

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.RecordKernel
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open scoped ComplexOrder MatrixOrder
variable {W I : Type*} [MeasurableSpace W] [Fintype I] [DecidableEq I]
variable {n : ℕ}

open SoftClock TwinRecord HardRecord BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ g Ω δ q T F : ℝ} {D : ℕ}

local instance : MeasurableSpace (Coupling D) := borel _
local instance : BorelSpace (Coupling D) := ⟨rfl⟩

open BohrBeyEquilibrium BohrSpectralQuantiles

def cap (C Φ : ℝ) := 2*C + 2*(1/(4*Φ))

theorem image_bounds {r x : ℝ} (hr : 0 < r) (hc : 0 ≤ C) (hx : x ∈ Icc (-r) r) :
    C * (1 - x/r) ∈ Icc 0 (2*C) := by
  have hh : -1 ≤ x/r := (le_div_iff₀ hr).mpr (by simpa using hx.1)
  have hl := div_le_one_of_le₀ hx.2 hr.le
  exact ⟨mul_nonneg hc (sub_nonneg.mpr hl), by nlinarith⟩

theorem full_measure (h : 0 < l) (hc : 0 < C) (hΦ : 0 < Φ) :
    (bohrEquilibriumEnergyLaw h C : Measure ℝ) (Icc 0 (cap C Φ)) = 1 := by
  let f (x : ℝ) := C * (1-x/bohrRawRadius l)
  have hf : Measurable f := by unfold f; fun_prop
  change Measure.map f (qLaw h : Measure ℝ) _ = 1
  rw [Measure.map_apply hf measurableSet_Icc]
  have ha : ∀ᵐ x ∂(qLaw h : Measure ℝ), x ∈ Icc (-bohrRawRadius l) (bohrRawRadius l) := by
    change ∀ᵐ x ∂volume.withDensity (fun x => ENNReal.ofReal (bohrRawQDensity l x)), _
    rw [ae_withDensity_iff ((density_cont h).measurable.ennreal_ofReal)]
    exact .of_forall fun x hn => abs_le.mp (le_of_not_gt fun hx =>
      hn (by rw [(bohr_raw_q_density_support h).2 hx.le,ENNReal.ofReal_zero]))
  have he : f ⁻¹' Icc 0 (cap C Φ) =ᵐ[(qLaw h : Measure ℝ)] univ := by
    filter_upwards [ha] with x hx
    apply propext
    have hu := image_bounds (radius_pos h) hc.le hx
    exact iff_of_true ⟨hu.1,hu.2.trans (le_add_of_nonneg_right (by positivity))⟩ (mem_univ x)
  rw [measure_congr he,measure_univ]

theorem whole (β : ℝ) (E : ListOf D) (u : ℝ) (hE : ∀ i, E i ∈ Icc 0 u) :
    thermal β 0 u E = gibbs β E none := by
  have hs : stub β 0 u E = wt β E := by
    ext i
    exact if_pos (hE i)
  ext i
  simp [thermal, massAt,hs,gibbs,BohrSourcePriors.population,filled,slots]

theorem full_source (h : 0 < l) (hC : 0 < C) (a : ℝ) (t : ListOf D) (hΦ : 0 < Φ)
    {ξ : ℝ} (hξ : ξ ∈ Icc 1 2) :
    let E := energy l a C t
    (∀ i, E i ∈ Icc 0 (cap C Φ)) ∧ (∀ i, darkBohrEnergy E i ∈ Icc 0 (cap C Φ)) ∧
    ∀ i, plusBohrEnergy E Φ ξ i ∈ Icc 0 (cap C Φ) := by
  intro E
  have hr := radius_pos h
  have hu (i : Fin D) : E i ∈ Icc 0 (2*C) :=
    image_bounds hr hC.le ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
  have he (i : Fin D) : E i ∈ Icc 0 (cap C Φ) :=
    ⟨(hu i).1,(hu i).2.trans (le_add_of_nonneg_right (by positivity))⟩
  have hz : (0:ℝ) ∈ Icc 0 (cap C Φ) := ⟨le_rfl,by unfold cap; positivity⟩
  refine ⟨he,fun i => ?_,fun i => ?_⟩
  · unfold darkBohrEnergy
    split <;> first | exact hz | exact he i
  · have hd := Nat.zero_lt_of_lt i.isLt
    have hs := plus_bohr_energy_bounds hd E hΦ hξ (by positivity) hu
    by_cases hi : i.val = 0
    · rw [show i = ⟨0,hd⟩ from Fin.ext hi,hs.1]
      exact hz
    · have h₁ : (1:ℝ) ≤ D := by exact_mod_cast hd
      have hb : plusBohrEpsilon D ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h₁)
      exact ⟨le_trans (by unfold plusBohrEpsilon; positivity) (hs.2 i hi).1,
        (hs.2 i hi).2.trans (add_le_add_right
          (mul_le_of_le_one_right (by positivity) hb) _)⟩


def fullError (q Φ g Ω β δ : ℝ) (f : (Fin n → Option ℝ) → ℝ) (x : Frame D) :=
  let v (E : ListOf D) (B : Coupling D) := bohrQuantumRecordExpectation E
    (selectedBohrCoupling q B) g Ω δ (gibbs β E none) n f
  |v (darkBohrEnergy x.E) (darkBohrCoupling x.B) - v x.E x.B| +
  |v (plusBohrEnergy x.E Φ x.ξ) (plusBohrCoupling x.B) - v x.E x.B|

theorem full_mean (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (hC : 0 < C)
    (hΦ : 0 < Φ) (g : ℝ) (hΩ : 0 < Ω) (hβ : 0 ≤ β) (t : Tests) (R : ∀ d, Reference d) :
    let loss (d : ℕ) (w : Sample × ℝ) :=
      fullError (canonicalHeatQ l) Φ g Ω β (t.δ d) (t.f d) (trial h ha C (R d) w)
    (∀ d, Integrable (loss d) (MeasureSpaceOf h ha d)) ∧
    Tendsto (fun d => ∫ w, loss d w ∂MeasureSpaceOf h ha d) atTop (𝓝 0) := by
  intro loss
  have hm := thermal_mean bey h ha hC hΦ g hΩ hβ
    (show 0 < (bohrEquilibriumEnergyLaw h C : Measure ℝ) (Icc 0 (cap C Φ)) by
      rw [full_measure h hC hΦ]; exact zero_lt_one) t R
  let e (d : ℕ) (w : Sample × ℝ) :=
    error (canonicalHeatQ l) Φ g Ω β 0 (cap C Φ) (t.δ d) (t.f d) (trial h ha C (R d) w)
  have he (d : ℕ) : e d =ᵐ[MeasureSpaceOf h ha d] loss d := by
    have hu : ∀ᵐ ξ ∂plusBohrSplitMeasure, ξ ∈ Icc (1:ℝ) 2 := ae_restrict_mem measurableSet_Icc
    have hp := measurePreserving_snd (μ := law h ha d) (ν := plusBohrSplitMeasure)
    filter_upwards [hp.quasiMeasurePreserving.ae hu] with w hw
    have hx := full_source h hC a (readRaw d w.1) hΦ hw
    simp only [e,loss,error,views,fullError,trial,build,whole β _ _ hx.1,
      whole β _ _ hx.2.1,whole β _ _ hx.2.2]
  exact ⟨fun d => (hm.1 d).congr (he d), hm.2.congr' (.of_forall fun d =>
    integral_congr_ae (he d))⟩

#print axioms full_mean
#print axioms full_measure
#print axioms whole
#print axioms full_source
end SixBirdsBH.Replica.Gravitational.RecordKernel
