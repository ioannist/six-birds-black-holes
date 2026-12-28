import SixBirdsBH.Replica.Gravitational.HardRecordRegular
import SixBirdsBH.Replica.Gravitational.BohrKernelAndMomentReturn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardRecord
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open SoftClock BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi : ℝ} {D : ℕ}

/-- Same selected wall, clipped matrix and frequencies. The test and
tick count may change with D under the displayed common bounds. -/
theorem recorded (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) {Φ g Ω T F : ℝ}
    (hΦ : 0 < Φ) (hg : 0 < g) (hΩ : 0 < Ω) (hT : 0 < T) (hF : 0 ≤ F) (hβ : 0 ≤ β)
    {J : Band} (hm : Admitted h (1/(2*Φ*l^2)) J)
    (r e : ∀ D, ListOf D) (W : ∀ D, Matrix.unitaryGroup (Fin D) ℂ)
    (δ : ℕ → ℝ) (N : ℕ → ℕ)
    (hδ : ∀ D, 0 ≤ δ D) (hNδ : ∀ D, (N D : ℝ) * δ D ≤ T)
    (f : ∀ D, (Fin (N D) → Option ℝ) → ℝ)
    (hf : ∀ D x, |f D x| ≤ F) :
    let E (D) (w : Sample) := energy l a (1/(2*Φ*l^2)) (readRaw D w)
    let O (D) := physical h ha (r D) (e D) (W D)
    let π (D) (w : Sample) := gibbs β (E D w) J
    Tendsto (fun D => ENNReal.toReal
      (∫⁻ w, ENNReal.ofReal
        |bohrQuantumRecordExpectation (E D w) (O D w) g Ω (δ D) (π D w) (N D) (f D) -
         bohrPathRecordExpectation (E D w) (O D w) g Ω (δ D) (π D w) (N D) (f D)| ∂law h ha D))
      atTop (𝓝 0) := by
  intro E O π
  let C := 1/(2*Φ*l^2)
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨z,K,hz,hK,hl⟩ := good_law bey h ha hc hβ hm
  let S := accepted h ha C β z K J
  let p (D : ℕ) := (law h ha D).real (S D)ᶜ
  have hp (D : ℕ) : (law h ha D) (S D)ᶜ ≤ ENNReal.ofReal (p D) := by
    rw [show p D = ((law h ha D) (S D)ᶜ).toReal from rfl,ENNReal.ofReal_toReal
      (measure_ne_top (law h ha D) _)]
  let bad (D) (w : Sample) := endpoints l a (readRaw D w)
  exact bohr_growing_source_clipping_record_tendsto_zero
    (W := fun _ => Sample) (law h ha) E O bad π S p
    hg hΩ hT hz hK (show (1/12:ℝ) < 1 by norm_num) (sq_nonneg _) hF
    (fun _ => (measurableSet_toMeasurable _ _).compl) hp hl
    (fun _ _ hw => (kept hw).1.1) (fun _ _ hw => (kept hw).1.2)
    (fun _ _ => (normalized _ _ _).1) (fun _ hd _ => (normalized _ _ _).2 hd)
    (fun _ _ hw => (kept hw).2.2)
    (fun D => (joint_price h ha (r D) (e D) (W D)).1)
    (fun D => (joint_price h ha (r D) (e D) (W D)).2)
    δ N hδ hNδ f hf

#print axioms recorded
end SixBirdsBH.Replica.Gravitational.HardRecord
