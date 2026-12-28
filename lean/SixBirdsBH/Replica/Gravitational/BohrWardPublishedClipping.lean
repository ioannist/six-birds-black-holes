import SixBirdsBH.Replica.Gravitational.BohrWardClippingReturn
import SixBirdsBH.Replica.Gravitational.BohrWienerProcess

/-! Application of the accepted random-matrix inputs to the original Ward
wall, using one constructed standard Brownian process for both the edge
law and the pathwise lower-tail comparison. -/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational
open SixBirdsQGGR Matrix
open Filter MeasureTheory Real Set BohrThermalEmissionContinuumReturn BohrRrvComparison
open SixBirdsBH.Recovery SixBirdsBH.Evaporation SixBirdsBH.Decoding LogicalEmission
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The literal hard-wall edge law on the constructed Wiener space. -/
theorem native_ward_edge_from_published_laws
    (bey : BohrBeyEdgeComparison.BeyTheorem21)
    (rigidity : BohrBeyRigidity.BeyTheorem24) (rrv : RrvTheorem11)
    {lam : ℝ} (hlam : 0 < lam)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let P (n : ℕ) : ProbabilityMeasure (Fin (D n) → ℝ) :=
      ⟨bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b,
        (bohr_soft_actual_raw_spacing_normalized (hD n) (Real.exp_pos _)
          (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))).1⟩
    ∃ (L : ℕ → DyadicNoise → ℝ) (hL : ∀ j, Measurable (L j)),
      (∀ᵐ ω ∂dyadicWienerMeasure,
        AirySpectrum 2 (fun t => dyadicWienerPath t ω) (fun j => L j ω)) ∧
      Tendsto (fun n => (P n).map (f := bohrRawSecondEdge lam (Real.pi^(2/3:ℝ)) (hD n))
        (Measurable.aemeasurable (show Measurable (bohrRawSecondEdge lam _ (hD n)) from
          measurable_const.mul (measurable_const.sub (measurable_pi_apply _)))))
          atTop (𝓝 (ProbabilityMeasure.map
            ⟨dyadicWienerMeasure, inferInstance⟩ (hL 1).aemeasurable)) :=
  rrv_original_wall_limit bey rigidity rrv
    ⟨dyadicWienerMeasure, inferInstance⟩ dyadicWienerPath dyadicWienerPath_standard
    hlam D hD hDlim

theorem native_ward_clipping_from_published_laws
    {lam b₀ C_en : ℝ} (hlam : 0 < lam) (hb₀ : 0 < b₀) (hC_en : 0 ≤ C_en)
    (D : ℕ → ℕ) (hD : ∀ n, 2 ≤ D n) (hDlim : Tendsto D atTop atTop)
    (bey : BohrBeyEdgeComparison.BeyTheorem21)
    (rigidity : BohrBeyRigidity.BeyTheorem24)
    (rrv : RrvTheorem11) (variational : RrvSecondVariational)
    (O : ∀ n, (Fin (D n) → ℝ) → Matrix (Fin (D n)) (Fin (D n)) ℂ)
    (g Ω δ : ℝ) (hδ : 0 ≤ δ)
    (clock : ∀ n, (Fin (D n) → ℝ) → ℕ)
    {K : ∀ n, (Fin (D n) → ℝ) → Type*} [∀ n s, Fintype (K n s)]
    (decoder : ∀ n s,
      let q := canonicalHeatQ lam
      let b := bohrRawWallScale q * bohrRawWallFactor q
      KrausFamily (BohrRadiation
        (hardBohrEnergy (bohrRawRadius lam) C_en
          (hardBohrLatentSpectrum (bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b)
            id (bohrRawRadius lam) (bohrAnnularModeAmplitude lam b₀)
            (bohrWardModeClipPrice lam) (bohrWardMode lam) s))
        (clock n s)) Qubit (K n s)) :
    let q := canonicalHeatQ lam
    let b := bohrRawWallScale q * bohrRawWallFactor q
    let μwall (n : ℕ) : Measure (Fin (D n) → ℝ) :=
      bohrRawSpectrumLaw (D n) (bohrRawPotential q) (-b) b
    let y (n : ℕ) :=
      hardBohrLatentSpectrum (μwall n) id (bohrRawRadius lam)
        (bohrAnnularModeAmplitude lam b₀) (bohrWardModeClipPrice lam) (bohrWardMode lam)
    let F (n : ℕ) (s : Fin (D n) → ℝ) :=
      bohrDiaryFidelity (hardBohrEnergy (bohrRawRadius lam) C_en (y n s)) (O n s) g Ω hδ
        (bohrTopDiary (hD n)) (clock n s) (decoder n s)
    (∀ n, AEStronglyMeasurable (F n) (μwall n)) →
    ENNReal.ofReal (Real.exp (-430) / 9) ≤ atTop.liminf (fun n =>
      μwall n {s | 2 ≤ Fintype.card {i // hardBohrEnergy (bohrRawRadius lam) C_en (y n s) i = 0}}) ∧
    atTop.limsup (fun n => ∫ s, F n s ∂(μwall n)) ≤ 1 - Real.exp (-430) / 12 :=
  native_ward_clipping_from_rrv hlam hb₀ hC_en D hD hDlim bey rigidity rrv variational
    ⟨dyadicWienerMeasure, inferInstance⟩ dyadicWienerPath dyadicWienerPath_standard
    O g Ω δ hδ clock decoder

#print axioms native_ward_edge_from_published_laws
#print axioms native_ward_clipping_from_published_laws

end SixBirdsBH.Replica.Gravitational
