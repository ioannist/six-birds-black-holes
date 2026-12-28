import SixBirdsBH.Replica.Gravitational.PacketRelease
import SixBirdsBH.Replica.Gravitational.SourceEightPackets

/-! The two nonzero intervals, the pre-loading interval and the marked
purities under their own formed mass. The estimates on the spectral
law are displayed separately from the finite apparatus. -/
noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Replica.Gravitational.PacketCircuit
open SixBirdsQGGR Evaporation EulerGaussianReceiver
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1500000


open CanonicalFormationBall CanonicalPacketFrame EulerRayJets Matrix
open scoped Matrix.Norms.L2Operator
namespace Realized

variable {J : Type} [Fintype J] [DecidableEq J]
open MeasureTheory JtDysonAndEnsembleReturn CanonicalPacketMoments

def freeRack (w : Spectrum) := beside (idleFree w)

theorem free_herm (w : Spectrum) : (freeRack w).IsHermitian := by
  have hl : (left w).IsHermitian := by
    simp [left, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  simp [freeRack,beside,IsHermitian,conjTranspose_kronecker,idleFree,
    fromBlocks_conjTranspose,hl.eq]

theorem fresh_free (w : Spectrum) (t : ℝ) :
    (evolve (freeRack w) t)ᴴ * basisEncoding (fresh _) = basisEncoding (fresh _) := by
  rw [freeRack,evolve_beside,beside,actual_free]
  ext ⟨i,b⟩ d
  rw [mul_basisEncoding]
  cases i <;> simp [Matrix.conjTranspose_apply,fresh,basisEncoding,Matrix.one_apply,
    mul_ite,← ite_and,and_comm,eq_comm]

def Installed (B κ : ℝ) (p : Program) (δ : ℝ) (z : Prior) : Prop :=
  let F := physicalFrame (N:=8) κ z.1
  let H := freeRack z.1
  ∃ A L D : CMatrix (Rack (Fin z.1.1 × Fin z.1.1)) (Rack (Fin z.1.1 × Fin z.1.1)),
    Fits H B (-δ) δ (p.load.map (startWord .diary F z.2)) A ∧
    Fits H B 0 δ (sequenceAt F z.2 p .first) L ∧
    Fits H B δ δ (sequenceAt F z.2 p .second) D ∧
    L * (A * basisEncoding (fresh (Fin z.1.1 × Fin z.1.1))) = timed κ z p δ false ∧
    D * (L * (A * basisEncoding (fresh (Fin z.1.1 × Fin z.1.1)))) = timed κ z p (2*δ) true

theorem install {B δ : ℝ} (hb : Rate B) (hd : 0 < δ) (κ : ℝ) (p : Program) (z : Prior) :
    Installed B κ p δ z := by
  unfold Installed
  intro F H
  have hh : H.IsHermitian := free_herm _
  have f := within hb hd H hh (-δ) (p.load.map (startWord .diary F z.2))
  have a := within hb hd H hh 0 (sequenceAt F z.2 p .first)
  have b := within hb hd H hh δ (sequenceAt F z.2 p .second)
  rw [neg_add_cancel,wide_product] at f
  rw [zero_add,release_product] at a
  rw [← two_mul,release_product] at b
  refine ⟨_,_,_,f,a,b,?_,?_⟩
  · rw [← Matrix.mul_assoc,splice H hh,Matrix.mul_assoc,show (evolve H (-δ))ᴴ *
        basisEncoding (fresh (Fin z.1.1 × Fin z.1.1)) = _ from fresh_free z.1 (-δ),Matrix.mul_assoc,Matrix.mul_assoc]
    simp only [H,freeRack,evolve_beside]
    simp only [beside,timed,live,F]
  · rw [← Matrix.mul_assoc _ _ (basisEncoding _),splice H hh,← Matrix.mul_assoc _ _ (basisEncoding _),
      splice H hh,Matrix.mul_assoc,show (evolve H (-δ))ᴴ *
        basisEncoding (fresh (Fin z.1.1 × Fin z.1.1)) = _ from fresh_free z.1 (-δ)]
    simp only [H,freeRack,evolve_beside]
    simp only [beside,timed,live,F,Matrix.mul_assoc]

theorem dated_return {g T ρ δ : ℝ} (hd : 0 < δ)
    (hg : 0 < g) (hT : 20*g < T) (hρ : 0 < ρ) (p : Program)
    (m : R) (S : Row → Row → ℝ)
    (B U c1 c2 c3 : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3) :
    let N := numerator g T p.score
    let D := denominator g T
    ∃ R₀ K C : ℝ, 0 < R₀ ∧ ∀ κ ≥ K, ∀ (μ : Measure Spectrum) [IsProbabilityMeasure μ],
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
      (∀ z, Installed R₀ κ p δ z) ∧
      IntegrableOn (atTimes κ p δ) (accepts κ g T) (law μ) ∧
      0 < D 1 ∧ D 1 / 2 ≤ (law μ).real (accepts κ g T) ∧
      |(∫ z in accepts κ g T, atTimes κ p δ z ∂law μ)/(law μ).real (accepts κ g T) - N 1 / D 1 -
        κ^(-2:ℤ)*eulerCoefficient N D m S| ≤ C * κ^(-4:ℤ) := by
  intro N D
  obtain ⟨R₀,hR,hb⟩ := uniform_strength
  obtain ⟨K,C,ret⟩ := physical_return hg hT hρ p m S B U c1 c2 c3 hc1 hc2 hc3
  refine ⟨R₀,max 1 K,C,hR,?_⟩
  intro κ hκ μ _ r Δ hMean hInt hMgf h1 h2 h3
  have hk : 0 < κ := zero_lt_one.trans_le ((le_max_left 1 K).trans hκ)
  obtain ⟨hi,hq⟩ := ret κ ((le_max_right 1 K).trans hκ) μ hMean hInt hMgf h1 h2 h3
  refine ⟨install hb hd κ p, hi.congr_fun (physical_clocks hk hg T p δ).symm
    (common_measurable κ g T).2,?_⟩
  rw [physical_numerator hk hg T p δ μ]
  exact hq

#print axioms free_herm
#print axioms fresh_free
#print axioms install
#print axioms dated_return

end Realized
end SixBirdsBH.Replica.Gravitational.PacketCircuit
