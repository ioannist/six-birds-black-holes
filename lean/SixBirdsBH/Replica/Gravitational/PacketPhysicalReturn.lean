import SixBirdsBH.Replica.Gravitational.PacketCutTransport

/-! No chosen score or frame identification in the actual-receiver
Euler return. Both partial traces on the variable energy-list carrier
agree with the common fixed chart on every formed draw. -/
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

namespace Realized
open Matrix
variable {I U J : Type} [Fintype I] [Fintype U] [Fintype J]
    [DecidableEq I] [DecidableEq U] [DecidableEq J]

def arrange (e : I → U → Bath) (W : CMatrix (Rack J) Bit) :
    CMatrix (I × U × Body J × Bit) (Bit × Bit) :=
  fun i j => W (i.2.2.1, e i.1 i.2.1) j.1 * (1 : CMatrix Bit Bit) i.2.2.2 j.2

def cut (e : I → U → Bath) (W : CMatrix (Rack J) Bit) :=
  let Z := arrange e W
  partialTraceRight (Z * (bellDensity Bit).matrix * Zᴴ)

def extend (U : Type) [DecidableEq U] (V : CMatrix J Rows) :=
  (1 : CMatrix U U) ⊗ₖ (chart V ⊗ₖ (1 : CMatrix Bit Bit))

omit [Fintype J] [DecidableEq J] in
theorem arrange_lift (e : I → U → Bath) (V : CMatrix J Rows) (W : CMatrix Active Bit) :
    arrange e (lift V * W) = ((1 : CMatrix I I) ⊗ₖ extend U V) * arrange e W := by
  ext ⟨i,u,j,s⟩ ⟨d,r⟩
  simp [arrange,lift,extend,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type,
    ite_mul,mul_ite]

theorem same_cut (e : I → U → Bath) {V : CMatrix J Rows} (hV : IsEncoding V)
    (W : CMatrix Active Bit) : cut e (lift V * W) = cut e W := by
  have he : IsEncoding (extend U V) := local_product_isometry _ _ (by simp [IsEncoding])
    (local_product_isometry _ _ (chart_isometry hV) (by simp [IsEncoding]))
  let A := (1 : CMatrix I I) ⊗ₖ extend U V
  let Z := arrange e W
  have hx : (A*Z) * (bellDensity Bit).matrix * (A*Z)ᴴ =
      A * (Z * (bellDensity Bit).matrix * Zᴴ) * Aᴴ := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  dsimp only [cut]
  rw [arrange_lift,hx,partialTraceRight_local_isometry _ _ he,Matrix.one_mul,
    Matrix.conjTranspose_one,Matrix.mul_one]

def stitch₁ (i : Bit) (u : Bit × Bit) : Bath := (i,u)
def stitch₂ (i : Bit × Bit) (u : Bit) : Bath := (i.1,i.2,u)

theorem reference₁ (w : Circuit Bit Active) (X : Physical) :
    cut stitch₁ (w.run X) = (Program.bathAt w Program.oneCut X).matrix := by
  ext i j
  simp [cut,partialTraceRight,arrange,stitch₁,Program.bathAt,Program.oneCut,Program.joint,
    Density.marginalRight,Density.reindex,Density.encode,Circuit.keep,
    Matrix.mul_apply,Matrix.conjTranspose_apply]

theorem reference₂ (w : Circuit Bit Active) (X : Physical) :
    cut stitch₂ (w.run X) = (Program.bathAt w Program.twoCut X).matrix := by
  ext i j
  simp [cut,partialTraceRight,arrange,stitch₂,Program.bathAt,Program.twoCut,Program.joint,
    Density.marginalRight,Density.reindex,Density.encode,Circuit.keep,
    Matrix.mul_apply,Matrix.conjTranspose_apply]

/-- On the complete variable carrier the matrices at the first and
second time are the same two normalized densities as in the chart. -/
theorem both {κ g T : ℝ} (hk : 0 < κ) (hg : 0 < g) {z : Prior}
    (hz : z ∈ accepts κ g T) (p : Program) :
    let F := physicalFrame (N:=8) κ z.1
    cut stitch₁ (live F z.2 p false) = (Program.bathAt p.early Program.oneCut (issued κ z)).matrix ∧
    cut stitch₂ (live F z.2 p true) = (Program.bathAt p.late Program.twoCut (issued κ z)).matrix := by
  obtain ⟨hv,he⟩ := occupied hk hg hz
  intro F
  rw [live_transport hv he,live_transport hv he,same_cut _ hv,same_cut _ hv]
  exact ⟨reference₁ p.early _,reference₂ p.late _⟩

def F22 (κ : ℝ) (p : Program) (z : Prior) :=
  let F := physicalFrame (N:=8) κ z.1
  let A := cut stitch₁ (live F z.2 p false)
  let B := cut stitch₂ (live F z.2 p true)
  (A*A).trace.re * (B*B).trace.re

theorem pointwise {κ g T : ℝ} (hk : 0 < κ) (hg : 0 < g) (p : Program) :
    Set.EqOn (F22 κ p) (fun z => p.score (issued κ z)) (accepts κ g T) := by
  intro z hz
  obtain ⟨ha,hb⟩ := both hk hg hz p
  dsimp only [F22]
  rw [ha,hb]
  rfl

theorem formed_integrable {κ g : ℝ} (hk : 0 < κ) (hg : 0 < g) (T : ℝ) (p : Program)
    (μ : Measure Spectrum) [IsProbabilityMeasure μ] :
    IntegrableOn (F22 κ p) (accepts κ g T) (law μ) := by
  obtain ⟨hm,hb⟩ := score_bound p
  have ⟨hi,ha⟩ := common_measurable κ g T
  have ht : Integrable (fun z => p.score (issued κ z)) (μ.prod (vecGaussian (Rows × Cols))) :=
    Integrable.of_bound (hm.comp hi).aestronglyMeasurable 1
      (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hb (issued κ z))
  exact ht.integrableOn.congr_fun (pointwise hk hg p).symm ha

theorem physical_return {g T ρ : ℝ}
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
      IntegrableOn (F22 κ p) (accepts κ g T) (law μ) ∧
      0 < D 1 ∧ D 1 / 2 ≤ (law μ).real (accepts κ g T) ∧
      |(∫ z in accepts κ g T, F22 κ p z ∂law μ)/(law μ).real (accepts κ g T) - N 1 / D 1 -
        κ^(-2:ℤ)*eulerCoefficient N D m S| ≤ C * κ^(-4:ℤ) := by
  intro N D
  obtain ⟨K,C,ret⟩ := two_cut_euler hg hT hρ p m S B U c1 c2 c3 hc1 hc2 hc3
  refine ⟨max 1 K,C,?_⟩
  intro κ hκ μ _ r Δ hMean hInt hMgf h1 h2 h3
  have hk : 0 < κ := zero_lt_one.trans_le ((le_max_left 1 K).trans hκ)
  refine ⟨formed_integrable hk hg T p μ,?_⟩
  rw [setIntegral_congr_fun (common_measurable κ g T).2 (pointwise hk hg p)]
  exact ret κ ((le_max_right 1 K).trans hκ) μ hMean hInt hMgf h1 h2 h3

#print axioms formed_integrable
#print axioms physical_return

#print axioms arrange_lift
#print axioms same_cut
#print axioms reference₁
#print axioms reference₂
#print axioms both
#print axioms pointwise

end Realized
end SixBirdsBH.Replica.Gravitational.PacketCircuit
