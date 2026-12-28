import SixBirdsBH.Replica.Gravitational.PacketPhysicalReturn
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The boundary phase acts by the left energy alone. The tracked
segments solve the driven equation with that full free generator and
cancel on composition. Apply the result before the nonreceiving trace. -/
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

def evolve (A : CMatrix J J) (t : ℝ) :=
  NormedSpace.exp (((-t:ℂ)*Complex.I) • A)

theorem evolve_unitary (A : CMatrix J J) (h : A.IsHermitian) (t : ℝ) :
    (evolve A t)ᴴ * evolve A t = 1 :=
  (Circuit.expGate (fun _ => A) (fun _ => h) continuous_const t).iso 0

def gen (A : CMatrix J J) := (-Complex.I) • A

theorem derivative (A : CMatrix J J) (t : ℝ) :
    HasDerivAt (evolve A) (gen A * evolve A t) t := by
  letI : NormedAlgebra ℚ (CMatrix J J) := NormedAlgebra.restrictScalars ℚ ℂ _
  have he : evolve A = fun v : ℝ => NormedSpace.exp (v • gen A) := by
    funext v
    unfold evolve gen
    congr 1
    ext i j
    simp [Complex.real_smul,mul_assoc]
  rw [he]
  exact hasDerivAt_exp_smul_const' (𝕂:=ℝ) (gen A) t

/-- In a signed pulse the area as a function of boundary time can
be any differentiable scalar ramp. H acts on the whole carrier. -/
theorem driven (H K : CMatrix J J) (hH : H.IsHermitian)
    (a : ℝ → ℝ) (s t u : ℝ) (ha : HasDerivAt a u t) :
    let U := evolve H
    let W := fun v => U v * evolve K (a v) * (U s)ᴴ
    HasDerivAt W ((gen H + U t * (u • gen K) * (U t)ᴴ) * W t) t := by
  intro U W
  have hc := (derivative K (a t)).scomp t ha
  have hd := ((derivative H t).mul hc).mul_const (evolve H s)ᴴ
  have ht := evolve_unitary H hH t
  convert hd using 1
  dsimp only [W,U,Function.comp_apply]
  rw [Matrix.add_mul,Matrix.mul_assoc (evolve H t * _),
    ← Matrix.mul_assoc (evolve H t)ᴴ,← Matrix.mul_assoc (evolve H t)ᴴ,ht,Matrix.one_mul]
  simp only [Matrix.add_mul,Matrix.mul_assoc,Matrix.smul_mul,Matrix.mul_smul]

theorem splice (H : CMatrix J J) (hH : H.IsHermitian) (A B : CMatrix J J)
    (s t u : ℝ) :
    (evolve H u * B * (evolve H t)ᴴ) * (evolve H t * A * (evolve H s)ᴴ) =
      evolve H u * (B*A) * (evolve H s)ᴴ := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (evolve H t)ᴴ,
    ← Matrix.mul_assoc (evolve H t)ᴴ,evolve_unitary H hH,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

def left (s : Spectrum) := diagonal (fun j : Fin s.1 × Fin s.1 => (s.2 j.1 : ℂ))

def idleFree (s : Spectrum) :=
  fromBlocks (0 : CMatrix Cols Cols) 0 0 (left s)

theorem actual_free (s : Spectrum) (t : ℝ) :
    evolve (idleFree s) t =
      fromBlocks (1 : CMatrix Cols Cols) 0 0 (evolve (left s) t) := by
  let K := Fin s.1 × Fin s.1
  let d : Cols ⊕ K → ℂ := Sum.elim (fun _ => 0) (fun j => (s.2 j.1 : ℂ))
  have hd : idleFree s = diagonal d := by
    ext (i|i) (j|j) <;> simp [idleFree,left,d,Matrix.diagonal_apply]
  rw [hd,evolve,evolve,← Matrix.diagonal_smul,Matrix.exp_diagonal,
    left,← Matrix.diagonal_smul,Matrix.exp_diagonal]
  ext (i|i) (j|j) <;> simp [Matrix.diagonal_apply,Matrix.one_apply,d]

def timed (κ : ℝ) (z : Prior) (p : Program) (t : ℝ) (b : Bool) :=
  (evolve (idleFree z.1) t ⊗ₖ (1 : CMatrix Bath Bath)) *
    live (physicalFrame (N:=8) κ z.1) z.2 p b

theorem clocked {κ g T : ℝ} (hk : 0 < κ) (hg : 0 < g) {z : Prior}
    (hz : z ∈ accepts κ g T) (p : Program) (t : ℝ) (b : Bool)
    {I U : Type} [Fintype I] [Fintype U] [DecidableEq I] [DecidableEq U]
    (e : I → U → Bath) :
    cut e (timed κ z p t b) =
      cut e ((if b then p.late else p.early).run (issued κ z)) := by
  let F := physicalFrame (N:=8) κ z.1
  let V := F * normalize (weights κ z.1)
  have ⟨hv,he⟩ := occupied hk hg hz
  let D := evolve (left z.1) t
  have hu : Dᴴ * D = 1 := evolve_unitary _ (by
    simp [left, Matrix.IsHermitian, Matrix.diagonal_conjTranspose]) _
  have hw : IsEncoding (D*V) := by
    unfold IsEncoding
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Dᴴ,hu,Matrix.one_mul]
    exact hv
  have eq : evolve (idleFree z.1) t * chart V = chart (D*V) := by
    simp [actual_free, chart, D, Matrix.fromBlocks_multiply]
  unfold timed
  rw [live_transport hv he,← Matrix.mul_assoc,lift,← Matrix.mul_kronecker_mul,
    eq,Matrix.mul_one]
  exact same_cut e hw _

def atTimes (κ : ℝ) (p : Program) (δ : ℝ) (z : Prior) :=
  let A := cut stitch₁ (timed κ z p δ false)
  let B := cut stitch₂ (timed κ z p (2*δ) true)
  (A*A).trace.re * (B*B).trace.re

theorem physical_clocks {κ g : ℝ} (hk : 0 < κ) (hg : 0 < g) (T : ℝ)
    (p : Program) (δ : ℝ) :
    Set.EqOn (atTimes κ p δ) (F22 κ p) (accepts κ g T) := by
  intro z hz
  rw [pointwise hk hg p hz]
  dsimp only [atTimes]
  rw [clocked hk hg hz, clocked hk hg hz, reference₁, reference₂]
  rfl

theorem physical_numerator {κ g : ℝ} (hk : 0 < κ) (hg : 0 < g) (T : ℝ)
    (p : Program) (δ : ℝ) (μ : MeasureTheory.Measure Spectrum) :
    (∫ z in accepts κ g T, atTimes κ p δ z ∂law μ) =
    (∫ z in accepts κ g T, F22 κ p z ∂law μ) :=
  MeasureTheory.setIntegral_congr_fun (common_measurable κ g T).2 (physical_clocks hk hg T p δ)

#print axioms physical_clocks
#print axioms physical_numerator

#print axioms evolve_unitary
#print axioms derivative
#print axioms driven
#print axioms splice
#print axioms actual_free
#print axioms clocked
end Realized
end SixBirdsBH.Replica.Gravitational.PacketCircuit
