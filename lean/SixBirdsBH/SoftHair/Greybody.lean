import SixBirdsBH.SoftHair.Greybody.Character
import SixBirdsBH.SoftHair.Greybody.Kernel
import SixBirdsBH.SoftHair.Greybody.Radial

/-! Original finite physical-band/finite-memory consuming return.
The physical radial Jost amplitudes and their Wronskians are constructed in
review/work/P8_GREYBODY/PhysicalSource.md by convergent Volterra integrals.
That analytic source, scalar separation and harmonic recognition are outside
the new kernel mechanization. This file proves their conditional algebraic
return, genuine finite character matching and uniform physical kernel action.
It does not declare arbitrary flux amplitudes to be Schwarzschild solutions.
Finite sampled matrices require no angular quadrature or measurable nearest
selector; no integrated finite-selector or all-mode spectrum is asserted.
-/
noncomputable section
open Filter Topology
open scoped ComplexConjugate ComplexOrder
attribute [local instance] Classical.propDecidable

namespace SixBirdsBH.SoftHair.Greybody

open SixBirdsBH.SoftHair.BMS

theorem finiteCharacter_phase (j : ℕ) (nu : ℝ) (z : ZMod (Window.period j)) :
    Character.finiteCharacter j nu z = phase (Character.frequency j nu) (Window.decode j z) :=
  Character.finiteCharacter_decode j nu z

/-- The exact global finite group action on an actual finite correlation
matrix. It is defined before choosing physical transmission coefficients. -/
def finiteMatrixAction (j : ℕ) (nu : ℝ) (a : FiniteField j)
    (K : Matrix (Edge j) (Edge j) ℂ) : Matrix (Edge j) (Edge j) ℂ :=
  fun x y => Character.finiteCharacter j nu (a x)*K x y*
    conj (Character.finiteCharacter j nu (a y))

theorem finiteMatrixAction_zero (j : ℕ) (nu : ℝ)
    (K : Matrix (Edge j) (Edge j) ℂ) : finiteMatrixAction j nu 0 K = K := by
  ext x y
  simp [finiteMatrixAction,Character.finiteCharacter_zero]

theorem finiteMatrixAction_add (j : ℕ) (nu : ℝ) (a b : FiniteField j)
    (K : Matrix (Edge j) (Edge j) ℂ) :
    finiteMatrixAction j nu (a+b) K = finiteMatrixAction j nu a (finiteMatrixAction j nu b K) := by
  ext x y
  simp only [finiteMatrixAction,Pi.add_apply,Character.finiteCharacter_add,map_mul]
  ring

theorem finiteMatrixAction_inverse (j : ℕ) (nu : ℝ) (a : FiniteField j)
    (K : Matrix (Edge j) (Edge j) ℂ) :
    finiteMatrixAction j nu (-a) (finiteMatrixAction j nu a K) = K := by
  have h := finiteMatrixAction_add j nu (-a) a K
  simpa only [neg_add_cancel,finiteMatrixAction_zero] using h.symm

/-- Actual SAME edge-sample matching; this is not a point quadrature. -/
theorem finiteMatrixAction_physical_sample (j : ℕ) (nu g0 g1 : ℝ)
    (a : FiniteField j) (x y : Edge j) :
    finiteMatrixAction j nu a (Kernel.sampledKernel g0 g1 (fun i : Edge j => i.val)) x y =
      phaseKernel (Character.frequency j nu) (decodedParameter j a)
        (Kernel.bandKernel g0 g1) x.val y.val := by
  simp only [finiteMatrixAction,Kernel.sampledKernel,phaseKernel,
    decodedParameter_sample,finiteCharacter_phase]

theorem finiteMatrixAction_diagonal (j : ℕ) (nu : ℝ) (a : FiniteField j)
    (K : Matrix (Edge j) (Edge j) ℂ) (x : Edge j) :
    finiteMatrixAction j nu a K x x = K x x := by
  rw [finiteMatrixAction,finiteCharacter_phase]
  have h : phase (Character.frequency j nu) (Window.decode j (a x)) * K x x *
      conj (phase (Character.frequency j nu) (Window.decode j (a x))) = K x x := by
    calc
      _ = K x x*(phase (Character.frequency j nu) (Window.decode j (a x))*
          conj (phase (Character.frequency j nu) (Window.decode j (a x)))) := by ring
      _ = _ := by rw [phase_mul_conj,mul_one]
  exact h

/-- All-angle uniform return is proved independently of finite angular
sampling; at actual samples the previous theorem identifies its finite action. -/
theorem finite_character_kernel_return (nu g0 g1 : ℝ) (f : Supertranslation) :
    TendstoUniformly
      (fun (j : ℕ) (p : Sphere × Sphere) =>
        phaseKernel (Character.frequency j nu) (quantizedParameter j f)
          (Kernel.bandKernel g0 g1) p.1 p.2)
      (fun p => phaseKernel nu f (Kernel.bandKernel g0 g1) p.1 p.2) atTop :=
  Kernel.bandKernel_quantized_return g0 g1 f _ nu (Character.frequency_tendsto nu)

/-- Actual radial source consumption: PhysicalSource.md constructs a_l,b_l
and proves these two Wronskians for every M>0,nu>0,l=0,1. The newly checked
kernel assembly is explicitly conditional on those mathematically earned inputs.
It preserves positivity, finite physical matrices and the SAME memory return. -/
theorem declared_greybody_return (a0 b0 a1 b1 : ℂ)
    (h0 : Complex.normSq a0-Complex.normSq b0=1)
    (h1 : Complex.normSq a1-Complex.normSq b1=1) (nu : ℝ) (f : SmoothSupertranslation) :
    (0 < Radial.gamma a0 ∧ Radial.gamma a0 ≤ 1) ∧
    (0 < Radial.gamma a1 ∧ Radial.gamma a1 ≤ 1) ∧
    (∀ j, (Kernel.sampledKernel (Radial.gamma a0) (Radial.gamma a1)
      (fun i : Edge j => i.val)).PosSemidef) ∧
    TendstoUniformly
      (fun (j : ℕ) (p : Sphere × Sphere) =>
        phaseKernel (Character.frequency j nu)
          (quantizedParameter j (smoothToContinuous f))
          (Kernel.bandKernel (Radial.gamma a0) (Radial.gamma a1)) p.1 p.2)
      (fun p => phaseKernel nu f.val
        (Kernel.bandKernel (Radial.gamma a0) (Radial.gamma a1)) p.1 p.2) atTop := by
  exact ⟨⟨Radial.gamma_pos h0,Radial.gamma_le_one h0⟩,
    ⟨Radial.gamma_pos h1,Radial.gamma_le_one h1⟩,
    fun j => Kernel.sampledKernel_posSemidef _ _ (Radial.gamma_pos h0).le
      (Radial.gamma_pos h1).le (fun i : Edge j => i.val),
    finite_character_kernel_return nu _ _ (smoothToContinuous f)⟩

theorem source_swave_split (a0 b0 : ℂ)
    (h0 : Complex.normSq a0-Complex.normSq b0=1) :
    phaseKernel (Real.pi/2) nonrigidParameter.val (Kernel.bandKernel (Radial.gamma a0) 0)
      equatorEast equatorEast = ((Radial.gamma a0/(4*Real.pi):ℝ):ℂ) ∧
    phaseKernel (Real.pi/2) nonrigidParameter.val (Kernel.bandKernel (Radial.gamma a0) 0)
      equatorWest equatorWest = ((Radial.gamma a0/(4*Real.pi):ℝ):ℂ) ∧
    phaseKernel (Real.pi/2) nonrigidParameter.val (Kernel.bandKernel (Radial.gamma a0) 0)
      equatorEast equatorWest ≠ ((Radial.gamma a0/(4*Real.pi):ℝ):ℂ) :=
  Kernel.actual_swave_kernel_split _ (Radial.gamma_pos h0)

#print axioms finiteCharacter_phase
#print axioms finiteMatrixAction
#print axioms finiteMatrixAction_zero
#print axioms finiteMatrixAction_add
#print axioms finiteMatrixAction_inverse
#print axioms finiteMatrixAction_physical_sample
#print axioms finiteMatrixAction_diagonal
#print axioms finite_character_kernel_return
#print axioms declared_greybody_return
#print axioms source_swave_split

end SixBirdsBH.SoftHair.Greybody
