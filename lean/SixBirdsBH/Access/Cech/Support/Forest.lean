import SixBirdsBH.Access.Cech.Support.Quantum
import SixBirdsBH.Access.Cech.Support.Restrictions

/-! Cleared control changes the physical carrier: B is replaced by independent
B1,B2. The positive global state is Bell(A,B1) tensor Bell(B2,R). Its actual
nonempty overlap graph is the path AB1--AR--B2R; relative A/R edge kernels
are zero, so the forest restrictions are surjective. This is NOT a claim
about every forest subcover of the original shared-B relative presheaf. -/
noncomputable section
set_option maxHeartbeats 3000000
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access.CechSupport
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Access.CechLinearGluing

abbrev FourQubits := (Qubit × Qubit) × (Qubit × Qubit)
abbrev FourMatrix := CMatrix FourQubits FourQubits

def twinDensity : Density FourQubits := (bellDensity Qubit).tensor (bellDensity Qubit)
def twinAB (T : FourMatrix) : PMatrix := partialTraceRight T
def twinBR (T : FourMatrix) : PMatrix := fun p q => ∑a,T (a,p) (a,q)
def twinAR (T : FourMatrix) : PMatrix := fun p q =>
  ∑b1 : Qubit,∑b2 : Qubit,T ((p.1,b1),(b2,p.2)) ((q.1,b1),(b2,q.2))

theorem twin_density_positive : twinDensity.matrix.PosSemidef := twinDensity.positive
theorem twin_density_trace : Matrix.trace twinDensity.matrix=1 := twinDensity.trace_one

theorem twin_actual_AB : twinAB twinDensity.matrix=(bellDensity Qubit).matrix := by
  exact congrArg Density.matrix (density_tensor_marginal (bellDensity Qubit) (bellDensity Qubit))

theorem twin_actual_BR : twinBR twinDensity.matrix=(bellDensity Qubit).matrix := by
  ext ⟨b,r⟩ ⟨c,s⟩
  fin_cases b <;> fin_cases r <;> fin_cases c <;> fin_cases s <;>
    norm_num [twinBR,twinDensity,Density.tensor,Matrix.kronecker_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,bell_density_entry,Qubit]

theorem twin_actual_AR : twinAR twinDensity.matrix=(maximallyMixed (Qubit × Qubit)).matrix := by
  ext ⟨a,r⟩ ⟨c,s⟩
  fin_cases a <;> fin_cases r <;> fin_cases c <;> fin_cases s <;>
    norm_num [twinAR,twinDensity,Density.tensor,maximallyMixed,Matrix.diagonal_apply,
      Matrix.kronecker_apply,Fin.sum_univ_succ,bell_density_entry,Qubit]

theorem bell_Y_complex_trace (a b : Bool) :
    Matrix.trace ((yEffect a ⊗ₖ yEffect b)*(bellDensity Qubit).matrix)=
      if a=b then 0 else 1/2 := by
  cases a <;> cases b <;>
    norm_num [yEffect,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.kronecker_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,bell_density_entry,Qubit] <;>
    ring_nf <;> norm_num [Complex.I_sq]

def twinYMass (a b1 b2 r : Bool) : ℝ :=
  (Matrix.trace (((yEffect a ⊗ₖ yEffect b1) ⊗ₖ (yEffect b2 ⊗ₖ yEffect r))*twinDensity.matrix)).re

theorem actual_twin_Y_mass (a b1 b2 r : Bool) :
    twinYMass a b1 b2 r=if a≠b1 ∧ b2≠r then 1/4 else 0 := by
  unfold twinYMass twinDensity
  simp only [Density.tensor,←Matrix.mul_kronecker_mul,Matrix.trace_kronecker]
  rw [bell_Y_complex_trace,bell_Y_complex_trace]
  cases a <;> cases b1 <;> cases b2 <;> cases r <;> norm_num

theorem actual_twin_positive_anchor : (0 : ℝ)<∑b1,∑b2,twinYMass false b1 b2 true := by
  norm_num [actual_twin_Y_mass,Fintype.sum_bool]

theorem actual_twin_anchor_outcome : twinYMass false true false true=1/4 := by
  norm_num [actual_twin_Y_mass]

/-- Actual conditional four-outcome law at the positive AR01 event. The
independent B copies are forced to 1 and 0 by the Born probabilities. -/
theorem actual_twin_conditioned_outcome (b1 b2 : Bool) :
    twinYMass false b1 b2 true/(∑c,∑d,twinYMass false c d true)=
      if b1=true ∧ b2=false then 1 else 0 := by
  cases b1 <;> cases b2 <;> norm_num [actual_twin_Y_mass,Fintype.sum_bool]

abbrev ForestEdges := BitCoeffs × BitCoeffs
def forestDeltaF : Vertices →ₗ[ℚ] ForestEdges := LinearMap.snd ℚ BitCoeffs ForestEdges ∘ₗ deltaF
def ForestG1 := LinearMap.ker (LinearMap.id : ForestEdges →ₗ[ℚ] ForestEdges)

def forestDeltaG : G0 →ₗ[ℚ] ForestG1 where
  toFun v := ⟨forestDeltaF v,by
    change forestDeltaF (v : Vertices)=0
    have hv : (v : Vertices)=0 := by
      apply (LinearMap.ker_eq_bot.mp relative_vertices_zero)
      simpa only [map_zero] using v.property
    rw [hv,map_zero]⟩
  map_add' v w := by apply Subtype.ext;exact forestDeltaF.map_add _ _
  map_smul' a v := by apply Subtype.ext;exact forestDeltaF.map_smul _ _

theorem forest_edge_kernel_zero : ForestG1=⊥ := LinearMap.ker_id

theorem actual_forest_relative_solve : Function.Surjective forestDeltaG := by
  intro e
  refine ⟨0,?_⟩
  have he : (e : ForestEdges)=0 := e.property
  apply Subtype.ext
  change forestDeltaF 0=(e : ForestEdges)
  rw [map_zero,he]

theorem actual_cleared_anchor_lift : retain0 anchorLift=anchorReading ∧ forestDeltaF anchorLift=0 := by
  refine ⟨actual_anchor_lift,?_⟩
  change (deltaF anchorLift).2=0
  rw [actual_lift_differential]
  rfl

/-- Both relative edge spaces are kernels of identity because the retained
anchor contains A and R. Every actual restriction into these zero targets
is surjective; this makes the forest hypothesis valid on the cleared cover. -/
theorem zero_edge_restriction_surjective {D : Type*} [Zero D]
    (f : D → ABKernel) : Function.Surjective f := by
  intro y
  refine ⟨0,?_⟩
  apply Subtype.ext
  rw [AB_kernel_elements_zero,AB_kernel_elements_zero]

end SixBirdsBH.Access.CechSupport
