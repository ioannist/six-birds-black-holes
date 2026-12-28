import SixBirdsBH.Access.Cech.Support.Quantum

/-! Normalization and the actual complete projective Kraus family for the
joint local Pauli-Y Born law. This also establishes the support section sets
from exact positive/zero Born probabilities, rather than selected labels. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Access.CechSupport
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Access.CechLinearGluing

def jointYEffect (x : Bool × (Bool × Bool)) : TMatrix :=
  yEffect x.1 ⊗ₖ (yEffect x.2.1 ⊗ₖ yEffect x.2.2)

theorem joint_Y_effect_sum : (∑x,jointYEffect x)=1 := by
  have hr (a b : Bool) : (∑r,yEffect a ⊗ₖ (yEffect b ⊗ₖ yEffect r))=
      yEffect a ⊗ₖ (yEffect b ⊗ₖ (1 : QMatrix)) := by
    rw [Fintype.sum_bool,←Matrix.kronecker_add,←Matrix.kronecker_add,y_effect_complete]
  have hb (a : Bool) : (∑b,yEffect a ⊗ₖ (yEffect b ⊗ₖ (1 : QMatrix)))=
      yEffect a ⊗ₖ (1 : PMatrix) := by
    rw [Fintype.sum_bool,←Matrix.kronecker_add,←Matrix.add_kronecker,
      y_effect_complete,Matrix.one_kronecker_one]
  simp only [jointYEffect,Fintype.sum_prod_type]
  simp_rw [hr,hb]
  rw [Fintype.sum_bool,←Matrix.add_kronecker,y_effect_complete,Matrix.one_kronecker_one]

theorem joint_Y_effect_hermitian (x : Bool × (Bool × Bool)) :
    (jointYEffect x)ᴴ=jointYEffect x := by
  simp [jointYEffect,Matrix.conjTranspose_kronecker,y_effect_hermitian]

theorem joint_Y_effect_square (x : Bool × (Bool × Bool)) :
    jointYEffect x*jointYEffect x=jointYEffect x := by
  simp only [jointYEffect,←Matrix.mul_kronecker_mul,y_effect_square]

def jointYFamily : KrausFamily ThreeQubits ThreeQubits (Bool × (Bool × Bool)) where
  op := jointYEffect
  complete := by simp only [joint_Y_effect_hermitian,joint_Y_effect_square,joint_Y_effect_sum]

theorem actual_global_Y_normalized (ρ : Density ThreeQubits) :
    (∑a,∑b,∑r,globalYMass ρ a b r)=1 := by
  have hh : (∑x : Bool × (Bool × Bool),
      (Matrix.trace (jointYEffect x*ρ.matrix)).re)=1 := by
    rw [←Complex.re_sum,←Matrix.trace_sum,←Finset.sum_mul,joint_Y_effect_sum,
      Matrix.one_mul,ρ.trace_one]
    rfl
  simpa only [Fintype.sum_prod_type,jointYEffect,globalYMass] using hh

/-- Completeness and the displayed Born law refer to the SAME
finite quantum instrument, including arbitrary off-support input densities. -/
theorem actual_instrument_Born_return (ρ : Density ThreeQubits) (x : Bool × (Bool × Bool)) :
    (Matrix.trace (jointYFamily.op x*ρ.matrix*(jointYFamily.op x)ᴴ)).re=
      globalYMass ρ x.1 x.2.1 x.2.2 := by
  change (Matrix.trace (jointYEffect x*ρ.matrix*(jointYEffect x)ᴴ)).re=_
  rw [joint_Y_effect_hermitian,Matrix.trace_mul_cycle,joint_Y_effect_square]
  rfl

theorem actual_Bell_support (a b : Bool) :
    0<pairYMass (bellDensity Qubit).matrix a b ↔ (a,b)=antiSection a := by
  rw [actual_bell_Y_mass]
  cases a <;> cases b <;> norm_num [antiSection]

theorem actual_independent_support (a r : Bool) :
    0<pairYMass (maximallyMixed (Qubit × Qubit)).matrix a r := by
  rw [actual_independent_Y_mass]
  norm_num

end SixBirdsBH.Access.CechSupport
