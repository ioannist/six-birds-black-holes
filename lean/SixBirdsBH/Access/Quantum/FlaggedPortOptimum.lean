import SixBirdsBH.Access.Quantum.OriginalCoherentPartner
import SixBirdsBH.Access.Quantum.SharedBCompatibility

/-! New fixed-source flagged-port certificates.  The tuple chart is literally
((A,B),C); B is shared by the two Bell projectors.  The all-state support and
dual argument is written in C5QuantumPortOptimumReturn.md.  This leaf supplies
the finite compression/PSD certificate and the actual two-phase witness cells,
without asserting a decoder-depth or arbitrary-reference fidelity optimum. -/
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
open scoped BigOperators Matrix Kronecker ComplexOrder
namespace SixBirdsBH.P3FlaggedPortOptimum
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Access

abbrev ABC := (Qubit × Qubit) × Qubit

def P : CMatrix ABC ABC :=
  (bellDensity Qubit).matrix ⊗ₖ (1 : CMatrix Qubit Qubit)

def R (d : Bool) : CMatrix ABC ABC := fun x y =>
  (1 : CMatrix Qubit Qubit) x.1.1 y.1.1 *
    (phaseBell d).matrix (x.1.2,x.2) (y.1.2,y.2)

def Q : CMatrix ABC ABC := 1-P
def A (d : Bool) : CMatrix ABC ABC := Q*R d*Q
def G (d : Bool) : CMatrix ABC ABC := Q-(4/3 : ℂ) • A d
def gap (d : Bool) : CMatrix ABC ABC := (3/4 : ℂ) • Q-A d

theorem P_positive : P.PosSemidef :=
  (bellDensity Qubit).positive.kronecker Matrix.PosSemidef.one

theorem R_positive (d : Bool) : (R d).PosSemidef := by
  exact (Matrix.PosSemidef.one.kronecker (phaseBell d).positive).submatrix
    (Equiv.prodAssoc Qubit Qubit Qubit)

theorem P_R_P (d : Bool) : P*R d*P=(1/4 : ℂ) • P := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨e,f⟩,g⟩
  cases d <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases e <;> fin_cases f <;> fin_cases g <;>
    norm_num [P,R,phase_bell_entry,bell_density_entry,Matrix.mul_apply,
      Matrix.kronecker_apply,Matrix.one_apply,Matrix.smul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

theorem R_P_R (d : Bool) : R d*P*R d=(1/4 : ℂ) • R d := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨e,f⟩,g⟩
  cases d <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases e <;> fin_cases f <;> fin_cases g <;>
    norm_num [P,R,phase_bell_entry,bell_density_entry,Matrix.mul_apply,
      Matrix.kronecker_apply,Matrix.one_apply,Matrix.smul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

theorem Q_square : Q*Q=Q := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨e,f⟩,g⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases e <;> fin_cases f <;> fin_cases g <;>
    norm_num [Q,P,bell_density_entry,Matrix.mul_apply,
      Matrix.kronecker_apply,Matrix.one_apply,Matrix.sub_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

theorem R_square (d : Bool) : R d*R d=R d := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨e,f⟩,g⟩
  cases d <;> fin_cases a <;> fin_cases b <;> fin_cases c <;>
    fin_cases e <;> fin_cases f <;> fin_cases g <;>
    norm_num [R,phase_bell_entry,Matrix.mul_apply,Matrix.one_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

theorem Q_A (d : Bool) : Q*A d=A d := by
  unfold A
  calc
    Q*(Q*R d*Q)=(Q*Q)*R d*Q := by simp only [Matrix.mul_assoc]
    _=Q*R d*Q := by rw [Q_square]

theorem A_Q (d : Bool) : A d*Q=A d := by
  unfold A
  calc
    (Q*R d*Q)*Q=Q*R d*(Q*Q) := by simp only [Matrix.mul_assoc]
    _=Q*R d*Q := by rw [Q_square]

theorem A_square (d : Bool) : A d*A d=(3/4 : ℂ) • A d := by
  have h : R d*Q*R d=R d-(1/4 : ℂ) • R d := by
    rw [Q,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,R_square,R_P_R]
  calc
    A d*A d=Q*R d*(Q*Q)*R d*Q := by unfold A; simp only [Matrix.mul_assoc]
    _=Q*(R d*Q*R d)*Q := by rw [Q_square]; simp only [Matrix.mul_assoc]
    _=(3/4 : ℂ) • A d := by
      rw [h]
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
      unfold A
      ext x y
      simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
      ring

theorem G_square (d : Bool) : G d*G d=G d := by
  unfold G
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Q_square,Q_A,A_Q,A_square]
  ext x y
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem G_hermitian (d : Bool) : (G d).IsHermitian := by
  have hQ : Qᴴ=Q := by
    simp only [Q,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
      P_positive.isHermitian.eq]
  have hA : (A d)ᴴ=A d := by
    simp only [A,Matrix.conjTranspose_mul,hQ,(R_positive d).isHermitian.eq,
      Matrix.mul_assoc]
  change (G d)ᴴ=G d
  simp [G,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,hQ,hA]

theorem gap_factor (d : Bool) : gap d=(3/4 : ℂ) • G d := by
  ext x y
  simp only [gap,G,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- Exact face-reduced dual PSD witness; not an unreduced dual assertion. -/
theorem gap_positive (d : Bool) : (gap d).PosSemidef := by
  have hg : (G d).PosSemidef := by
    have hp := Matrix.posSemidef_self_mul_conjTranspose (G d)
    rw [(G_hermitian d).eq,G_square d] at hp
    exact hp
  rw [gap_factor]
  exact hg.smul (by norm_num [Complex.le_def] : (0 : ℂ)≤3/4)

/-- The actual decoded source is R/2; its bare-YES branch is P/8. -/
def yes : CMatrix ABC ABC := (1/8 : ℂ) • P
def no (d : Bool) : CMatrix ABC ABC := (1/2 : ℂ) • A d

theorem yes_ab_entry (x y : Qubit × Qubit) :
    (∑ c : Qubit,yes (x,c) (y,c))=
      (1/4 : ℂ)*(bellDensity Qubit).matrix x y := by
  rcases x with ⟨a,b⟩; rcases y with ⟨c,e⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    norm_num [yes,P,bell_density_entry,Matrix.smul_apply,Matrix.kronecker_apply,
      Matrix.one_apply,Fin.sum_univ_succ,Qubit]

theorem no_ab_entry (d : Bool) (x y : Qubit × Qubit) :
    (∑ c : Qubit,no d (x,c) (y,c))=
      (1/4 : ℂ)*((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))-
        (bellDensity Qubit).matrix) x y := by
  rcases x with ⟨a,b⟩; rcases y with ⟨c,e⟩
  cases d <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    norm_num [no,A,Q,P,R,phase_bell_entry,bell_density_entry,Matrix.mul_apply,
      Matrix.kronecker_apply,Matrix.one_apply,Matrix.smul_apply,Matrix.sub_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

/-- Literal trace-A cells: half phase-Bell plus I4/8, for BOTH phases. -/
theorem witness_bc_entry (d : Bool) (b c e f : Qubit) :
    (∑ a : Qubit,(yes+no d) ((a,b),c) ((a,e),f))=
      (1/2 : ℂ)*(phaseBell d).matrix (b,c) (e,f)+
        (1/8 : ℂ)*(1 : CMatrix (Qubit × Qubit) (Qubit × Qubit)) (b,c) (e,f) := by
  cases d <;> fin_cases b <;> fin_cases c <;> fin_cases e <;> fin_cases f <;>
    norm_num [yes,no,A,Q,P,R,phase_bell_entry,bell_density_entry,Matrix.mul_apply,
      Matrix.kronecker_apply,Matrix.one_apply,Matrix.smul_apply,Matrix.sub_apply,
      Matrix.add_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

#print axioms P_positive
#print axioms R_positive
#print axioms P_R_P
#print axioms R_P_R
#print axioms Q_square
#print axioms R_square
#print axioms Q_A
#print axioms A_Q
#print axioms A_square
#print axioms G_square
#print axioms G_hermitian
#print axioms gap_factor
#print axioms gap_positive
#print axioms yes_ab_entry
#print axioms no_ab_entry
#print axioms witness_bc_entry

end SixBirdsBH.P3FlaggedPortOptimum
