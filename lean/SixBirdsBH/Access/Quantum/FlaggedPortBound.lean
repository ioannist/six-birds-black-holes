import SixBirdsBH.Access.Quantum.FlaggedPortOptimum

/-! All-positive-block scalar return for the actual fixed flagged AB port.
The target projector retains the SAME B in AB and BC. The original exact
AB diagonal blocks earn their support faces via projective certainty; all
final masses and overlaps are UNNORMALIZED, with neither branch removed. -/
noncomputable section
set_option maxHeartbeats 3000000
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.P3FlaggedPortBound
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
  SixBirdsBH.Access SixBirdsBH.Instruments SixBirdsBH.Decoding
open SixBirdsBH.P3FlaggedPortOptimum

private theorem bell_square :
    (bellDensity Qubit).matrix*(bellDensity Qubit).matrix=(bellDensity Qubit).matrix :=
  (show HasPureKet (bellDensity Qubit) from ⟨_,rfl⟩).idempotent

private theorem P_square : P*P=P := by
  unfold P
  rw [← Matrix.mul_kronecker_mul,bell_square,Matrix.one_mul]

private theorem Q_hermitian : Qᴴ=Q := by
  simp only [Q,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,P_positive.isHermitian.eq]

private theorem Q_positive : Q.PosSemidef := by
  have h:=Matrix.posSemidef_self_mul_conjTranspose Q
  simpa only [Q_hermitian,Q_square] using h

private theorem face_left (E X : CMatrix ABC ABC) (hE : E*E=E) (hX : E*X*E=X) : E*X=X := by
  calc
    E*X=E*(E*X*E) := congrArg (fun Z=>E*Z) hX.symm
    _=(E*E)*X*E := by simp only [Matrix.mul_assoc]
    _=X := by rw [hE,hX]

private theorem face_trace (T E X : CMatrix ABC ABC) (hX : E*X*E=X) :
    Matrix.trace (T*X)=Matrix.trace ((E*T*E)*X) := by
  calc
    _=Matrix.trace (T*(E*X*E)) := by rw [hX]
    _=Matrix.trace ((E*T*E)*X) := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_cycle (T*E) X E

theorem yes_contribution (d : Bool) (X : CMatrix ABC ABC)
    (hface : P*X*P=X) (hmass : Matrix.trace X=(1/4 : ℂ)) :
    (Matrix.trace (R d*X)).re=1/16 := by
  rw [face_trace (R d) P X hface,P_R_P,Matrix.smul_mul,Matrix.trace_smul,
    face_left P X P_square hface,hmass]
  norm_num

theorem no_contribution_bound (d : Bool) (X : CMatrix ABC ABC)
    (hX : X.PosSemidef) (hface : Q*X*Q=X) (hmass : Matrix.trace X=(3/4 : ℂ)) :
    (Matrix.trace (R d*X)).re≤9/16 := by
  have hp:=positive_trace_pairing (gap d) X (gap_positive d) hX
  have hQX:=face_left Q X Q_square hface
  simp only [gap,Matrix.sub_mul,Matrix.smul_mul,Matrix.trace_sub,Matrix.trace_smul,hQX,
    hmass,smul_eq_mul,Complex.sub_re] at hp
  norm_num at hp
  have ht : Matrix.trace (R d*X)=Matrix.trace (A d*X) := face_trace (R d) Q X hface
  rw [ht]
  linarith

/-- The complete unnormalized flag sum, for arbitrary positive blocks.
The YES/NO support and exact masses have not been replaced by probabilities
alone or by a postselected success objective. -/
theorem all_supported_blocks_bound (d : Bool) (omega_yes omega_no : CMatrix ABC ABC)
    (_hyes : omega_yes.PosSemidef) (hno : omega_no.PosSemidef)
    (hyes_face : P*omega_yes*P=omega_yes) (hno_face : Q*omega_no*Q=omega_no)
    (hyes_mass : Matrix.trace omega_yes=(1/4 : ℂ))
    (hno_mass : Matrix.trace omega_no=(3/4 : ℂ)) :
    (Matrix.trace (R d*(omega_yes+omega_no))).re≤5/8 := by
  have hy:=yes_contribution d omega_yes hyes_face hyes_mass
  have hn:=no_contribution_bound d omega_no hno hno_face hno_mass
  rw [Matrix.mul_add,Matrix.trace_add,Complex.add_re]
  linarith

/-- The actual trace-C block on the literal ((A,B),C) chart. -/
def abBlock (X : CMatrix ABC ABC) : CMatrix (Qubit × Qubit) (Qubit × Qubit) :=
  fun x y=>∑ c : Qubit,X (x,c) (y,c)

private theorem trace_abBlock (X : CMatrix ABC ABC) :
    Matrix.trace X=Matrix.trace (abBlock X) := by
  simp only [Matrix.trace,Matrix.diag,Fintype.sum_prod_type,abBlock]

private theorem P_trace_abBlock (X : CMatrix ABC ABC) :
    Matrix.trace (P*X)=Matrix.trace ((bellDensity Qubit).matrix*abBlock X) := by
  simp only [P,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kronecker_apply,Matrix.one_apply,abBlock]
  simp only [mul_ite,ite_mul,zero_mul,mul_one,mul_zero,Finset.sum_ite_eq,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  exact Finset.sum_comm

/- A focused unnormalized-block use of the accepted projective-certainty
theorem. The auxiliary normalization is a proof device, not an altered
physical source or a success branch admitted without its original mass. -/
private theorem face_of_scaled_certain (E X : CMatrix ABC ABC)
    (hE : E.PosSemidef) (hE2 : E*E=E) (hX : X.PosSemidef)
    (c : ℂ) (hc : 0≤c) (hc0 : c≠0)
    (ht : c*Matrix.trace X=1) (hp : c*Matrix.trace (E*X)=1) : E*X*E=X := by
  let rho : Density ABC :=
    { matrix := c • X
      positive := hX.smul hc
      trace_one := by simpa only [Matrix.trace_smul,smul_eq_mul] using ht }
  have hprob : outcomeProbability (projectionPOVM E hE hE2) true rho=1 := by
    change (Matrix.trace (E*(c • X))).re=1
    rw [Matrix.mul_smul,Matrix.trace_smul]
    change (c*Matrix.trace (E*X)).re=1
    rw [hp]
    rfl
  have hs:=projective_certain_action (projectionPOVM E hE hE2)
    (projectionPOVM_projective E hE hE2) true rho hprob
  have he : c • (E*X*E)=c • X := by
    simpa only [projectionPOVM,rho,Matrix.mul_smul,Matrix.smul_mul] using hs
  ext x y
  apply mul_left_cancel₀ hc0
  simpa only [Matrix.smul_apply,smul_eq_mul] using congrArg (fun T : CMatrix ABC ABC=>T x y) he

/-- Positivity and the actual exact YES AB operator block earn BOTH its
support and mass. These are not extra assumptions in original_blocks_bound. -/
theorem yes_face_and_mass (X : CMatrix ABC ABC) (hX : X.PosSemidef)
    (hab : abBlock X=(1/4 : ℂ) • (bellDensity Qubit).matrix) :
    P*X*P=X ∧ Matrix.trace X=(1/4 : ℂ) := by
  have ht : Matrix.trace X=(1/4 : ℂ) := by
    rw [trace_abBlock,hab,Matrix.trace_smul,(bellDensity Qubit).trace_one]
    norm_num
  have hp : Matrix.trace (P*X)=(1/4 : ℂ) := by
    rw [P_trace_abBlock,hab,Matrix.mul_smul,Matrix.trace_smul,bell_square,
      (bellDensity Qubit).trace_one]
    norm_num
  refine ⟨face_of_scaled_certain P X P_positive P_square hX 4 (by norm_num [Complex.le_def]) (by norm_num)
    ?_ ?_,ht⟩
  · rw [ht]; norm_num
  · rw [hp]; norm_num

theorem no_face_and_mass (X : CMatrix ABC ABC) (hX : X.PosSemidef)
    (hab : abBlock X=(1/4 : ℂ) •
      ((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))-(bellDensity Qubit).matrix)) :
    Q*X*Q=X ∧ Matrix.trace X=(3/4 : ℂ) := by
  have ht : Matrix.trace X=(3/4 : ℂ) := by
    rw [trace_abBlock,hab,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_one,
      (bellDensity Qubit).trace_one]
    norm_num [Qubit]
  have hp : Matrix.trace (P*X)=0 := by
    rw [P_trace_abBlock,hab,Matrix.mul_smul,Matrix.trace_smul,Matrix.mul_sub,
      Matrix.mul_one,bell_square,sub_self,Matrix.trace_zero]
    norm_num
  have hq : Matrix.trace (Q*X)=(3/4 : ℂ) := by
    rw [Q,Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,ht,hp]
    norm_num
  refine ⟨face_of_scaled_certain Q X Q_positive Q_square hX (4/3) (by norm_num [Complex.le_def]) (by norm_num)
    ?_ ?_,ht⟩
  · rw [ht]; norm_num
  · rw [hq]; norm_num

/-- The original specified AB operator blocks, not only their two scalar
probabilities, imply the all-state 5/8 bound for the shared-B target. -/
theorem original_blocks_bound (d : Bool) (omega_yes omega_no : CMatrix ABC ABC)
    (hyes : omega_yes.PosSemidef) (hno : omega_no.PosSemidef)
    (hyAB : abBlock omega_yes=(1/4 : ℂ) • (bellDensity Qubit).matrix)
    (hnAB : abBlock omega_no=(1/4 : ℂ) •
      ((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))-(bellDensity Qubit).matrix)) :
    (Matrix.trace (R d*(omega_yes+omega_no))).re≤5/8 := by
  obtain ⟨hyface,hymass⟩:=yes_face_and_mass omega_yes hyes hyAB
  obtain ⟨hnface,hnmass⟩:=no_face_and_mass omega_no hno hnAB
  exact all_supported_blocks_bound d omega_yes omega_no hyes hno hyface hnface hymass hnmass

private theorem P_trace : Matrix.trace P=2 := by
  rw [P,Matrix.trace_kronecker,(bellDensity Qubit).trace_one]
  norm_num [Qubit]

private theorem R_trace (d : Bool) : Matrix.trace (R d)=2 := by
  have he : R d=relocate (Equiv.prodAssoc Qubit Qubit Qubit).symm
      ((1 : CMatrix Qubit Qubit) ⊗ₖ (SixBirdsBH.Access.phaseBell d).matrix) := rfl
  rw [he,trace_relocate,Matrix.trace_kronecker,(SixBirdsBH.Access.phaseBell d).trace_one]
  norm_num [Qubit]

private theorem A_trace (d : Bool) : Matrix.trace (A d)=(3/2 : ℂ) := by
  have hp : Matrix.trace (R d*P)=(1/2 : ℂ) := by
    calc
      _=Matrix.trace (P*R d*P) := by
        rw [Matrix.trace_mul_cycle,P_square,Matrix.trace_mul_comm]
      _=(1/2 : ℂ) := by rw [P_R_P,Matrix.trace_smul,P_trace]; norm_num
  calc
    Matrix.trace (A d)=Matrix.trace (Q*Q*R d) := Matrix.trace_mul_cycle Q (R d) Q
    _=Matrix.trace (R d*Q) := by rw [Q_square,Matrix.trace_mul_comm]
    _=(3/2 : ℂ) := by
      rw [Q,Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,R_trace,hp]
      norm_num

theorem witness_positive (d : Bool) : yes.PosSemidef ∧ (no d).PosSemidef := by
  have hA : (A d).PosSemidef := by
    simpa only [Q_hermitian] using (R_positive d).mul_mul_conjTranspose_same Q
  exact ⟨P_positive.smul (by norm_num [Complex.le_def]),hA.smul (by norm_num [Complex.le_def])⟩

theorem witness_ab_blocks (d : Bool) :
    abBlock yes=(1/4 : ℂ) • (bellDensity Qubit).matrix ∧
    abBlock (no d)=(1/4 : ℂ) •
      ((1 : CMatrix (Qubit × Qubit) (Qubit × Qubit))-(bellDensity Qubit).matrix) := by
  constructor
  · ext x y
    exact yes_ab_entry x y
  · ext x y
    exact no_ab_entry d x y

theorem witness_yes_score (d : Bool) : (Matrix.trace (R d*yes)).re=1/16 := by
  have hp : P*yes*P=yes := by
    simp only [yes,Matrix.mul_smul,Matrix.smul_mul,P_square]
  have ht : Matrix.trace yes=(1/4 : ℂ) := by
    rw [yes,Matrix.trace_smul,P_trace]
    norm_num
  exact yes_contribution d yes hp ht

theorem witness_no_score (d : Bool) : (Matrix.trace (R d*no d)).re=9/16 := by
  have hf : Q*A d*Q=A d := by rw [Q_A,A_Q]
  have he : Matrix.trace (R d*A d)=Matrix.trace (A d*A d) := face_trace (R d) Q (A d) hf
  rw [no,Matrix.mul_smul,Matrix.trace_smul]
  change ((1/2 : ℂ)*Matrix.trace (R d*A d)).re=9/16
  rw [he,A_square,Matrix.trace_smul,A_trace]
  norm_num

/-- Actual two-branch attainment for BOTH original target phases. -/
theorem witness_total_score (d : Bool) :
    (Matrix.trace (R d*(yes+no d))).re=5/8 := by
  rw [Matrix.mul_add,Matrix.trace_add,Complex.add_re,witness_yes_score,witness_no_score]
  norm_num

#print axioms yes_contribution
#print axioms no_contribution_bound
#print axioms all_supported_blocks_bound
#print axioms yes_face_and_mass
#print axioms no_face_and_mass
#print axioms original_blocks_bound
#print axioms witness_positive
#print axioms witness_ab_blocks
#print axioms witness_yes_score
#print axioms witness_no_score
#print axioms witness_total_score

end SixBirdsBH.P3FlaggedPortBound
