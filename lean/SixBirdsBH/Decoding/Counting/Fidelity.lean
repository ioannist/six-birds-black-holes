import SixBirdsBH.Decoding.Memory.Positive
import SixBirdsBH.Decoding.QuantumCompiler
import SixBirdsBH.Recovery.CoherentClassicalOrder

/-! Unit pure-state fidelity earns exact state equality. The actual complete
Kraus decoder then returns every basis input through its unchanged Choi source.
This is a necessary-condition reduction only; no approximate counting theorem
or classical-to-coherent converse is asserted. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Decoding.Counting.Fidelity
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem pure_complement_positive (P : Density I) (hp : HasPureKet P) :
    (1-P.matrix).PosSemidef := by
  have he : (1-P.matrix)ᴴ*(1-P.matrix)=1-P.matrix := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,P.positive.isHermitian.eq]
    simp [Matrix.sub_mul,Matrix.mul_sub,hp.idempotent]
  rw [←he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem pure_sandwich (P : Density I) (hp : HasPureKet P) (A : CMatrix I I) :
    P.matrix*A*P.matrix=Matrix.trace (P.matrix*A) • P.matrix := by
  obtain ⟨v,hv⟩ := hp
  rw [hv,Matrix.vecMulVec_mul,Matrix.vecMulVec_mul_vecMulVec,Matrix.trace_vecMulVec]
  ext i j
  simp only [Matrix.vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  rw [dotProduct_comm v]
  ring

theorem pure_fidelity_upper (P ρ : Density I) (hp : HasPureKet P) :
    (Matrix.trace (P.matrix*ρ.matrix)).re≤1 := by
  have hh := SixBirdsBH.Access.positive_trace_pairing (1-P.matrix) ρ.matrix
    (pure_complement_positive P hp) ρ.positive
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.trace_sub,ρ.trace_one,Complex.sub_re] at hh
  norm_num at hh ⊢
  linarith

/-- Positivity and trace one pay the converse absent from an equality-only
coherent-return API. No rank-one support conclusion is supplied as a field. -/
theorem unit_pure_fidelity_exact (P ρ : Density I) (hp : HasPureKet P)
    (hf : (Matrix.trace (P.matrix*ρ.matrix)).re=1) : ρ=P := by
  have hL := SixBirdsBH.Decoding.Memory.effect_one_action P.matrix (pure_complement_positive P hp) ρ hf
  have hR : ρ.matrix*P.matrix=ρ.matrix := by
    have h := congrArg Matrix.conjTranspose hL
    simpa only [Matrix.conjTranspose_mul,P.positive.isHermitian.eq,
      ρ.positive.isHermitian.eq] using h
  have ht : Matrix.trace (P.matrix*ρ.matrix)=1 := by rw [hL,ρ.trace_one]
  apply density_ext
  calc
    ρ.matrix=P.matrix*ρ.matrix*P.matrix := by rw [hL,hR]
    _=Matrix.trace (P.matrix*ρ.matrix) • P.matrix := pure_sandwich P hp ρ.matrix
    _=P.matrix := by rw [ht,one_smul]

/-- The original zero-tolerance success predicate is EXACT, with all ancilla,
wire-output and outcome-forgetting conventions unchanged. -/
theorem quantum_zero_tolerance_iff_exact {W D : Type*}
    [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    {a d : Nat} (ρ : Density (Basis D × Basis W)) (c : QuantumCode W D a d) :
    QuantumApproxSuccess ρ c 0 ↔ QuantumExactSuccess ρ c := by
  constructor
  · intro h
    apply unit_pure_fidelity_exact _ _ (show HasPureKet (bellDensity (Basis D)) from ⟨_,rfl⟩)
    have hu := pure_fidelity_upper (bellDensity (Basis D)) (quantumCodeRun c ρ) ⟨_,rfl⟩
    exact le_antisymm hu (by simpa [quantumBellFidelity] using h.2.2)
  · intro h
    exact quantum_exact_implies_approx ρ c h le_rfl (by norm_num)

section ActualChannels
variable {R A K G : Type*} [Fintype R] [DecidableEq R] [Nonempty R]
  [Fintype A] [DecidableEq A] [Fintype K] [Fintype G]

/-- Actual source channel, actual complete decoder; the full complex response
identity is derived before restricting to basis inputs. -/
theorem unit_fidelity_all_operators (N : KrausFamily R A K) (M : KrausFamily A R G)
    (hf : (Matrix.trace ((bellDensity R).matrix*
      ((M.withReference R).apply ((N.withReference R).apply (bellDensity R))).matrix)).re=1)
    (P : CMatrix R R) : krausMap M.op (krausMap N.op P)=P := by
  have he : (M.withReference R).apply ((N.withReference R).apply (bellDensity R))=
      bellDensity R := unit_pure_fidelity_exact _ _ ⟨_,rfl⟩ hf
  have h := M.recovery_left_inverse ((N.withReference R).apply (bellDensity R)) he P
  rw [←N.encodedOperator_apply,encodedOperator_bell] at h
  exact h

theorem unit_fidelity_actual_basis_output (N : KrausFamily R A K) (M : KrausFamily A R G)
    (hf : (Matrix.trace ((bellDensity R).matrix*
      ((M.withReference R).apply ((N.withReference R).apply (bellDensity R))).matrix)).re=1)
    (r : R) : M.apply (N.apply (basisState r))=basisState r :=
  density_ext (unit_fidelity_all_operators N M hf (basisState r).matrix)
end ActualChannels

#print axioms pure_complement_positive
#print axioms pure_sandwich
#print axioms pure_fidelity_upper
#print axioms unit_pure_fidelity_exact
#print axioms quantum_zero_tolerance_iff_exact
#print axioms unit_fidelity_all_operators
#print axioms unit_fidelity_actual_basis_output
end SixBirdsBH.Decoding.Counting.Fidelity
