import SixBirdsBH.Recovery.EqualOrOrthogonal

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]
local instance instSyndromeSupportFintype (word : List (CliffordGate (R ⊕ B))) : Fintype (coefficientSupport word) := Fintype.ofFinite _

theorem stabilizer_pauli_eq_iff_commutes (word : List (CliffordGate (R ⊕ B))) (p : Pauli R) :
    (stabilizerRadiation word).encode p.matrix p.isometry=stabilizerRadiation word ↔
      ∀ v : coefficientSupport word,p.matrix*supportMatrix word v=supportMatrix word v*p.matrix := by
  constructor
  · intro he v
    rcases pauli_commute_or_anticommute p
      (stabilizerFamily word (coefficientEquiv (R ⊕ B) v.val)).leftPart with hc | hc
    · exact hc
    · have hr : supportMatrix word v*p.matrix=-(p.matrix*supportMatrix word v) := by
        change p.matrix*supportMatrix word v=-(supportMatrix word v*p.matrix) at hc
        rw [hc,neg_neg]
      have hs : supportMatrix word v*((stabilizerRadiation word).encode p.matrix p.isometry).matrix=
          -((stabilizerRadiation word).encode p.matrix p.isometry).matrix := by
        change supportMatrix word v*(p.matrix*(stabilizerRadiation word).matrix*p.matrixᴴ)= _
        calc
          _ = (supportMatrix word v*p.matrix)*(stabilizerRadiation word).matrix*p.matrixᴴ := by noncomm_ring
          _ = -(p.matrix*(supportMatrix word v*(stabilizerRadiation word).matrix)*p.matrixᴴ) := by rw [hr]; noncomm_ring
          _ = _ := by rw [supportMatrix_fixes_density]; rfl
      rw [he,supportMatrix_fixes_density] at hs
      have ht := congrArg Matrix.trace hs
      simp only [Matrix.trace_neg,(stabilizerRadiation word).trace_one] at ht
      norm_num at ht
  · intro h
    apply density_ext
    change p.matrix*(stabilizerRadiation word).matrix*p.matrixᴴ=(stabilizerRadiation word).matrix
    have hc (v : coefficientSupport word) : p.matrix*supportMatrix word v*p.matrixᴴ=supportMatrix word v := by
      rw [h v,Matrix.mul_assoc,mul_eq_one_comm.mp p.isometry,Matrix.mul_one]
    simp only [stabilizerRadiation_support_sum,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_sum,Matrix.sum_mul]
    simp_rw [hc]

theorem stabilizer_translates_eq_iff_commutes (word : List (CliffordGate (R ⊕ B))) (p q : Pauli R) :
    (stabilizerRadiation word).encode p.matrix p.isometry=
        (stabilizerRadiation word).encode q.matrix q.isometry ↔
      ∀ v : coefficientSupport word,(p.multiply q).matrix*supportMatrix word v=
        supportMatrix word v*(p.multiply q).matrix := by
  rw [← stabilizer_pauli_eq_iff_commutes]
  have hc : p.matrix*((stabilizerRadiation word).encode q.matrix q.isometry).matrix*p.matrixᴴ=
      ((stabilizerRadiation word).encode (p.multiply q).matrix (p.multiply q).isometry).matrix := by
    simp only [Density.encode,Pauli.multiply_matrix,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  constructor
  · intro h
    apply density_ext
    rw [← hc,← h]
    exact pauli_double_conjugation p _
  · intro h
    apply density_ext
    apply conjugate_injective p.matrix p.isometry
    change p.matrix*((stabilizerRadiation word).encode p.matrix p.isometry).matrix*p.matrixᴴ=
      p.matrix*((stabilizerRadiation word).encode q.matrix q.isometry).matrix*p.matrixᴴ
    rw [hc,h]
    exact pauli_double_conjugation p _

end SixBirdsBH.Recovery
