import SixBirdsBH.Recovery.StabilizerProjector
import SixBirdsBH.Recovery.PauliCommutation

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

local instance instOrthogonalSupportFintype (word : List (CliffordGate (R ⊕ B))) : Fintype (coefficientSupport word) := Fintype.ofFinite _

/-- The actual reduced zero-input Clifford density and any radiation Pauli
translate are equal or have zero operator product. No spectrum/projector or
syndrome-separation predicate is accepted as an input. -/
theorem stabilizer_pauli_equal_or_orthogonal (word : List (CliffordGate (R ⊕ B))) (p : Pauli R) :
    (stabilizerRadiation word).encode p.matrix p.isometry=stabilizerRadiation word ∨
      (stabilizerRadiation word).matrix*
        ((stabilizerRadiation word).encode p.matrix p.isometry).matrix=0 := by
  let ρ := stabilizerRadiation word
  let σ := ρ.encode p.matrix p.isometry
  have hu : p.matrixᴴ*p.matrix=1 := p.isometry
  by_cases hall : ∀ v : coefficientSupport word,
      p.matrix*supportMatrix word v*p.matrixᴴ=supportMatrix word v
  · left
    apply density_ext
    change p.matrix*ρ.matrix*p.matrixᴴ=ρ.matrix
    simp only [ρ,stabilizerRadiation_support_sum,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_sum,Matrix.sum_mul]
    simp_rw [hall]
  · right
    obtain ⟨v,hv⟩ := not_forall.mp hall
    have hc := pauli_commute_or_anticommute p
      (stabilizerFamily word (coefficientEquiv (R ⊕ B) v.val)).leftPart
    change p.matrix*supportMatrix word v=supportMatrix word v*p.matrix ∨
      p.matrix*supportMatrix word v=-(supportMatrix word v*p.matrix) at hc
    have hanti : p.matrix*supportMatrix word v=-(supportMatrix word v*p.matrix) := by
      rcases hc with hc | hc
      · have he : p.matrix*supportMatrix word v*p.matrixᴴ=supportMatrix word v := by
          rw [hc,Matrix.mul_assoc,mul_eq_one_comm.mp hu,Matrix.mul_one]
        exact (hv he).elim
      · exact hc
    have hrev : supportMatrix word v*p.matrix=-(p.matrix*supportMatrix word v) := by
      rw [hanti,neg_neg]
    have hs : supportMatrix word v*σ.matrix=-σ.matrix := by
      change supportMatrix word v*(p.matrix*ρ.matrix*p.matrixᴴ)=-(p.matrix*ρ.matrix*p.matrixᴴ)
      calc
        _ = (supportMatrix word v*p.matrix)*ρ.matrix*p.matrixᴴ := by noncomm_ring
        _ = -(p.matrix*(supportMatrix word v*ρ.matrix)*p.matrixᴴ) := by rw [hrev]; noncomm_ring
        _ = _ := by rw [supportMatrix_fixes_density]
    have he : ρ.matrix*σ.matrix=-(ρ.matrix*σ.matrix) := by
      calc
        _ = (ρ.matrix*supportMatrix word v)*σ.matrix := by rw [supportMatrix_density_commute]
        _ = ρ.matrix*(supportMatrix word v*σ.matrix) := by noncomm_ring
        _ = _ := by rw [hs,Matrix.mul_neg]
    change ρ.matrix*σ.matrix=0
    ext a b
    have hh := congrArg (fun M : CMatrix (Basis R) _ => M a b) he
    simp only [Matrix.neg_apply,Matrix.zero_apply] at *
    linear_combination (1/2 : ℂ)*hh

theorem stabilizer_translates_equal_or_orthogonal
    (word : List (CliffordGate (R ⊕ B))) (p q : Pauli R) :
    (stabilizerRadiation word).encode p.matrix p.isometry=
        (stabilizerRadiation word).encode q.matrix q.isometry ∨
      ((stabilizerRadiation word).encode p.matrix p.isometry).matrix*
        ((stabilizerRadiation word).encode q.matrix q.isometry).matrix=0 := by
  let ρ := stabilizerRadiation word
  let A := ρ.encode p.matrix p.isometry
  let C := ρ.encode q.matrix q.isometry
  have ha : p.matrix*A.matrix*p.matrixᴴ=ρ.matrix := pauli_double_conjugation p ρ.matrix
  have hc : p.matrix*C.matrix*p.matrixᴴ=(ρ.encode (p.multiply q).matrix (p.multiply q).isometry).matrix := by
    change p.matrix*(q.matrix*ρ.matrix*q.matrixᴴ)*p.matrixᴴ= _
    simp only [Density.encode,Pauli.multiply_matrix,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rcases stabilizer_pauli_equal_or_orthogonal word (p.multiply q) with h | h
  · left
    apply density_ext
    apply conjugate_injective p.matrix p.isometry
    change p.matrix*A.matrix*p.matrixᴴ=p.matrix*C.matrix*p.matrixᴴ
    rw [ha,hc,h]
  · right
    change A.matrix*C.matrix=0
    apply conjugate_injective p.matrix p.isometry
    have hu : p.matrixᴴ*p.matrix=1 := p.isometry
    calc
      _ = (p.matrix*A.matrix*p.matrixᴴ)*(p.matrix*C.matrix*p.matrixᴴ) := by
        symm
        calc
          _ = p.matrix*A.matrix*(p.matrixᴴ*p.matrix)*C.matrix*p.matrixᴴ := by noncomm_ring
          _ = _ := by rw [hu]; noncomm_ring
      _ = 0 := by rw [ha,hc]; exact h
      _ = p.matrix*0*p.matrixᴴ := by simp

end SixBirdsBH.Recovery
