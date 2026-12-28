import SixBirdsBH.Evaporation.PauliMatrix
import SixBirdsBH.Information.DeterministicDeficit

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder ENNReal

namespace SixBirdsBH.Evaporation
open SixBirdsQGGR
variable {R B : Type*} [Fintype R] [DecidableEq R] [Fintype B] [DecidableEq B]

abbrev JointBasis (R B : Type*) := Basis R × Basis B

/-- The usual matrix normalizer definition of a Clifford: a genuine isometry
normalizing the complete tensor Pauli family. No state, entropy or lens occurs
in this predicate. Recognizing compiled gate words is a separate obligation. -/
def IsClifford (U : CMatrix (JointBasis R B) (JointBasis R B)) : Prop :=
  IsEncoding U ∧ ∀ p : CutPauli R B, ∃ p' : CutPauli R B, U*p.matrix*Uᴴ=p'.matrix

theorem identity_isClifford : IsClifford (1 : CMatrix (JointBasis R B) (JointBasis R B)) := by
  constructor
  · simp [IsEncoding]
  · intro p
    exact ⟨p, by simp⟩

theorem isClifford_mul (U V : CMatrix (JointBasis R B) (JointBasis R B))
    (hU : IsClifford U) (hV : IsClifford V) : IsClifford (U*V) := by
  constructor
  · have hUU : Uᴴ*U=1 := hU.1
    have hVV : Vᴴ*V=1 := hV.1
    change (U*V)ᴴ*(U*V)=1
    rw [Matrix.conjTranspose_mul]
    calc
      _ = Vᴴ*(Uᴴ*U)*V := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUU, Matrix.mul_one, hVV]
  · intro p
    obtain ⟨p',hp'⟩ := hV.2 p
    obtain ⟨p'',hp''⟩ := hU.2 p'
    refine ⟨p'', ?_⟩
    calc
      _ = U*(V*p.matrix*Vᴴ)*Uᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = p''.matrix := by rw [hp',hp'']

def evolvedCatalog (ρ : Density (JointBasis R B))
    (U : CMatrix (JointBasis R B) (JointBasis R B)) (hU : IsEncoding U)
    (p : CutPauli R B) : Density (JointBasis R B) :=
  (ρ.encode p.matrix p.isometry).encode U hU

theorem normalizer_intertwines (U : CMatrix (JointBasis R B) (JointBasis R B))
    (hU : IsEncoding U) (p p' : CutPauli R B)
    (h : U*p.matrix*Uᴴ=p'.matrix) : U*p.matrix=p'.matrix*U := by
  have he := congrArg (fun M => M*U) h
  have hUU : Uᴴ*U=1 := hU
  simpa only [Matrix.mul_assoc, hUU, Matrix.mul_one] using he

theorem evolvedCatalog_conjugate (ρ : Density (JointBasis R B))
    (U : CMatrix (JointBasis R B) (JointBasis R B)) (hU : IsEncoding U)
    (p p' : CutPauli R B) (h : U*p.matrix*Uᴴ=p'.matrix) :
    (evolvedCatalog ρ U hU p).matrix =
      p'.matrix*(ρ.encode U hU).matrix*p'.matrixᴴ := by
  change U*(p.matrix*ρ.matrix*p.matrixᴴ)*Uᴴ =
    p'.matrix*(U*ρ.matrix*Uᴴ)*p'.matrixᴴ
  calc
    _ = (U*p.matrix)*ρ.matrix*(U*p.matrix)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (p'.matrix*U)*ρ.matrix*(p'.matrix*U)ᴴ := by
      rw [normalizer_intertwines U hU p p' h]
    _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Actual reduced densities differ by a radiation-only Pauli conjugation.
The initial density can be mixed or entangled with the traced complement. -/
theorem evolvedCatalog_marginal (ρ : Density (JointBasis R B))
    (U : CMatrix (JointBasis R B) (JointBasis R B)) (hU : IsEncoding U)
    (p p' : CutPauli R B) (h : U*p.matrix*Uᴴ=p'.matrix) :
    (evolvedCatalog ρ U hU p).marginalRight.matrix =
      p'.radiation.matrix*(ρ.encode U hU).marginalRight.matrix*p'.radiation.matrixᴴ := by
  change partialTraceRight (evolvedCatalog ρ U hU p).matrix = _
  rw [evolvedCatalog_conjugate ρ U hU p p' h]
  exact partialTraceRight_local_isometry p'.radiation.matrix p'.complement.matrix
    p'.complement.isometry (ρ.encode U hU).matrix

theorem pauli_catalog_charpoly (ρ : Density (JointBasis R B))
    (U : CMatrix (JointBasis R B) (JointBasis R B)) (hU : IsClifford U)
    (p : CutPauli R B) :
    (evolvedCatalog ρ U hU.1 p).marginalRight.matrix.charpoly =
      (ρ.encode U hU.1).marginalRight.matrix.charpoly := by
  obtain ⟨p',hp'⟩ := hU.2 p
  rw [evolvedCatalog_marginal ρ U hU.1 p p' hp',
    charpoly_encoding p'.radiation.matrix p'.radiation.isometry]
  simp

theorem pauli_catalog_renyi (ρ : Density (JointBasis R B))
    (U : CMatrix (JointBasis R B) (JointBasis R B)) (hU : IsClifford U)
    (p : CutPauli R B) (order : ℝ) (horder : 0 < order) :
    renyiEntropy order (evolvedCatalog ρ U hU.1 p).marginalRight.matrix =
      renyiEntropy order (ρ.encode U hU.1).marginalRight.matrix := by
  obtain ⟨p',hp'⟩ := hU.2 p
  rw [evolvedCatalog_marginal ρ U hU.1 p p' hp']
  exact renyiEntropy_isometry order horder p'.radiation.matrix p'.radiation.isometry
    (ρ.encode U hU.1).marginalRight.matrix (ρ.encode U hU.1).marginalRight.positive.isHermitian

def renyiTwoBits {I : Type*} [Fintype I] [DecidableEq I] (ρ : Density I) : ℝ :=
  renyiEntropy 2 ρ.matrix / Real.log 2

theorem powerMoment_two_eq_purity {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) : powerMoment 2 ρ.matrix = (Matrix.trace (ρ.matrix*ρ.matrix)).re := by
  unfold powerMoment
  simp_rw [show (fun x : ℝ => x ^ (2 : ℝ)) = (fun x : ℝ => x ^ (2 : ℕ)) by
    funext x; exact Real.rpow_natCast x 2]
  rw [cfc_pow_id ρ.matrix 2 (show IsSelfAdjoint ρ.matrix from ρ.positive.isHermitian), pow_two]

/-- Return from the intrinsic spectral definition to the ordinary-trace
purity used by the exact simulator. This is not a supplied spectrum formula. -/
theorem renyiTwoBits_eq_purity {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Density I) :
    renyiTwoBits ρ = -Real.log ((Matrix.trace (ρ.matrix*ρ.matrix)).re) / Real.log 2 := by
  norm_num [renyiTwoBits, renyiEntropy, powerMoment_two_eq_purity ρ]
  ring

theorem pauli_catalog_renyiTwoBits (ρ : Density (JointBasis R B))
    (U : CMatrix (JointBasis R B) (JointBasis R B)) (hU : IsClifford U)
    (p : CutPauli R B) :
    renyiTwoBits (evolvedCatalog ρ U hU.1 p).marginalRight =
      renyiTwoBits (ρ.encode U hU.1).marginalRight := by
  unfold renyiTwoBits
  rw [pauli_catalog_renyi ρ U hU p 2 (by norm_num)]

/-- Any deterministic rounding or spectral re-encoding preserves the actual
matrix-derived catalog equality; this does not infer decodability of labels. -/
theorem pauli_catalog_rounded {A : Type*} (rounding : ℝ → A)
    (ρ : Density (JointBasis R B))
    (U : CMatrix (JointBasis R B) (JointBasis R B)) (hU : IsClifford U)
    (p : CutPauli R B) :
    rounding (renyiTwoBits (evolvedCatalog ρ U hU.1 p).marginalRight) =
      rounding (renyiTwoBits (ρ.encode U hU.1).marginalRight) := by
  rw [pauli_catalog_renyiTwoBits ρ U hU p]

end SixBirdsBH.Evaporation
