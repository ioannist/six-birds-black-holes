import SixBirdsBH.Architecture.FewBodyProfile
import SixBirdsQGGR.Entropy.Rectangular
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {I K H : Type*} [Fintype I] [DecidableEq I]

/-- A spectral code returns the actual full characteristic polynomial and
cannot refine its fibers. Both directions matter: decoding alone could hide
extra source information in the code. Finiteness is an additional premise. -/
structure SpectralEncoding (K : Type*) (source : H → Density I) where
  key : H → K
  decode : K → Polynomial ℂ
  correct : ∀ h,decode (key h)=(source h).matrix.charpoly
  reflect : ∀ h k,(source h).matrix.charpoly=(source k).matrix.charpoly → key h=key k

theorem spectral_key_iff_charpoly (source : H → Density I) (e : SpectralEncoding K source)
    (h k : H) : e.key h=e.key k ↔ (source h).matrix.charpoly=(source k).matrix.charpoly := by
  constructor
  · intro he
    rw [← e.correct h,← e.correct k,he]
  · exact e.reflect h k

/-- Canonical, unrefined spectral alphabet of any fixed finite source family.
Its existence is semantic: no computable generic eigensolver or spectral
measurement cost is inferred from this finite-image construction. -/
abbrev ReachedSpectrum (source : H → Density I) :=
  Set.range (fun h => (source h).matrix.charpoly)

instance reachedSpectrumFintype [Fintype H] (source : H → Density I) :
    Fintype (ReachedSpectrum source) := (Set.finite_range (fun h => (source h).matrix.charpoly)).fintype

def reachedSpectralEncoding (source : H → Density I) : SpectralEncoding (ReachedSpectrum source) source where
  key h := ⟨(source h).matrix.charpoly,Set.mem_range_self h⟩
  decode := Subtype.val
  correct _ := rfl
  reflect _ _ he := Subtype.ext he

theorem spectral_encoding_spectrum (source : H → Density I) (e : SpectralEncoding K source)
    (h : H) (z : ℂ) : z∈spectrum ℂ (source h).matrix ↔ (e.decode (e.key h)).IsRoot z := by
  rw [e.correct]
  exact Matrix.mem_spectrum_iff_isRoot_charpoly

theorem basis_state_charpoly (b : I) :
    (basisState b).matrix.charpoly=Polynomial.X^(Fintype.card I)-Polynomial.X^(Fintype.card I-1) := by
  change (Matrix.vecMulVec (fun i => if i=b then (1 : ℂ) else 0)
    (star (fun i => if i=b then (1 : ℂ) else 0))).charpoly=_
  rw [Matrix.charpoly_vecMulVec]
  simp [dotProduct]

theorem density_encoding_charpoly (ρ : Density I) (U : CMatrix I I) (hU : IsEncoding U) :
    (ρ.encode U hU).matrix.charpoly=ρ.matrix.charpoly := by
  change (U*ρ.matrix*Uᴴ).charpoly=_
  rw [charpoly_encoding U hU,Nat.sub_self,pow_zero,one_mul]

end SixBirdsBH.Architecture
