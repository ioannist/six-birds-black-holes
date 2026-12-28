import SixBirdsBH.Horizon.NativeSchedule
import SixBirdsBH.Horizon.AreaExpectation

/-! The abstract sector exterior is embedded into actual one-hot radiation.
Dimension-observable expectations are taken on the average of the original
moving-cut densities. They are not radiation entropy or a physical area law. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Horizon
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Actual one-hot encoding, with the other computational words left unused. -/
def oneHotEncoding : CMatrix (Basis S) S :=
  fun b s => if b=oneHotBasis s then 1 else 0

theorem one_hot_encoding_isometry : IsEncoding (oneHotEncoding (S:=S)) := by
  ext s t
  by_cases hst : s=t
  · subst t
    simp [IsEncoding,oneHotEncoding,Matrix.mul_apply,Matrix.conjTranspose_apply,
      ite_mul,mul_ite,Matrix.one_apply]
  · have hh : oneHotBasis s≠oneHotBasis t := fun he => hst (one_hot_basis_injective he)
    simp [IsEncoding,oneHotEncoding,Matrix.mul_apply,Matrix.conjTranspose_apply,
      ite_mul,mul_ite,Matrix.one_apply,hst,hh,Ne.symm hh]

/-- Basis-state encoding entries for a genuinely rectangular isometry. -/
theorem rectangular_basis_encoded_matrix {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (s : I) (U : CMatrix J I) (hU : IsEncoding U) (a b : J) :
    ((basisState s).encode U hU).matrix a b=U a s*star (U b s) := by
  simp [basisState,Density.encode,Density.pure,Matrix.vecMulVec,
    Matrix.mul_apply,Matrix.conjTranspose_apply,mul_ite,ite_mul]

/-- Full density return, rather than only an expectation-value equality. -/
theorem one_hot_encoded_basis (s : S) :
    (basisState s).encode oneHotEncoding one_hot_encoding_isometry=
      basisState (oneHotBasis s) := by
  apply density_ext
  ext a b
  rw [rectangular_basis_encoded_matrix]
  simp [oneHotEncoding,basisState,Density.pure,Matrix.vecMulVec]

/-- Zero extension defines the observable on every physical basis word. -/
def nativeSectorValue (f : S → ℂ) (b : Basis S) : ℂ :=
  ∑ s,if b=oneHotBasis s then f s else 0

def nativeSectorOperator (f : S → ℂ) : CMatrix (Basis S) (Basis S) :=
  Matrix.diagonal (nativeSectorValue f)

theorem native_sector_value_one_hot (f : S → ℂ) (s : S) :
    nativeSectorValue f (oneHotBasis s)=f s := by
  simp [nativeSectorValue,(one_hot_basis_injective (T:=S)).eq_iff]

theorem native_sector_value_off_code (f : S → ℂ) (b : Basis S)
    (hb : ∀ s,b≠oneHotBasis s) : nativeSectorValue f b=0 := by
  simp [nativeSectorValue,hb]

/-- Central logical sector readouts have an explicit operator representative
on actual radiation, including the declared log-dimension readout. -/
theorem native_sector_operator_compression (f : S → ℂ) :
    (oneHotEncoding (S:=S))ᴴ*nativeSectorOperator f*oneHotEncoding=Matrix.diagonal f := by
  ext s t
  by_cases hst : s=t
  · subst t
    simp [oneHotEncoding,nativeSectorOperator,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.diagonal_apply,ite_mul,mul_ite,native_sector_value_one_hot]
  · have hh : oneHotBasis s≠oneHotBasis t := fun he => hst (one_hot_basis_injective he)
    simp [oneHotEncoding,nativeSectorOperator,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.diagonal_apply,ite_mul,mul_ite,hst,hh,Ne.symm hh]

variable {H : Type*} [Fintype H] [DecidableEq H] [Nonempty S]

/-- The abstract sector-code exterior returns to the actual sector-first cut;
S and the whole physical register Basis S are distinct carriers. -/
theorem native_sector_exterior_return (q : H → S) (h : H) :
    sectorCurrentRadiation q h=
      (sectorExterior q h).encode oneHotEncoding one_hot_encoding_isometry := by
  rw [sector_current_radiation_return,sector_exterior_basis,one_hot_encoded_basis]

theorem native_sector_catalog_expectation (q : H → S) (f : S → ℂ) (h : H) :
    Matrix.trace (nativeSectorOperator f*(sectorCurrentRadiation q h).matrix)=f (q h) := by
  rw [sector_current_radiation_return]
  simp [nativeSectorOperator,basisState,Density.pure,Matrix.vecMulVec,
    Matrix.trace,Matrix.mul_apply,Matrix.diagonal_apply,native_sector_value_one_hot,
    ite_mul,mul_ite]

variable [Nonempty H]

/-- Log fiber dimension on physical radiation, zero on unused words.
No geometric-area normalization or physical area law is assumed. -/
def nativeLogFiberArea (q : H → S) : CMatrix (Basis S) (Basis S) :=
  nativeSectorOperator (fun s => (Real.log (fiberCard q s) : ℂ))

theorem native_log_fiber_area_compression (q : H → S) :
    (oneHotEncoding (S:=S))ᴴ*nativeLogFiberArea q*oneHotEncoding=
      Matrix.diagonal (fun s => (Real.log (fiberCard q s) : ℂ)) :=
  native_sector_operator_compression _

/-- Average the actual moving-cut densities. The source index is averaged,
and is not inserted into an experimental observation record. -/
def nativeUniformCurrent (q : H → S) : Density (Basis S) where
  matrix := (Fintype.card H : ℝ)⁻¹ • ∑ h,(sectorCurrentRadiation q h).matrix
  positive := (Matrix.posSemidef_sum _ (fun h _ => (sectorCurrentRadiation q h).positive)).smul
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  trace_one := by
    have hn : (Fintype.card H : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    simp [Matrix.trace_smul,Matrix.trace_sum,Density.trace_one,Complex.real_smul,
      Complex.ofReal_inv,Complex.ofReal_natCast,hn]

/-- Equality on the full actual current density, with no new declared prior. -/
theorem native_uniform_current_average (q : H → S) :
    (nativeUniformCurrent q).matrix=
      (Fintype.card H : ℝ)⁻¹ • ∑ h,(sectorCurrentRadiation q h).matrix := rfl

/-- Expectation of the explicit physical dimension observable on the original
uniform averaged radiation returns precisely the finite fiber volume. -/
theorem native_uniform_area_expectation (q : H → S) :
    Matrix.trace (nativeLogFiberArea q*(nativeUniformCurrent q).matrix)=(fiberVolume q : ℂ) := by
  change Matrix.trace (nativeLogFiberArea q*
    ((Fintype.card H : ℝ)⁻¹ • ∑ h,(sectorCurrentRadiation q h).matrix))=_
  rw [Matrix.mul_smul,Matrix.trace_smul]
  simp only [Finset.mul_sum,Matrix.trace_sum]
  simp_rw [nativeLogFiberArea,native_sector_catalog_expectation]
  simp [Complex.real_smul,fiberVolume,Complex.ofReal_mul,Complex.ofReal_sum]

/-- Shannon entropy and the physical log-dimension expectation are separate
summands; neither is identified with radiation Renyi entropy. -/
theorem native_shannon_area_return (q : H → S) :
    (FiniteLaw.uniform H).entropy=((FiniteLaw.uniform H).push q).entropy+
      (Matrix.trace (nativeLogFiberArea q*(nativeUniformCurrent q).matrix)).re := by
  rw [native_uniform_area_expectation,Complex.ofReal_re]
  exact uniform_fiber_shannon q

end SixBirdsBH.Horizon
