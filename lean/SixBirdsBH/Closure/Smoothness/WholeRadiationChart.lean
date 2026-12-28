import SixBirdsBH.Closure.Smoothness.RawBareReadouts
import SixBirdsQGGR.Foundation.PartialTraceTransport

/-! The two-rail radiation writer lives at total number six, after the
one-particle transport. Its cutoff is unrelated to the exterior spectator.
The old signal, bad sectors and correlations have no support restriction. -/
noncomputable section
open scoped Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Closure.Smoothness.WholeRadiationChart
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling FilteredPortSource
open CalibratedBarePrefixes ThreeRealizations OrderedBareHistory
set_option synthInstance.maxSize 1300
set_option maxHeartbeats 1600000

variable {I J K M : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype M] [DecidableEq M]

structure Frame (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] where
  V : CMatrix J I
  iso : IsEncoding V

def Frame.push (A : Frame I J) (σ : Density I) := σ.encode A.V A.iso

def Frame.pair (A : Frame I J) (B : Frame K M) : Frame (I × K) (J × M) :=
  ⟨A.V ⊗ₖ B.V,local_product_isometry _ _ A.iso B.iso⟩

omit [DecidableEq J] in
theorem preserve (A : Frame I J) (σ : Density I) : purity (A.push σ) = purity σ := by
  let W := A.V
  have hw : Wᴴ * W = 1 := A.iso
  have he : (W*σ.matrix*Wᴴ)*(W*σ.matrix*Wᴴ) = W*(σ.matrix*σ.matrix)*Wᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hw,Matrix.one_mul]
  change ((W*σ.matrix*Wᴴ*(W*σ.matrix*Wᴴ)).trace).re = _
  rw [he,encoding_trace _ hw]
  rfl

abbrev Pair (n : ℕ) := Fin (n+7) × Fin (n+7)
abbrev Double (n : ℕ) := Pair n × Pair n
abbrev Late (n : ℕ) := (Double n × Pair n) × Pair n
abbrev Diary := (Flags × Qubit) × Qubit

def support (n : ℕ) : Fin 3 → Pair n :=
  ![(⟨6,by omega⟩,0),(0,⟨6,by omega⟩),(⟨3,by omega⟩,⟨3,by omega⟩)]

theorem spread (n : ℕ) : Function.Injective (support n) := by
  intro i j h
  have hm := congrArg (fun z => z.1.val) h
  fin_cases i <;> fin_cases j <;> first | rfl | simp [support] at hm

theorem six (n : ℕ) (i : Fin 3) : (support n i).1.val + (support n i).2.val = 6 := by
  fin_cases i <;> rfl

def c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
def logical : CMatrix (Fin 3) Qubit := fun i b =>
  if i = 2 then (if b = 1 then 1 else 0) else (if b = 0 then c else 0)

theorem half : star c * c = (1:ℂ)/2 := by
  have hr : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp [c,← sq,hr,one_div]

theorem logical_iso : IsEncoding logical := by
  have h : (starRingEnd ℂ) c * c = 1/2 := half
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [logical,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      Fin.sum_univ_three,h,show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]

def signal (n : ℕ) : Frame Qubit (Pair n) where
  V := basisEncoding (support n) * logical
  iso := by
    have h : (basisEncoding (support n))ᴴ * basisEncoding (support n) = 1 :=
      basisEncoding_isometry _ (spread n)
    rw [IsEncoding,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (basisEncoding _),h,Matrix.one_mul]
    exact logical_iso

def pair (n : ℕ) : Frame Flags (Double n) := (signal n).pair (signal n)
def diary (n : ℕ) : Frame Diary (Late n) := ((pair n).pair (signal n)).pair (signal n)
def initial (_n : ℕ) : Frame Unit Unit := ⟨1,by simp [IsEncoding]⟩

/-- At the late read keep both legs of D before the final trace.
No classical choice of flavor for the pure formation state is needed. -/
def joint (τ : Density Flags) (φ : Density Qubit) :=
  ((τ.tensor φ).tensor (bellDensity Qubit)).reindex
    (Equiv.prodAssoc (Flags × Qubit) Qubit Qubit).symm

theorem last_marginal (τ : Density Flags) (φ : Density Qubit) :
    (joint τ φ).marginalRight = (τ.tensor φ).tensor (bellDensity Qubit).marginalRight := by
  apply density_ext
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [joint,Density.tensor,Density.reindex,Density.marginalRight,
    partialTraceRight,Matrix.kroneckerMap_apply,mul_add]

theorem last_purity (τ : Density Flags) (φ : Density Qubit) (hφ : purity φ = 1) :
    purity (joint τ φ).marginalRight = purity τ / 2 := by
  rw [last_marginal,comparator_tensor,comparator_tensor,hφ,bellDensity_marginal]
  norm_num [maximallyMixed_purity,Qubit]
  ring

#print axioms preserve
#print axioms spread
#print axioms six
#print axioms half
#print axioms logical_iso
#print axioms signal
#print axioms last_marginal
#print axioms last_purity
