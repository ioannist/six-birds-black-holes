import SixBirdsBH.Horizon.SharedNative
import SixBirdsBH.Horizon.QuotientEntropy
import SixBirdsBH.Horizon.Refinement
import SixBirdsBH.Horizon.Dimensions
import SixBirdsBH.Horizon.PredictionReturns
import SixBirdsBH.Horizon.Sufficiency

/-! Finite Dictionary T1 assembly. Current and future quotients are defined
by actual experiment laws. The log-dimension observable is central for the
entire shared-center code, while its expectation uses H1's uniform catalog.
No physical area law, semiclassical geometry or gravity follows here. -/
noncomputable section
open scoped BigOperators Matrix
namespace SixBirdsBH.Dictionary
open SixBirdsQGGR SixBirdsBH.Horizon SixBirdsBH.Evaporation

private instance sigmaNonempty {A : Type*} [Nonempty A] {F : A → Type*}
    [∀ a, Nonempty (F a)] : Nonempty ((a : A) × F a) := by
  let a : A := Classical.choice inferInstance
  exact ⟨⟨a,Classical.choice inferInstance⟩⟩

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
variable (I E : S → Type*) [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
  [∀ s, Fintype (E s)] [∀ s, DecidableEq (E s)]
  [∀ s, Nonempty (I s)] [∀ s, Nonempty (E s)]

local instance currentFinite (q : SharedInterior I → SharedExterior E) :
    Fintype (Quotient (horizonCurrentSetoid q)) := Fintype.ofFinite _
local instance futureFinite (cap : ℕ) (q : SharedInterior I → SharedExterior E) :
    Fintype (Quotient (horizonPredictiveSetoid cap q)) := Fintype.ofFinite _
local instance currentDecEq (q : SharedInterior I → SharedExterior E) :
    DecidableEq (Quotient (horizonCurrentSetoid q)) := Classical.decEq _
local instance futureDecEq (cap : ℕ) (q : SharedInterior I → SharedExterior E) :
    DecidableEq (Quotient (horizonPredictiveSetoid cap q)) := Classical.decEq _

/-- The original T1 entropy return on actual native observation quotients
and the correct central dimension representative for arbitrary exterior blocks. -/
theorem native_horizon_entropy_area (cap : ℕ) (e₀ : ∀ s,E s) :
    ((FiniteLaw.uniform (SharedInterior I)).push
      (horizonPredictiveLabel cap (sharedNativeSector I E e₀))).entropy=
    ((FiniteLaw.uniform (SharedInterior I)).push
      (horizonCurrentLabel (sharedNativeSector I E e₀))).entropy+
      (Matrix.trace (sharedNativeLogDimension I E*
        (nativeUniformCurrent (sharedNativeSector I E e₀)).matrix)).re := by
  rw [shared_native_uniform_dimension_expectation,Complex.ofReal_re]
  exact horizon_quotient_shannon cap _

theorem native_horizon_sector_probability (e₀ : ∀ s,E s) (s : S) :
    ((FiniteLaw.uniform (SharedInterior I)).push (sharedNativeSector I E e₀)).mass ⟨s,e₀ s⟩=
      (Fintype.card (I s) : ℝ)/(Fintype.card (SharedInterior I) : ℝ) := by
  rw [uniform_push_mass]
  have hf := shared_native_fiber_card I E e₀
    (⟨s,Classical.choice inferInstance⟩ : SharedInterior I)
  change fiberCard (sharedNativeSector I E e₀) ⟨s,e₀ s⟩=Fintype.card (I s) at hf
  rw [hf]

theorem native_horizon_weighted_dimension (e₀ : ∀ s,E s) :
    fiberVolume (sharedNativeSector I E e₀)=
      ∑ s,(Fintype.card (I s) : ℝ)/(Fintype.card (SharedInterior I) : ℝ)*
        Real.log (Fintype.card (I s)) := by
  unfold fiberVolume
  simp_rw [shared_native_fiber_card]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- The observed quotient's entropy is H(p_sector), not hidden volume or
per-input radiation entanglement entropy. Fixed exterior data add no label. -/
theorem native_horizon_current_shannon (e₀ : ∀ s,E s) :
    ((FiniteLaw.uniform (SharedInterior I)).push
      (horizonCurrentLabel (sharedNativeSector I E e₀))).entropy=
    ((FiniteLaw.uniform (SharedInterior I)).push
      (fun x : SharedInterior I => x.1)).entropy := by
  rw [horizon_current_entropy]
  exact push_entropy_eq_of_same_fibers _ _ _ (shared_native_sector_eq_iff I E e₀)

end SixBirdsBH.Dictionary
