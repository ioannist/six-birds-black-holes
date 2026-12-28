import SixBirdsBH.Horizon.Quotients
import SixBirdsBH.Horizon.AreaExpectation

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Horizon
open SixBirdsQGGR SixBirdsBH.Evaporation
variable {K S : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
  [Fintype S] [DecidableEq S] [Nonempty S]

local instance currentQuotientFintype (sector : K → S) :
    Fintype (Quotient (horizonCurrentSetoid sector)) := Fintype.ofFinite _
local instance predictiveQuotientFintype (cap : ℕ) (sector : K → S) :
    Fintype (Quotient (horizonPredictiveSetoid cap sector)) := Fintype.ofFinite _
local instance currentQuotientDecEq (sector : K → S) :
    DecidableEq (Quotient (horizonCurrentSetoid sector)) := Classical.decEq _
local instance predictiveQuotientDecEq (cap : ℕ) (sector : K → S) :
    DecidableEq (Quotient (horizonPredictiveSetoid cap sector)) := Classical.decEq _

def horizonCurrentLabel (sector : K → S) : K → Quotient (horizonCurrentSetoid sector) :=
  Quotient.mk _
def horizonPredictiveLabel (cap : ℕ) (sector : K → S) :
    K → Quotient (horizonPredictiveSetoid cap sector) := Quotient.mk _

theorem horizon_current_label_iff (sector : K → S) (h j : K) :
    horizonCurrentLabel sector h=horizonCurrentLabel sector j ↔ sector h=sector j := by
  constructor
  · intro he
    exact (sector_native_current_iff sector h j).mp (Quotient.exact he)
  · intro he
    exact Quotient.sound ((sector_native_current_iff sector h j).mpr he)

theorem horizon_predictive_label_injective (cap : ℕ) (sector : K → S) :
    Function.Injective (horizonPredictiveLabel cap sector) := by
  intro h j he
  exact (sector_native_future_iff cap sector h j).mp (Quotient.exact he)

theorem fiber_volume_eq_of_same_fibers {H Q R : Type*} [Fintype H] [Nonempty H]
    [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (q : H → Q) (r : H → R) (he : ∀ h j,q h=q j ↔ r h=r j) :
    fiberVolume q=fiberVolume r := by
  classical
  unfold fiberVolume
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  congr 2
  unfold fiberCard
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,he j h]

theorem push_entropy_eq_of_same_fibers {H Q R : Type*} [Fintype H] [Nonempty H]
    [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]
    (μ : FiniteLaw H) (q : H → Q) (r : H → R) (he : ∀ h j,q h=q j ↔ r h=r j) :
    (μ.push q).entropy=(μ.push r).entropy := by
  unfold FiniteLaw.entropy
  rw [push_expectation,push_expectation]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  have hm : (μ.push q).mass (q h)=(μ.push r).mass (r h) := by
    unfold FiniteLaw.push
    apply Finset.sum_congr rfl
    intro j _
    simp only [he j h]
  rw [hm]

theorem horizon_current_entropy (sector : K → S) :
    ((FiniteLaw.uniform K).push (horizonCurrentLabel sector)).entropy=
      ((FiniteLaw.uniform K).push sector).entropy :=
  push_entropy_eq_of_same_fibers _ _ _ (horizon_current_label_iff sector)

theorem horizon_current_fiber_volume (sector : K → S) :
    fiberVolume (horizonCurrentLabel sector)=fiberVolume sector :=
  fiber_volume_eq_of_same_fibers _ _ (horizon_current_label_iff sector)

theorem horizon_predictive_fiber_volume (cap : ℕ) (sector : K → S) :
    fiberVolume (horizonPredictiveLabel cap sector)=0 :=
  fiber_volume_of_injective _ (horizon_predictive_label_injective cap sector)

/-- The original current and future experiment-law quotients, not assigned
sector/catalog labels, obey the T1 Shannon identity. Their identification
uses the actual common schedule's current and terminal-law returns. -/
theorem horizon_quotient_shannon (cap : ℕ) (sector : K → S) :
    ((FiniteLaw.uniform K).push (horizonPredictiveLabel cap sector)).entropy=
      ((FiniteLaw.uniform K).push (horizonCurrentLabel sector)).entropy+fiberVolume sector := by
  rw [horizon_current_entropy]
  exact predictive_shannon_split sector _ (horizon_predictive_label_injective cap sector)

/-- The F39 fiber-volume mixing difference, with both quotients returned
from actual observations. This is distinct from either Shannon entropy. -/
theorem horizon_mixing_area (cap : ℕ) (sector : K → S) :
    fiberVolume (horizonCurrentLabel sector)-fiberVolume (horizonPredictiveLabel cap sector)=
      (Matrix.trace (((1 : CMatrix K K) ⊗ₖ
        Matrix.diagonal (fun s => (Real.log (fiberCard sector s) : ℂ)))*
        (uniformSectorState sector).matrix)).re := by
  rw [horizon_current_fiber_volume,horizon_predictive_fiber_volume,sub_zero,
    encoded_area_expectation,Complex.ofReal_re]

theorem horizon_mixing_zero_iff (cap : ℕ) (sector : K → S) :
    fiberVolume (horizonCurrentLabel sector)-fiberVolume (horizonPredictiveLabel cap sector)=0 ↔
      Function.Injective (horizonForget cap sector) := by
  rw [horizon_current_fiber_volume,horizon_predictive_fiber_volume,sub_zero,
    fiber_volume_zero_iff_injective,horizon_forget_injective_iff]

end SixBirdsBH.Horizon
