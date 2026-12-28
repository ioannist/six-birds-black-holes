import SixBirdsBH.Horizon.NativeSchedule

noncomputable section
namespace SixBirdsBH.Horizon
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Architecture
variable {K S : Type*} [Fintype K] [DecidableEq K] [Fintype S] [DecidableEq S] [Nonempty S]

/-- Current equivalence is defined by the actual moving-cut radiation. -/
def horizonCurrentSetoid (sector : K → S) : Setoid K where
  r h j := sectorCurrentRadiation sector h=sectorCurrentRadiation sector j
  iseqv := ⟨fun _ => rfl,fun h => h.symm,fun h g => h.trans g⟩

def horizonPredictiveSetoid (cap : ℕ) (sector : K → S) : Setoid K :=
  predictiveSetoid cap (sectorSchedule sector) (sectorInitial (S:=S))

/-- The predictive quotient is identified only after actual terminal-law
separation is proved. Its input is the independent experiment-law quotient. -/
def horizonPredictiveEquiv (cap : ℕ) (sector : K → S) :
    Quotient (horizonPredictiveSetoid cap sector) ≃ K where
  toFun := Quotient.lift id (fun h j he => (sector_native_future_iff cap sector h j).mp he)
  invFun h := Quotient.mk _ h
  left_inv q := by induction q using Quotient.inductionOn; rfl
  right_inv _ := rfl

def horizonCurrentEquiv (sector : K → S) :
    Quotient (horizonCurrentSetoid sector) ≃ Set.range sector where
  toFun := Quotient.lift (fun h => ⟨sector h,Set.mem_range_self h⟩)
    (fun h j he => Subtype.ext ((sector_native_current_iff sector h j).mp he))
  invFun y := Quotient.mk _ (Classical.choose y.property)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | _ h =>
      apply Quotient.sound
      exact (sector_native_current_iff sector _ h).mpr (Classical.choose_spec (Set.mem_range_self (f:=sector) h))
  right_inv y := Subtype.ext (Classical.choose_spec y.property)

/-- Forgetting future distinctions returns the actual current quotient. -/
def horizonForget (cap : ℕ) (sector : K → S) :
    Quotient (horizonPredictiveSetoid cap sector) → Quotient (horizonCurrentSetoid sector) :=
  Quotient.map id (fun h j he => by
    have hh := (sector_native_future_iff cap sector h j).mp he
    subst j
    rfl)

theorem horizon_forget_surjective (cap : ℕ) (sector : K → S) :
    Function.Surjective (horizonForget cap sector) := by
  intro y
  induction y using Quotient.inductionOn with
  | _ h => exact ⟨Quotient.mk _ h,rfl⟩

theorem horizon_forget_injective_iff (cap : ℕ) (sector : K → S) :
    Function.Injective (horizonForget cap sector) ↔ Function.Injective sector := by
  constructor
  · intro hf h j he
    have hc : (Quotient.mk (horizonCurrentSetoid sector) h)=Quotient.mk _ j :=
      Quotient.sound ((sector_native_current_iff sector h j).mpr he)
    have hp := @hf (Quotient.mk _ h) (Quotient.mk _ j) hc
    exact (sector_native_future_iff cap sector h j).mp (Quotient.exact hp)
  · intro hs x y
    induction x using Quotient.inductionOn with
    | _ h =>
      induction y using Quotient.inductionOn with
      | _ j =>
        intro he
        have hc := Quotient.exact he
        have hh := hs ((sector_native_current_iff sector h j).mp hc)
        subst j
        rfl

/-- Strictness is an actual same-current/different-future pair, rather than
a dimension assertion on the full quantum-state carrier. -/
theorem horizon_forget_strict_iff (cap : ℕ) (sector : K → S) :
    ¬Function.Injective (horizonForget cap sector) ↔
      ∃ h j,sectorCurrentRadiation sector h=sectorCurrentRadiation sector j ∧
        ¬TerminalLawEq cap (sectorSchedule sector) (sectorInitial (S:=S) h) (sectorInitial (S:=S) j) := by
  rw [horizon_forget_injective_iff]
  simp only [sector_native_current_iff,sector_native_future_iff,Function.Injective,not_forall,
    exists_prop]

/-- Every future-sufficient source description has a unique return to the
catalog on its reached image. This is semantic minimality, not an efficient
decoder supplied with an unmeasured source label. -/
theorem horizon_future_minimal {Q : Type*} (cap : ℕ) (sector : K → S) (s : K → Q)
    (hs : ∀ h j,s h=s j → TerminalLawEq cap (sectorSchedule sector)
      (sectorInitial (S:=S) h) (sectorInitial (S:=S) j)) :
    ∃! f : Set.range s → K,∀ h,f ⟨s h,Set.mem_range_self h⟩=h := by
  have hinj : Function.Injective s := fun h j he => (sector_native_future_iff cap sector h j).mp (hs h j he)
  let f : Set.range s → K := fun y => Classical.choose y.property
  have hf (h : K) : f ⟨s h,Set.mem_range_self h⟩=h :=
    hinj (Classical.choose_spec (Set.mem_range_self (f:=s) h))
  refine ⟨f,hf,?_⟩
  intro g hg
  funext y
  obtain ⟨h,he⟩ := y.property
  have hy : (⟨s h,Set.mem_range_self h⟩ : Set.range s)=y := Subtype.ext he
  rw [← hy,hg,hf]

end SixBirdsBH.Horizon
