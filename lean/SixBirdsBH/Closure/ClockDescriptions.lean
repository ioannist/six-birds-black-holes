import SixBirdsBH.Architecture.ExteriorSaturation

/-! Clock-tagged saturation of the independently fixed exterior description
grammar. The radiation and faithful spectral-key types may vary with clock.
The interpreter receives ONLY the tagged profile, never a source label,
recognition source, island kernel, or extra hidden state. These are statistical
law coordinates, not a simultaneous or one-shot measurement of those laws.
No autonomous/Markovian closure or physical record-class completeness follows
from this description theorem; their temporal/instrument joins are separate. -/
noncomputable section

namespace SixBirdsBH.Closure.ClockDescriptions

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Architecture

variable {C : Type*} (W K : C → Type*)
  [∀ c, Fintype (W c)] [∀ c, DecidableEq (W c)]

/-- The genuine outer clock tag determines the radiation/key type; the
redundant inner clock is Unit. All original local-law bins are retained. -/
abbrev ClockView [Fintype C] (k N : ℕ) :=
  Σ c : C, ExteriorView Unit (K c) (W c) k N

/-- ONE family over the fixed finite clock alphabet, whose members are
actual accepted branch/return programs. No source predicate is a field. -/
abbrev ClockCode [Fintype C] (B : Type*) (k N : ℕ) :=
  ∀ c : C, ExteriorCode Unit (K c) (W c) B k N

variable {W K} [Fintype C] [DecidableEq C]
  [∀ c, Fintype (K c)] [∀ c, DecidableEq (K c)] {k N : ℕ}

def run {B : Type*} (code : ClockCode W K B k N) (v : ClockView W K k N) : B :=
  exteriorReadout (code v.1) v.2

/-- Construct a single clock-dispatching code for every finite-view map by
applying the accepted P35 compiler at each clock. The code is uniform over
all source inputs and its runtime argument is just the tagged profile. -/
theorem every_clock_map_has_code {B : Type*} (fallback : B)
    (f : ClockView W K k N → B) :
    ∃ code : ClockCode W K B k N, ∀ v, run code v = f v := by
  classical
  have hc : ∀ c : C, ∃ code : ExteriorCode Unit (K c) (W c) B k N,
      ∀ v, exteriorReadout code v = f ⟨c,v⟩ := by
    intro c
    exact every_exterior_map_has_code fallback (fun v => f ⟨c,v⟩)
  choose code hcode using hc
  refine ⟨code,?_⟩
  rintro ⟨c,v⟩
  exact hcode c v

/-- Exact saturation over the tagged-view fibers, with an explicit fallback
for unreached profiles. The unknown source index is not an interpreter input. -/
theorem implementable_iff_fiber {H B : Type*} (view : H → ClockView W K k N)
    (fallback : B) (q : H → B) :
    (∃ code : ClockCode W K B k N, ∀ h, run code (view h) = q h) ↔
      ∀ h j, view h = view j → q h = q j := by
  classical
  constructor
  · rintro ⟨code,hcode⟩ h j he
    rw [← hcode h,← hcode j,he]
  · intro hf
    let f : ClockView W K k N → B := fun v =>
      if hv : ∃ h, view h = v then q (Classical.choose hv) else fallback
    obtain ⟨code,hcode⟩ := every_clock_map_has_code fallback f
    refine ⟨code,fun h => ?_⟩
    rw [hcode]
    have hv : ∃ j, view j = view h := ⟨h,rfl⟩
    change (if hx : ∃ j, view j = view h then q (Classical.choose hx) else fallback) = q h
    rw [dif_pos hv]
    exact hf _ h (Classical.choose_spec hv)

/-- Boolean descriptions separate exactly the SAME tagged profiles,
including different clocks. No additional source information is admitted. -/
theorem all_boolean_codes_iff (v w : ClockView W K k N) :
    (∀ code : ClockCode W K Bool k N, run code v = run code w) ↔ v = w := by
  classical
  constructor
  · intro h
    obtain ⟨code,hcode⟩ := every_clock_map_has_code false
      (fun z : ClockView W K k N => decide (z = v))
    have he : decide (v = v) = decide (w = v) := by
      rw [← hcode v,← hcode w]
      exact h code
    have hw : w = v := by simpa using he.symm
    exact hw.symm
  · rintro rfl code
    rfl

/-- Source-family helper: only the clock and the actual clock-specific
radiation's faithful spectrum/local bins become runtime coordinates. The
source itself and its label occur only in this semantic provenance map. -/
def sourceClockView {H : Type*}
    (source : ∀ c : C, H → Density (Basis (W c)))
    (encoding : ∀ c : C, SpectralEncoding (K c) (source c)) (clock : H → C)
    (k N : ℕ) (h : H) : ClockView W K k N :=
  ⟨clock h,sourceExteriorView (source (clock h)) (fun _ => ())
    (encoding (clock h)) k N h⟩

theorem sourceClockView_clock {H : Type*}
    (source : ∀ c : C, H → Density (Basis (W c)))
    (encoding : ∀ c : C, SpectralEncoding (K c) (source c)) (clock : H → C)
    (k N : ℕ) (h : H) : (sourceClockView source encoding clock k N h).1 = clock h := rfl

theorem source_implementable_iff_fiber {H B : Type*}
    (source : ∀ c : C, H → Density (Basis (W c)))
    (encoding : ∀ c : C, SpectralEncoding (K c) (source c)) (clock : H → C)
    (fallback : B) (q : H → B) :
    (∃ code : ClockCode W K B k N, ∀ h,
      run code (sourceClockView source encoding clock k N h) = q h) ↔
    ∀ h j, sourceClockView source encoding clock k N h =
      sourceClockView source encoding clock k N j → q h = q j :=
  implementable_iff_fiber (sourceClockView source encoding clock k N) fallback q

theorem source_boolean_laws_iff {H : Type*}
    (source : ∀ c : C, H → Density (Basis (W c)))
    (encoding : ∀ c : C, SpectralEncoding (K c) (source c)) (clock : H → C)
    (h j : H) :
    (∀ code : ClockCode W K Bool k N,
      run code (sourceClockView source encoding clock k N h) =
        run code (sourceClockView source encoding clock k N j)) ↔
    sourceClockView source encoding clock k N h =
      sourceClockView source encoding clock k N j :=
  all_boolean_codes_iff _ _

#print axioms ClockView
#print axioms ClockCode
#print axioms run
#print axioms every_clock_map_has_code
#print axioms implementable_iff_fiber
#print axioms all_boolean_codes_iff
#print axioms sourceClockView
#print axioms sourceClockView_clock
#print axioms source_implementable_iff_fiber
#print axioms source_boolean_laws_iff

end SixBirdsBH.Closure.ClockDescriptions
