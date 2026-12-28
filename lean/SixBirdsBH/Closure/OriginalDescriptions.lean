import SixBirdsBH.Closure.ClockDescriptions
import SixBirdsBH.Evaporation.ScheduleClock
import SixBirdsBH.Architecture.LocalAcquisition.Conditioning

/-! The tagged-clock description class on the ORIGINAL legal evaporation
source. Its spectral alphabet is the exact reached characteristic polynomial,
never a source label. Current radiation is the actual Hole/E-traced density.
The interpreter sees only the resulting profile; a supported physical setting
experiment returns each local-law bin. This is statistical provenance, not
one-shot acquisition of the spectrum/profile or a native setting-coin bill.
Other actual unitary source families use the same ClockDescriptions compiler;
their chronological source return is kept in the native evolution adapter. -/
noncomputable section

namespace SixBirdsBH.Closure.OriginalDescriptions

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Architecture
open SixBirdsBH.Closure.ClockDescriptions
attribute [local instance] Classical.propDecidable

variable {P E L : Type*} {n : ℕ}
  [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E] [Fintype L]
  {order : P ≃ Fin n}

abbrev Host (n : ℕ) (L : Type*) := EvaporationClock n × L

def radiation (S : LegalSchedule order) (rho : L → Density (Basis P × Basis E))
    (t : EvaporationClock n) : Host n L → Density (Basis (Radiation order t.val)) :=
  fun h => (S.atCut (rho h.2) t.val).marginalRight

abbrev Spectrum (S : LegalSchedule order) (rho : L → Density (Basis P × Basis E))
    (t : EvaporationClock n) : Type := ReachedSpectrum (radiation S rho t)

abbrev View (S : LegalSchedule order) (rho : L → Density (Basis P × Basis E)) (k N : ℕ) :=
  ClockView (fun t : EvaporationClock n => Radiation order t.val) (Spectrum S rho) k N

abbrev Code (S : LegalSchedule order) (rho : L → Density (Basis P × Basis E))
    (B : Type*) (k N : ℕ) :=
  ClockCode (fun t : EvaporationClock n => Radiation order t.val) (Spectrum S rho) B k N

def view (S : LegalSchedule order) (rho : L → Density (Basis P × Basis E))
    (k N : ℕ) (h : Host n L) : View S rho k N :=
  sourceClockView (radiation S rho) (fun t => reachedSpectralEncoding (radiation S rho t))
    Prod.fst k N h

/-- Exact common-source diagram at each original evaporation clock. -/
theorem original_profile (S : LegalSchedule order) (rho : L → Density (Basis P × Basis E))
    (k N : ℕ) (t : EvaporationClock n) (h : L) :
    view S rho k N (t,h) =
      ⟨t,((),(reachedSpectralEncoding (radiation S rho t)).key (t,h),
        localProfile k N (S.atCut (rho h) t.val).marginalRight)⟩ := rfl

theorem original_saturation {B : Type*} (S : LegalSchedule order)
    (rho : L → Density (Basis P × Basis E)) (k N : ℕ) (fallback : B) (q : Host n L → B) :
    (∃ code : Code S rho B k N,∀ h,run code (view S rho k N h)=q h) ↔
      ∀ h j,view S rho k N h=view S rho k N j → q h=q j :=
  implementable_iff_fiber (view S rho k N) fallback q

/-- Full current density equality cannot leave a hidden source-label
distinction in the faithful spectral code or the actual local bins. -/
theorem original_current_return (S : LegalSchedule order)
    (rho : L → Density (Basis P × Basis E)) (k N : ℕ) (t : EvaporationClock n)
    (h j : L) (he : (S.atCut (rho h) t.val).marginalRight=
      (S.atCut (rho j) t.val).marginalRight) :
    view S rho k N (t,h)=view S rho k N (t,j) := by
  apply congrArg (Sigma.mk t)
  exact same_current_same_exterior (radiation S rho t) (fun _ => ())
    (reachedSpectralEncoding (radiation S rho t)) (t,h) (t,j) rfl he

/-- The local field of the SAME profile is the bin of a supported conditional
law of the actual original measurement experiment. This neither supplies a
finite-shot exact-law oracle nor identifies binary and refined poststates. -/
theorem local_coordinate_from_actual_record (S : LegalSchedule order)
    (rho : L → Density (Basis P × Basis E)) (k N : ℕ) (t : EvaporationClock n) (h : L)
    (pi : FiniteLaw (LocalProbe (Radiation order t.val) k))
    (p : LocalProbe (Radiation order t.val) k) (hp : 0 < pi.mass p) :
    (view S rho k N (t,h)).2.2.2 p =
      probabilityBin N
        ((((LocalAcquisition.originalTaggedInstrument (E:=E) t.val pi).outcomeLaw
          (LocalAcquisition.originalTaggedInput S (rho h) t.val)).conditional
          Prod.fst (fun tag => FiniteLaw.point tag.2) p).mass true) :=
  (LocalAcquisition.original_actual_conditional_bin S (rho h) t.val pi p hp N).symm

#print axioms Host
#print axioms radiation
#print axioms Spectrum
#print axioms View
#print axioms Code
#print axioms view
#print axioms original_profile
#print axioms original_saturation
#print axioms original_current_return
#print axioms local_coordinate_from_actual_record

end SixBirdsBH.Closure.OriginalDescriptions
