import SixBirdsBH.Closure.Smoothness.ProtectedChartReturn

/-! The three chronological strokes of the isolated material export.
Q and P are the central receiver, a and b the loaded detached pair.
After the rotations the old central input is in the remainder. -/
noncomputable section
namespace SixBirdsBH.Closure.Smoothness.DetachedExport
open ProtectedSlots ProtectedModes
set_option synthInstance.maxSize 1024

variable {L : Type} [AddCommGroup L]
abbrev Phase (L : Type) := L × L × L × L
def qa (z : Phase L) : Phase L := (z.1,z.2.1 - z.2.2.1,z.2.2.1,z.2.2.2 - z.1)
def pb (z : Phase L) : Phase L := (z.1 + z.2.2.2,z.2.1,z.2.2.1 + z.2.1,z.2.2.2)
def exportRows (z : Phase L) := qa (pb (qa z))

theorem three (Q P a b : L) : exportRows (Q,P,a,b) = (b,-a,P,-Q) := by
  simp only [exportRows,qa,pb,Prod.mk.injEq]
  exact ⟨by abel,by abel,by abel,by abel⟩

theorem relabel (Q P a b : L) :
    let w := exportRows (Q,P,a,b)
    exportRows (a,b,Q,P) = (w.2.2.1,w.2.2.2,w.1,w.2.1) := by
  simp [three]

variable {H G F : Type} [Module ℂ L] [AddCommGroup H] [Module ℂ H]
    [AddCommGroup G] [Module ℂ G]

abbrev Rail (F G : Type) [AddCommGroup G] [Module ℂ G] := Mode F → G →ₗ[ℂ] G

/-- All four field rows of the ideal strokes in the interacting frame.
The comparison with real finite variance probes is priced separately. -/
structure Strokes (V : G →ₗ[ℂ] L) (q p : Rows F G) where
  Q : Rail F G
  P : Rail F G
  centerQ : Rail F L
  centerP : Rail F L
  spentQ : Rail F L
  spentP : Rail F L
  replayQ : Rail F L
  replayP : Rail F L
  motion : ∀ i u, (centerQ i (V u),centerP i (V u),spentQ i (V u),spentP i (V u)) =
    exportRows (V (Q i u),V (P i u),V (q true i u),V (p true i u))
  replay : ∀ i u, V (q false i u) = replayQ i (V u) ∧ V (p false i u) = replayP i (V u)

variable {V : G →ₗ[ℂ] L} {q p : Rows F G} (s : Strokes V q p)

/-- A phase compensation on the intrinsic cell, and the unchanged replay. -/
def first : Rows F L
  | true => -s.centerP
  | false => s.replayQ

def second : Rows F L
  | true => s.centerQ
  | false => s.replayP

theorem arriving (i : Mode F) (u : G) :
    V (q true i u) = first s true i (V u) ∧ V (p true i u) = second s true i (V u) ∧
    s.spentQ i (V u) = V (s.P i u) ∧ s.spentP i (V u) = -V (s.Q i u) := by
  have h := s.motion i u
  simp only [three,Prod.mk.injEq] at h
  simp only [first,second,Pi.neg_apply,LinearMap.neg_apply,h.2.1,neg_neg,h.1,
    h.2.2.1,h.2.2.2,and_self]

include s in
theorem compose (U : H →ₗ[ℂ] G) (a b : Rows F H)
    (ha : swapRows U a q) (hb : swapRows U b p) :
    swapRows (V.comp U) a (first s) ∧ swapRows (V.comp U) b (second s) := by
  constructor
  · intro j i u
    rw [LinearMap.comp_apply,ha]
    cases j
    · exact (arriving s i (U u)).1
    · exact (s.replay i (U u)).1
  · intro j i u
    rw [LinearMap.comp_apply,hb]
    cases j
    · exact (arriving s i (U u)).2.1
    · exact (s.replay i (U u)).2

theorem holder (U : H →ₗ[ℂ] G) (A : Holder → H →ₗ[ℂ] H)
    (B : Holder → G →ₗ[ℂ] G) (C : Holder → L →ₗ[ℂ] L)
    (hu : ∀ t u, U (A t u) = B t (U u)) (hv : ∀ t v, V (B t v) = C t (V v)) :
    ∀ t u, (V.comp U) (A t u) = C t (V.comp U u) := by
  intro t u
  simp only [LinearMap.comp_apply,hu,hv]

#print axioms three
#print axioms relabel
#print axioms arriving
#print axioms compose
#print axioms holder
