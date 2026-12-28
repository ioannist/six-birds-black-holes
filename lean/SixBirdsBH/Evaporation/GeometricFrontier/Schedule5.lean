import SixBirdsBH.Evaporation.GeometricFrontier.Schedule4

noncomputable section
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation

def fourToFive : Fin 4 ↪ Fin 5 where
  toFun q := ⟨q.val,by omega⟩
  inj' a b h := by apply Fin.ext; exact congrArg (fun q : Fin 5 => q.val) h

theorem pairWord_map {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (f : W ↪ V) (a b : W) (hab : a≠b) (w : List (CliffordGate Bool)) :
    (pairWord a b hab w).map (CliffordGate.map f) =
      pairWord (f a) (f b) (fun h => hab (f.injective h)) w := by
  unfold pairWord
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  cases g with
  | single s q => cases q <;> rfl
  | cx c t h => cases c <;> cases t <;> rfl

/-- Four-vertex geometry; deep-right acts at3 on current gamma3 and original blank4. -/
def networkSchedule5 (w0 wL wR wT : List (CliffordGate Bool)) : LegalSchedule (Equiv.refl (Fin 5)) where
  word t := if h0 : t.val=0 then
      pairStageWord t 0 2 (by decide) (by omega) (by omega) w0 ++
        pairStageWord t 0 1 (by decide) (by omega) (by omega) wL
    else if h2 : t.val=2 then pairStageWord t 2 3 (by decide) (by omega) (by omega) wR
    else if h3 : t.val=3 then pairStageWord t 3 4 (by decide) (by omega) (by omega) wT else []

def prefixWord5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ) :=
  if t≤3 then (prefixWord4 w0 wL wR t).map (CliffordGate.map fourToFive)
    else (fullWord4 w0 wL wR).map (CliffordGate.map fourToFive) ++ pairWord (3 : Fin 5) 4 (by decide) wT

theorem compiledStep5_zero (w0 wL wR wT : List (CliffordGate Bool)) :
    (networkSchedule5 w0 wL wR wT).compiledStep 0 =
      (rootLeftWord4 w0 wL).map (CliffordGate.map fourToFive) := by
  have h0 := pairStageWord_erase (0 : Fin 5) 0 2 (by decide) (by decide) (by decide) w0
  have hL := pairStageWord_erase (0 : Fin 5) 0 1 (by decide) (by decide) (by decide) wL
  simpa [LegalSchedule.compiledStep,networkSchedule5,rootLeftWord4,List.map_append,pairWord_map,fourToFive] using
    congrArg₂ List.append h0 hL

theorem compiledStep5_two (w0 wL wR wT : List (CliffordGate Bool)) :
    (networkSchedule5 w0 wL wR wT).compiledStep 2 =
      (pairWord (2 : Fin 4) 3 (by decide) wR).map (CliffordGate.map fourToFive) := by
  simpa [LegalSchedule.compiledStep,networkSchedule5,pairWord_map,fourToFive] using
    pairStageWord_erase (2 : Fin 5) 2 3 (by decide) (by decide) (by decide) wR

theorem compiledStep5_three (w0 wL wR wT : List (CliffordGate Bool)) :
    (networkSchedule5 w0 wL wR wT).compiledStep 3 = pairWord (3 : Fin 5) 4 (by decide) wT := by
  simpa [LegalSchedule.compiledStep,networkSchedule5] using
    pairStageWord_erase (3 : Fin 5) 3 4 (by decide) (by decide) (by decide) wT

theorem compiledStep5_one (w0 wL wR wT : List (CliffordGate Bool)) :
    (networkSchedule5 w0 wL wR wT).compiledStep 1 = [] := by
  simp [LegalSchedule.compiledStep,networkSchedule5]

theorem compiledStep5_four (w0 wL wR wT : List (CliffordGate Bool)) :
    (networkSchedule5 w0 wL wR wT).compiledStep 4 = [] := by
  simp [LegalSchedule.compiledStep,networkSchedule5]

/-- All-word chronology only: no member, state or readout of the test law is evaluated. -/
theorem compiled5 (w0 wL wR wT : List (CliffordGate Bool)) (t : ℕ) :
    (networkSchedule5 w0 wL wR wT).compiled t = prefixWord5 w0 wL wR wT t := by
  by_cases ht : t<5
  · interval_cases t <;>
      simp [LegalSchedule.compiled,compiledStep5_zero,compiledStep5_one,compiledStep5_two,
        compiledStep5_three,compiledStep5_four,prefixWord5,prefixWord4,fullWord4,List.map_append]
  · have h5 : 5≤t := by omega
    rw [(networkSchedule5 w0 wL wR wT).compiled_absorbing t h5]
    have h3 : ¬t≤3 := by omega
    simp [LegalSchedule.compiled,compiledStep5_zero,compiledStep5_one,compiledStep5_two,
      compiledStep5_three,compiledStep5_four,prefixWord5,prefixWord4,h3,fullWord4,List.map_append]

#print axioms pairWord_map
#print axioms compiled5
end SixBirdsBH.Evaporation.GeometricFrontier
