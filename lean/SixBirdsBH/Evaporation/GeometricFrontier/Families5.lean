import SixBirdsBH.Evaporation.GeometricFrontier.Schedule5

noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation

def stageZero5 (t : Fin 5) (ht : t.val=0) : Fin 5 ↪ Hole (Equiv.refl (Fin 5)) t.val where
  toFun q := ⟨q,by omega⟩
  inj' _ _ h := congrArg Subtype.val h

theorem stageZero5_erase (t : Fin 5) (ht : t.val=0) (w : List (CliffordGate (Fin 5))) :
    (w.map (CliffordGate.map (stageZero5 t ht))).map
      (CliffordGate.map (⟨Subtype.val,Subtype.val_injective⟩ : Hole (Equiv.refl (Fin 5)) t.val ↪ Fin 5)) = w := by
  rw [List.map_map]
  change w.map (fun g => _) = w
  conv_rhs => rw [← List.map_id w]
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

/-- Gate-family geometry from the reserved contract, all at step0. -/
def gateWord5 (w0 w1 w2 w3 : List (CliffordGate Bool)) :=
  pairWord (0 : Fin 5) 4 (by decide) w0 ++ pairWord 1 3 (by decide) w1 ++
    pairWord 0 2 (by decide) w2 ++ pairWord 2 4 (by decide) w3

def gateSchedule5 (w0 w1 w2 w3 : List (CliffordGate Bool)) : LegalSchedule (Equiv.refl (Fin 5)) where
  word t := if ht : t.val=0 then (gateWord5 w0 w1 w2 w3).map (CliffordGate.map (stageZero5 t ht)) else []

def gatePrefix5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ) :=
  if t=0 then [] else gateWord5 w0 w1 w2 w3

theorem gate_compiledStep5_zero (w0 w1 w2 w3 : List (CliffordGate Bool)) :
    (gateSchedule5 w0 w1 w2 w3).compiledStep 0 = gateWord5 w0 w1 w2 w3 := by
  simpa [LegalSchedule.compiledStep,gateSchedule5] using stageZero5_erase 0 rfl (gateWord5 w0 w1 w2 w3)

theorem gate_compiledStep5_nonzero (w0 w1 w2 w3 : List (CliffordGate Bool))
    (t : Fin 5) (ht : t.val≠0) : (gateSchedule5 w0 w1 w2 w3).compiledStep t = [] := by
  have ht0 : t≠0 := fun h => ht (congrArg (fun q : Fin 5 => q.val) h)
  simp [LegalSchedule.compiledStep,gateSchedule5,ht0]

theorem gate_compiled5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ) :
    (gateSchedule5 w0 w1 w2 w3).compiled t = gatePrefix5 w0 w1 w2 w3 t := by
  by_cases ht : t<5
  · interval_cases t <;>
      simp [LegalSchedule.compiled,gate_compiledStep5_zero,gate_compiledStep5_nonzero,gatePrefix5]
  · have h5 : 5≤t := by omega
    rw [(gateSchedule5 w0 w1 w2 w3).compiled_absorbing t h5]
    have h0 : t≠0 := by omega
    simp [LegalSchedule.compiled,gate_compiledStep5_zero,gate_compiledStep5_nonzero,gatePrefix5,h0]

/-- A fixed nearest-neighbor spacetime layout, with two disjoint first blocks. -/
def brickSchedule5 (w0 w1 w2 w3 : List (CliffordGate Bool)) : LegalSchedule (Equiv.refl (Fin 5)) where
  word t := if h0 : t.val=0 then
      pairStageWord t 0 1 (by decide) (by omega) (by omega) w0 ++
        pairStageWord t 2 3 (by decide) (by omega) (by omega) w1
    else if h1 : t.val=1 then pairStageWord t 1 2 (by decide) (by omega) (by omega) w2
    else if h2 : t.val=2 then pairStageWord t 2 3 (by decide) (by omega) (by omega) w3 else []

def brickFirstWord5 (w0 w1 : List (CliffordGate Bool)) :=
  pairWord (0 : Fin 5) 1 (by decide) w0 ++ pairWord 2 3 (by decide) w1

def brickPrefix5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ) :=
  if t=0 then [] else if t=1 then brickFirstWord5 w0 w1
    else if t=2 then brickFirstWord5 w0 w1 ++ pairWord (1 : Fin 5) 2 (by decide) w2
    else (brickFirstWord5 w0 w1 ++ pairWord (1 : Fin 5) 2 (by decide) w2) ++
      pairWord (2 : Fin 5) 3 (by decide) w3

theorem brick_compiledStep5_zero (w0 w1 w2 w3 : List (CliffordGate Bool)) :
    (brickSchedule5 w0 w1 w2 w3).compiledStep 0 = brickFirstWord5 w0 w1 := by
  have h0 := pairStageWord_erase (0 : Fin 5) 0 1 (by decide) (by decide) (by decide) w0
  have h1 := pairStageWord_erase (0 : Fin 5) 2 3 (by decide) (by decide) (by decide) w1
  simpa [LegalSchedule.compiledStep,brickSchedule5,brickFirstWord5,List.map_append] using
    congrArg₂ List.append h0 h1

theorem brick_compiledStep5_one (w0 w1 w2 w3 : List (CliffordGate Bool)) :
    (brickSchedule5 w0 w1 w2 w3).compiledStep 1 = pairWord (1 : Fin 5) 2 (by decide) w2 := by
  simpa [LegalSchedule.compiledStep,brickSchedule5] using
    pairStageWord_erase (1 : Fin 5) 1 2 (by decide) (by decide) (by decide) w2

theorem brick_compiledStep5_two (w0 w1 w2 w3 : List (CliffordGate Bool)) :
    (brickSchedule5 w0 w1 w2 w3).compiledStep 2 = pairWord (2 : Fin 5) 3 (by decide) w3 := by
  simpa [LegalSchedule.compiledStep,brickSchedule5] using
    pairStageWord_erase (2 : Fin 5) 2 3 (by decide) (by decide) (by decide) w3

theorem brick_compiledStep5_three (w0 w1 w2 w3 : List (CliffordGate Bool)) :
    (brickSchedule5 w0 w1 w2 w3).compiledStep 3 = [] := by
  simp [LegalSchedule.compiledStep,brickSchedule5]

theorem brick_compiledStep5_four (w0 w1 w2 w3 : List (CliffordGate Bool)) :
    (brickSchedule5 w0 w1 w2 w3).compiledStep 4 = [] := by
  simp [LegalSchedule.compiledStep,brickSchedule5]

theorem brick_compiled5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ) :
    (brickSchedule5 w0 w1 w2 w3).compiled t = brickPrefix5 w0 w1 w2 w3 t := by
  by_cases ht : t<5
  · interval_cases t <;>
      simp [LegalSchedule.compiled,brick_compiledStep5_zero,brick_compiledStep5_one,brick_compiledStep5_two,
        brickPrefix5,brick_compiledStep5_three,brick_compiledStep5_four]
  · have h5 : 5≤t := by omega
    rw [(brickSchedule5 w0 w1 w2 w3).compiled_absorbing t h5]
    have h0 : t≠0 := by omega
    have h1 : t≠1 := by omega
    have h2 : t≠2 := by omega
    simp [LegalSchedule.compiled,brick_compiledStep5_zero,brick_compiledStep5_one,brick_compiledStep5_two,
      brickPrefix5,h0,h1,h2,brick_compiledStep5_three,brick_compiledStep5_four]

/-- Operator return for the literal gate-family word, before any density. -/
theorem gate_operator5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ) :
    cliffordCircuitMatrix (gatePrefix5 w0 w1 w2 w3 t) = (gateSchedule5 w0 w1 w2 w3).cumulative t := by
  rw [← LegalSchedule.compiled_matrix,gate_compiled5]

/-- Operator return for the literal NN brickwork word, before any density. -/
theorem brick_operator5 (w0 w1 w2 w3 : List (CliffordGate Bool)) (t : ℕ) :
    cliffordCircuitMatrix (brickPrefix5 w0 w1 w2 w3 t) = (brickSchedule5 w0 w1 w2 w3).cumulative t := by
  rw [← LegalSchedule.compiled_matrix,brick_compiled5]

#print axioms gate_compiled5
#print axioms brick_compiled5
#print axioms gate_operator5
#print axioms brick_operator5
end SixBirdsBH.Evaporation.GeometricFrontier
