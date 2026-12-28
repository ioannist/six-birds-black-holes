import SixBirdsBH.Evaporation.GeometricFrontier.Pair

noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsQGGR SixBirdsBH.Evaporation

variable {n : ℕ}

def holePairEmbedding (t : Fin n) (a b : Fin n) (hab : a ≠ b)
    (ha : t.val ≤ a.val) (hb : t.val ≤ b.val) : Bool ↪ Hole (Equiv.refl (Fin n)) t.val where
  toFun q := ⟨pairEmbedding a b hab q, by cases q <;> assumption⟩
  inj' x y he := (pairEmbedding a b hab).injective (congrArg Subtype.val he)

theorem hole_pair_gate_erase (t : Fin n) (a b : Fin n) (hab : a ≠ b)
    (ha : t.val ≤ a.val) (hb : t.val ≤ b.val) (g : CliffordGate Bool) :
    (g.map (holePairEmbedding t a b hab ha hb)).map
      (⟨Subtype.val,Subtype.val_injective⟩ : Hole (Equiv.refl (Fin n)) t.val ↪ Fin n) =
        g.map (pairEmbedding a b hab) := by
  cases g <;> rfl

def pairStageWord (t : Fin n) (a b : Fin n) (hab : a ≠ b)
    (ha : t.val ≤ a.val) (hb : t.val ≤ b.val) (w : List (CliffordGate Bool)) :=
  w.map (CliffordGate.map (holePairEmbedding t a b hab ha hb))

theorem pairStageWord_erase (t : Fin n) (a b : Fin n) (hab : a ≠ b)
    (ha : t.val ≤ a.val) (hb : t.val ≤ b.val) (w : List (CliffordGate Bool)) :
    (pairStageWord t a b hab ha hb w).map
      (CliffordGate.map (⟨Subtype.val,Subtype.val_injective⟩ : Hole (Equiv.refl (Fin n)) t.val ↪ Fin n)) =
        pairWord a b hab w := by
  unfold pairStageWord pairWord
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  cases g <;> rfl

/-- Fixed planar Y incidence. Every word is typed only over its active hole. -/
def networkSchedule4 (w0 wL wR : List (CliffordGate Bool)) : LegalSchedule (Equiv.refl (Fin 4)) where
  word t := if h0 : t.val=0 then
      pairStageWord t 0 2 (by decide) (by omega) (by omega) w0 ++
        pairStageWord t 0 1 (by decide) (by omega) (by omega) wL
    else if h2 : t.val=2 then pairStageWord t 2 3 (by decide) (by omega) (by omega) wR else []

def rootLeftWord4 (w0 wL : List (CliffordGate Bool)) :=
  pairWord (0 : Fin 4) 2 (by decide) w0 ++ pairWord 0 1 (by decide) wL

def fullWord4 (w0 wL wR : List (CliffordGate Bool)) :=
  rootLeftWord4 w0 wL ++ pairWord (2 : Fin 4) 3 (by decide) wR

def prefixWord4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ) :=
  if t=0 then [] else if t≤2 then rootLeftWord4 w0 wL else fullWord4 w0 wL wR

theorem compiledStep4_zero (w0 wL wR : List (CliffordGate Bool)) :
    (networkSchedule4 w0 wL wR).compiledStep 0 = rootLeftWord4 w0 wL := by
  have h0 := pairStageWord_erase (0 : Fin 4) 0 2 (by decide) (by decide) (by decide) w0
  have hL := pairStageWord_erase (0 : Fin 4) 0 1 (by decide) (by decide) (by decide) wL
  simpa [LegalSchedule.compiledStep,networkSchedule4,rootLeftWord4,List.map_append] using
    congrArg₂ List.append h0 hL

theorem compiledStep4_two (w0 wL wR : List (CliffordGate Bool)) :
    (networkSchedule4 w0 wL wR).compiledStep 2 = pairWord (2 : Fin 4) 3 (by decide) wR := by
  simpa [LegalSchedule.compiledStep,networkSchedule4] using
    pairStageWord_erase (2 : Fin 4) 2 3 (by decide) (by decide) (by decide) wR

theorem compiledStep4_one (w0 wL wR : List (CliffordGate Bool)) :
    (networkSchedule4 w0 wL wR).compiledStep 1 = [] := by
  simp [LegalSchedule.compiledStep,networkSchedule4]

theorem compiledStep4_three (w0 wL wR : List (CliffordGate Bool)) :
    (networkSchedule4 w0 wL wR).compiledStep 3 = [] := by
  simp [LegalSchedule.compiledStep,networkSchedule4]

theorem compiled4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ) :
    (networkSchedule4 w0 wL wR).compiled t = prefixWord4 w0 wL wR t := by
  by_cases ht : t<4
  · interval_cases t <;>
      simp [LegalSchedule.compiled,compiledStep4_zero,compiledStep4_one,compiledStep4_two,
        compiledStep4_three,prefixWord4,fullWord4]
  · have h4 : 4≤t := by omega
    rw [(networkSchedule4 w0 wL wR).compiled_absorbing t h4]
    have h0 : t≠0 := by omega
    have h2 : ¬t≤2 := by omega
    simp [LegalSchedule.compiled,compiledStep4_zero,compiledStep4_one,compiledStep4_two,
      compiledStep4_three,prefixWord4,h0,h2,fullWord4]

theorem cumulative4 (w0 wL wR : List (CliffordGate Bool)) (t : ℕ) :
    (networkSchedule4 w0 wL wR).cumulative t = cliffordCircuitMatrix (prefixWord4 w0 wL wR t) := by
  rw [← LegalSchedule.compiled_matrix,compiled4]

#print axioms pairStageWord_erase
#print axioms compiled4
#print axioms cumulative4
end SixBirdsBH.Evaporation.GeometricFrontier
