import SixBirdsBH.Prediction.EntropyAmbiguity.Source.OriginalCut
import SixBirdsBH.Prediction.EntropyAmbiguity.Source.Words

noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Prediction.EntropyAmbiguity.Source
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Evaporation.GeometricFrontier

theorem radiation_pair_restriction_eq (a b : Fin 4) (t : ℕ) :
    (numericOriginalCut4 t (zeroWord (Fin 4))).1=(numericOriginalCut4 t (pairFlag a b)).1 ↔
      t≤a.val ∧ t≤b.val := by
  constructor
  · intro h
    constructor
    · by_contra hn
      have ha : a.val<t := by omega
      let r : Radiation originalOrder4 t := ⟨originalOrder4.symm a,by simpa using ha⟩
      have hh:=congrFun h r
      change (0 : Qubit)=pairFlag a b (originalOrder4 (originalOrder4.symm a)) at hh
      simp [pairFlag] at hh
    · by_contra hn
      have hb : b.val<t := by omega
      let r : Radiation originalOrder4 t := ⟨originalOrder4.symm b,by simpa using hb⟩
      have hh:=congrFun h r
      change (0 : Qubit)=pairFlag a b (originalOrder4 (originalOrder4.symm b)) at hh
      simp [pairFlag] at hh
  · intro h
    funext r
    have hr:=r.property
    have ha : originalOrder4 r.val≠a := by intro he;have hh:=congrArg Fin.val he;omega
    have hb : originalOrder4 r.val≠b := by intro he;have hh:=congrArg Fin.val he;omega
    change (0 : Qubit)=pairFlag a b (originalOrder4 r.val)
    simp [pairFlag,ha,hb]

theorem hole_pair_restriction_eq (a b : Fin 4) (t : ℕ) :
    (numericOriginalCut4 t (zeroWord (Fin 4))).2=(numericOriginalCut4 t (pairFlag a b)).2 ↔
      a.val<t ∧ b.val<t := by
  constructor
  · intro h
    constructor
    · by_contra hn
      have ha : t≤a.val := by omega
      let r : Hole originalOrder4 t := ⟨originalOrder4.symm a,by simpa using ha⟩
      have hh:=congrFun h r
      change (0 : Qubit)=pairFlag a b (originalOrder4 (originalOrder4.symm a)) at hh
      simp [pairFlag] at hh
    · by_contra hn
      have hb : t≤b.val := by omega
      let r : Hole originalOrder4 t := ⟨originalOrder4.symm b,by simpa using hb⟩
      have hh:=congrFun h r
      change (0 : Qubit)=pairFlag a b (originalOrder4 (originalOrder4.symm b)) at hh
      simp [pairFlag] at hh
  · intro h
    funext r
    have hr:=r.property
    have ha : originalOrder4 r.val≠a := by intro he;have hh:=congrArg Fin.val he;omega
    have hb : originalOrder4 r.val≠b := by intro he;have hh:=congrArg Fin.val he;omega
    change (0 : Qubit)=pairFlag a b (originalOrder4 r.val)
    simp [pairFlag,ha,hb]

theorem actual_pair_cut_entropy (a b : Fin 4) (t : ℕ) :
    renyiTwoBits (((catDensity (zeroWord (Fin 4)) (pairFlag a b) (pairFlag_ne_zero a b)).reindex
      (numericOriginalCut4 t)).marginalRight) =
        if (t≤a.val ∧ t≤b.val) ∨ (a.val<t ∧ b.val<t) then 0 else 1 := by
  rw [cat_cut_entropy]
  simp only [radiation_pair_restriction_eq,hole_pair_restriction_eq]

#print axioms radiation_pair_restriction_eq
#print axioms hole_pair_restriction_eq
#print axioms actual_pair_cut_entropy
end SixBirdsBH.Prediction.EntropyAmbiguity.Source
