import SixBirdsBH.Replica.Gravitational.ControlledMMSewing

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ControlledMM
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Access
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeMomentNorms
open SixBirdsBH.Closure.NativeEvolution
open scoped Matrix Matrix.Norms.L2Operator Kronecker Topology
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1500000
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]

variable {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {order : W ≃ Fin (n+1)}
variable {B O D : Type} [AddCommGroup B] [Module ℂ B]
    [AddCommGroup O] [Module ℂ O] [AddCommGroup D] [Module ℂ D]

abbrev Column {W : Type} {n : ℕ} (order : W ≃ Fin (n+1)) :=
  Σ t : Fin (n+1), Basis (Hole order t.val)

theorem species (k : ℕ) :
    (∑ i : Fin k, 2^(k-i.val)) + 2 = 2^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ,Nat.succ_sub_succ_eq_sub]
    rw [add_assoc,ih,pow_succ 2 (k+1)]
    ring

theorem count (order : W ≃ Fin (n+1)) :
    Fintype.card (Column order) = 2^(n+2)-2 := by
  rw [Fintype.card_sigma]
  have h (t : Fin (n+1)) : Fintype.card (Basis (Hole order t.val)) = 2^(n+1-t.val) := by
    have hc : Fintype.card (Hole order t.val) = n+1-t.val := by
      simpa only [Fintype.card_fin] using Fintype.card_congr (activeHoleEquiv order t.val t.isLt.le)
    change Fintype.card (Hole order t.val → Qubit) = _
    rw [Fintype.card_fun,hc]
    rfl
  simp_rw [h]
  exact Nat.eq_sub_of_add_eq (species (n+1))

def onLead (f : Frame (Column order) B O) (t : Fin (n+1)) :
    Frame (Basis W) B (Basis (Radiation order t.val) → O) where
  make x :=
    let z := cutBasisEquiv (physicalCut order t.val) x
    (LinearMap.single ℂ (fun _ => O) z.1).comp (f.make ⟨t,z.2⟩)
  undo x :=
    let z := cutBasisEquiv (physicalCut order t.val) x
    (f.undo ⟨t,z.2⟩).comp (LinearMap.proj z.1)
  sew := by
    intro x y b
    let e := cutBasisEquiv (physicalCut order t.val)
    change f.undo ⟨t,(e x).2⟩
      (Pi.single (M:=fun _ => O) (e y).1 (f.make ⟨t,(e y).2⟩ b) (e x).1) = _
    by_cases h : (e x).1 = (e y).1
    · rw [h,Pi.single_eq_same,f.sew]
      have he : (Sigma.mk t (e x).2 : Column order) = ⟨t,(e y).2⟩ ↔ x = y := by
        rw [Sigma.mk.inj_iff]
        exact ⟨fun h' => e.injective (Prod.ext h (eq_of_heq h'.2)),by rintro rfl; exact ⟨rfl,HEq.rfl⟩⟩
      simp only [he]
    · have hxy : x ≠ y := by rintro rfl; exact h rfl
      rw [Pi.single_eq_of_ne h,map_zero,if_neg hxy]

#print axioms Column
#print axioms species
#print axioms count
#print axioms onLead
end SixBirdsBH.Replica.Gravitational.ControlledMM
