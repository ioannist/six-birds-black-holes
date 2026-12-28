import SixBirdsBH.Singularity.LifetimeExit

namespace SixBirdsBH.Singularity
open SelfCarried
variable {C R : Type} [Fintype C] [Fintype R] [DecidableEq C] [DecidableEq R]

theorem area_not_realized_self_supporting (Q : Rules C R) (a : C)
    (hno : ∀ r, Q.output r ≠ a) (S : Finset C) (hs : Q.RealizedSelfSupporting S) : a ∉ S := by
  intro ha
  have hp := hs ha
  obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hp
  exact hno r hr

theorem target_disjoint_realized_self_supporting (Q : Rules C R) (a : C) (T S : Finset C)
    (hno : ∀ r, Q.output r ≠ a)
    (hreq : ∀ r, Q.output r ∈ T → a ∈ Q.realizedPremises r)
    (hs : Q.RealizedSelfSupporting S) : Disjoint T S := by
  apply Finset.disjoint_left.mpr
  intro c hc hcs
  obtain ⟨r,hr,ho⟩ := Finset.mem_image.mp (hs hcs)
  have ht : Q.output r ∈ T := by rw [ho]; exact hc
  have ha : a ∈ S := (Finset.mem_filter.mp hr).2 (hreq r ht)
  exact area_not_realized_self_supporting Q a hno S hs ha

theorem target_disjoint_sustainable_core (Q : Rules C R) (a : C) (B T : Finset C)
    (hno : ∀ r, Q.output r ≠ a)
    (hreq : ∀ r, Q.output r ∈ T → a ∈ Q.realizedPremises r) :
    Disjoint T (Q.Sstar B) := by
  apply Finset.disjoint_left.mpr
  intro c hc hcore
  obtain ⟨S,hS,hcS⟩ := Finset.mem_biUnion.mp hcore
  have hss := (Finset.mem_filter.mp hS).2.2
  exact Finset.disjoint_left.mp (target_disjoint_realized_self_supporting Q a T S hno hreq hss) hc hcS

end SixBirdsBH.Singularity
