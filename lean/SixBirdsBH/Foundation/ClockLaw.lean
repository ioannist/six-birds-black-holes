import SixBirdsBH.Evaporation.ScheduleClock

noncomputable section
open scoped BigOperators
namespace SixBirdsBH.FiniteLaw

def uniform (α : Type*) [Fintype α] [Nonempty α] : FiniteLaw α where
  mass _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by simp [ne_of_gt (Fintype.card_pos (α:=α))]

variable {X Y L : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]

theorem push_support (μ : FiniteLaw X) (q : X → Y) (A : Y → Prop)
    (h : ∀ x,0<μ.mass x → A (q x)) : ∀ y,0<(μ.push q).mass y → A y := by
  intro y hy
  by_contra hn
  have hz : (μ.push q).mass y=0 := by
    apply Finset.sum_eq_zero
    intro x _
    split_ifs with he
    · by_contra hx
      exact hn (he ▸ h x (lt_of_le_of_ne (μ.nonneg x) (Ne.symm hx)))
    · rfl
  linarith

def atClock {n : ℕ} [Fintype L] [DecidableEq L] (μ : FiniteLaw L)
    (c : Evaporation.EvaporationClock n) : FiniteLaw (Evaporation.EvaporationClock n × L) :=
  μ.push (fun l => (c,l))

theorem atClock_mass {n : ℕ} [Fintype L] [DecidableEq L] (μ : FiniteLaw L)
    (c : Evaporation.EvaporationClock n) (h : Evaporation.EvaporationClock n × L) :
    (μ.atClock c).mass h=if h.1=c then μ.mass h.2 else 0 := by
  rcases h with ⟨d,l⟩
  by_cases hd : d=c
  · subst d; simp [atClock,push,Prod.mk.injEq]
  · simp [atClock,push,Prod.mk.injEq,hd,Ne.symm hd]

theorem atClock_support {n : ℕ} [Fintype L] [DecidableEq L] (μ : FiniteLaw L)
    (c : Evaporation.EvaporationClock n) (h : Evaporation.EvaporationClock n × L)
    (hh : 0<(μ.atClock c).mass h) : h.1=c := by
  by_contra hn
  rw [atClock_mass,if_neg hn] at hh
  exact (lt_irrefl 0) hh

end SixBirdsBH.FiniteLaw
