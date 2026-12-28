import Mathlib
import SixBirdsBH.Interior.Tolerance.FiniteSearch

/-! Constructive extrema. No minimizer, choice function, or optimality axiom
is an input. All witnesses are computed by traversal of the actual finite list.
-/
namespace SixBirdsBH.Interior.Tolerance

structure ListMinimum {A : Type} (score : A → Rat) (xs : List A) where
  value : A
  member : value ∈ xs
  lower : ∀ a, a ∈ xs → score value ≤ score a

/-- Ties select the earliest entry in the supplied list, explicitly a policy. -/
def minimizeList {A : Type} (score : A → Rat) :
    (xs : List A) → xs ≠ [] → ListMinimum score xs
  | [], h => False.elim (h rfl)
  | a :: [], _ => ⟨a, by simp, by
      intro b hb
      exact (congrArg score (List.mem_singleton.mp hb)).symm ▸ Rat.le_refl⟩
  | a :: b :: xs, _ =>
    let t := minimizeList score (b :: xs) (by intro h; cases h)
    if h : score a ≤ score t.value then
      ⟨a, by simp, by
        intro v hv
        rcases List.mem_cons.mp hv with hv | hv
        · subst v; exact Rat.le_refl
        · exact Rat.le_trans h (t.lower v hv)⟩
    else
      ⟨t.value, List.mem_cons.mpr (Or.inr t.member), by
        intro v hv
        rcases List.mem_cons.mp hv with hv | hv
        · subst v
          exact Rat.le_of_lt (Rat.not_le.mp h)
        · exact t.lower v hv⟩

structure ListMaximum {A : Type} (score : A → Rat) (xs : List A) where
  value : A
  member : value ∈ xs
  upper : ∀ a, a ∈ xs → score a ≤ score value

def maximizeList {A : Type} (score : A → Rat) :
    (xs : List A) → xs ≠ [] → ListMaximum score xs
  | [], h => False.elim (h rfl)
  | a :: [], _ => ⟨a, by simp, by
      intro b hb
      exact (congrArg score (List.mem_singleton.mp hb)) ▸ Rat.le_refl⟩
  | a :: b :: xs, _ =>
    let t := maximizeList score (b :: xs) (by intro h; cases h)
    if h : score t.value ≤ score a then
      ⟨a, by simp, by
        intro v hv
        rcases List.mem_cons.mp hv with hv | hv
        · subst v; exact Rat.le_refl
        · exact Rat.le_trans (t.upper v hv) h⟩
    else
      ⟨t.value, List.mem_cons.mpr (Or.inr t.member), by
        intro v hv
        rcases List.mem_cons.mp hv with hv | hv
        · subst v
          exact Rat.le_of_lt (Rat.not_le.mp h)
        · exact t.upper v hv⟩

/-- The totalized maximum, with empty value 0. It is used only for nonnegative
losses; a nonempty catalog minimum never uses this empty convention. -/
def maxRat0 : List Rat → Rat
  | [] => 0
  | a :: xs => if a ≤ maxRat0 xs then maxRat0 xs else a

theorem maxRat0_nonnegative (xs : List Rat) : 0 ≤ maxRat0 xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    unfold maxRat0
    split
    · exact ih
    · next h =>
      exact Rat.le_trans ih (Rat.le_of_lt (Rat.not_le.mp h))

theorem le_maxRat0_of_mem (xs : List Rat) (a : Rat) (ha : a ∈ xs) :
    a ≤ maxRat0 xs := by
  induction xs with
  | nil => cases ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with hab | ha
    · subst a
      unfold maxRat0
      split
      · assumption
      · exact Rat.le_refl
    · unfold maxRat0
      split
      · exact ih ha
      · next h =>
        exact Rat.le_trans (ih ha) (Rat.le_of_lt (Rat.not_le.mp h))

theorem maxRat0_le (xs : List Rat) (b : Rat) (hb : 0 ≤ b)
    (h : ∀ a, a ∈ xs → a ≤ b) : maxRat0 xs ≤ b := by
  induction xs with
  | nil => exact hb
  | cons a xs ih =>
    unfold maxRat0
    split
    · exact ih (fun v hv => h v (List.mem_cons.mpr (Or.inr hv)))
    · exact h a (by simp)

theorem maxRat0_le_iff (xs : List Rat) (b : Rat) (hb : 0 ≤ b) :
    maxRat0 xs ≤ b ↔ ∀ a, a ∈ xs → a ≤ b := by
  exact ⟨fun h a ha => Rat.le_trans (le_maxRat0_of_mem xs a ha) h,
    maxRat0_le xs b hb⟩

theorem maxRat0_map_attained {A : Type} (score : A → Rat)
    (xs : List A) (hne : xs ≠ []) (hn : ∀ a, a ∈ xs → 0 ≤ score a) :
    score (maximizeList score xs hne).value = maxRat0 (xs.map score) := by
  let t := maximizeList score xs hne
  apply Rat.le_antisymm
  · exact le_maxRat0_of_mem _ _ (List.mem_map.mpr ⟨t.value, t.member, rfl⟩)
  · apply maxRat0_le _ _ (hn t.value t.member)
    intro v hv
    rcases List.mem_map.mp hv with ⟨a, ha, rfl⟩
    exact t.upper a ha

end SixBirdsBH.Interior.Tolerance
