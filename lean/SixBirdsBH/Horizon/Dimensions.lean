import SixBirdsBH.Horizon.QuotientEntropy

noncomputable section
namespace SixBirdsBH.Horizon
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Includes zero-dimensional unused sectors: injectivity depends on no
fiber having two elements, not on an artificial full-support assumption. -/
theorem dimension_sector_injective_iff (d : S → ℕ) :
    Function.Injective (dimensionSector d) ↔ ∀ s,d s≤1 := by
  constructor
  · intro hd s
    by_contra hn
    have htwo : 2≤d s := by omega
    let a : (s : S) × Fin (d s) := ⟨s,⟨0,by omega⟩⟩
    let b : (s : S) × Fin (d s) := ⟨s,⟨1,by omega⟩⟩
    have he : a=b := hd (show dimensionSector d a=dimensionSector d b from rfl)
    have hi := congrArg (fun x : (s : S) × Fin (d s) => x.2.val) he
    change 0=1 at hi
    omega
  · intro hd
    rintro ⟨s,i⟩ ⟨t,j⟩ he
    change s=t at he
    subst t
    have hi : i=j := by
      apply Fin.ext
      have hs := hd s
      have hia := i.isLt
      have hja := j.isLt
      omega
    subst j
    rfl

theorem dimension_sector_strict_iff (d : S → ℕ) :
    ¬Function.Injective (dimensionSector d) ↔ ∃ s,2≤d s := by
  rw [dimension_sector_injective_iff]
  simp only [not_forall,Nat.not_le]
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨s,by omega⟩
  · rintro ⟨s,hs⟩
    exact ⟨s,by omega⟩

variable [Nonempty S]

/-- The original dimension criterion on the sector-diagonal H1 catalog,
with future separation earned by the common legal one-hot schedule. -/
theorem dimension_horizon_strict_iff (d : S → ℕ) (cap : ℕ) :
    ¬Function.Injective (horizonForget cap (dimensionSector d)) ↔ ∃ s,2≤d s := by
  rw [horizon_forget_injective_iff,dimension_sector_strict_iff]

theorem dimension_horizon_equal_iff (d : S → ℕ) (hd : ∀ s,0<d s) (cap : ℕ) :
    Function.Injective (horizonForget cap (dimensionSector d)) ↔ ∀ s,d s=1 := by
  rw [horizon_forget_injective_iff,dimension_sector_injective_iff]
  constructor
  · intro hs s
    have hp := hd s
    have hle := hs s
    omega
  · intro hs s
    rw [hs s]

end SixBirdsBH.Horizon
