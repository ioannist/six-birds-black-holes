import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Sort

namespace SixBirdsBH.Architecture

/-- A finite decision program reading only an encoded current profile.
Constants and field comparisons are its entire instruction alphabet. -/
inductive DescriptionCode (I F B : Type*) where
  | ret (value : B)
  | branch (slot : I) (value : F) (yes no : DescriptionCode I F B)

namespace DescriptionCode
variable {I F B : Type*} [DecidableEq F]

def run : DescriptionCode I F B → (I → F) → B
  | .ret b,_ => b
  | .branch i v yes no,x => if x i=v then run yes x else run no x

def size : DescriptionCode I F B → ℕ
  | .ret _ => 1
  | .branch _ _ yes no => 1+size yes+size no

def steps : DescriptionCode I F B → (I → F) → ℕ
  | .ret _,_ => 1
  | .branch i v yes no,x => 1+(if x i=v then steps yes x else steps no x)

theorem steps_le_size (c : DescriptionCode I F B) (x : I → F) : steps c x≤size c := by
  induction c with
  | ret _ => exact le_refl _
  | branch i v yes no hy hn =>
    by_cases h : x i=v <;> simp only [steps,size,h,↓reduceIte] <;> omega

def guardList (row : I → F) : List I → DescriptionCode I F B → DescriptionCode I F B → DescriptionCode I F B
  | [],yes,_ => yes
  | i::is,yes,no => .branch i (row i) (guardList row is yes no) no

theorem run_guardList (row : I → F) (is : List I) (yes no : DescriptionCode I F B) (x : I → F) :
    run (guardList row is yes no) x=if (∀ i∈is,x i=row i) then run yes x else run no x := by
  induction is with
  | nil => simp [guardList]
  | cons i is ih =>
    simp only [guardList,run,ih,List.mem_cons,forall_eq_or_imp,ite_and]

variable [Fintype I]

def guardRow (slots : List I) (row : I → F) (yes no : DescriptionCode I F B) : DescriptionCode I F B :=
  guardList row slots yes no

theorem run_guardRow (slots : List I) (hs : ∀ i,i∈slots) (row : I → F)
    (yes no : DescriptionCode I F B) (x : I → F) :
    run (guardRow slots row yes no) x=if x=row then run yes x else run no x := by
  rw [guardRow,run_guardList]
  have he : (∀ i∈slots,x i=row i) ↔ x=row := by
    constructor
    · intro h; funext i; exact h i (hs i)
    · rintro rfl i hi; rfl
  by_cases h : x=row
  · rw [if_pos (he.mpr h),if_pos h]
  · rw [if_neg (fun hh => h (he.mp hh)),if_neg h]

def tableOn (slots : List I) (fallback : B) (f : (I → F) → B) : List (I → F) → DescriptionCode I F B
  | [] => .ret fallback
  | row::rows => guardRow slots row (.ret (f row)) (tableOn slots fallback f rows)

theorem run_tableOn (slots : List I) (hs : ∀ i,i∈slots) (fallback : B)
    (f : (I → F) → B) (rows : List (I → F))
    (x : I → F) (hx : x∈rows) : run (tableOn slots fallback f rows) x=f x := by
  induction rows with
  | nil => simp at hx
  | cons row rows ih =>
    rw [tableOn,run_guardRow slots hs]
    by_cases he : x=row
    · simp [he,run]
    · rw [if_neg he]
      exact ih (List.mem_of_ne_of_mem he hx)

variable [Fintype F] [DecidableEq I]

/-- Compile all finite lookup data to actual branch/return instructions.
Compilation may be exponential; execution has the explicit structural bound. -/
def compileTable (slots : List I) (rows : List (I → F)) (fallback : B)
    (f : (I → F) → B) : DescriptionCode I F B := tableOn slots fallback f rows

theorem run_compileTable (slots : List I) (hs : ∀ i,i∈slots) (rows : List (I → F))
    (hr : ∀ x,x∈rows) (fallback : B) (f : (I → F) → B) (x : I → F) :
    run (compileTable slots rows fallback f) x=f x := run_tableOn slots hs fallback f rows x (hr x)

theorem every_finite_map_has_code (fallback : B) (f : (I → F) → B) :
    ∃ c : DescriptionCode I F B,∀ x,run c x=f x := by
  classical
  exact ⟨compileTable Finset.univ.toList Finset.univ.toList fallback f,
    fun x => run_compileTable _ (by simp) _ (by simp) fallback f x⟩

def coordinateEq (i : I) (v : F) : DescriptionCode I F Bool := .branch i v (.ret true) (.ret false)

theorem run_coordinateEq (i : I) (v : F) (x : I → F) : run (coordinateEq i v) x=decide (x i=v) := by
  by_cases h : x i=v <;> simp [coordinateEq,run,h]

theorem all_code_outputs_iff (x y : I → F) :
    (∀ c : DescriptionCode I F Bool,run c x=run c y) ↔ x=y := by
  constructor
  · intro h
    funext i
    have he := h (coordinateEq i (x i))
    have hh : y i=x i := by simpa [run_coordinateEq] using he.symm
    exact hh.symm
  · rintro rfl c
    rfl

end DescriptionCode
end SixBirdsBH.Architecture
