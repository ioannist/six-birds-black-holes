import B3.UniformObstruction

/-! Constructive finite obstruction for a SUPPLIED total image table. This
searches its acquired histories, not all programs. No hash equality is used. -/
namespace B3.Collision
variable {H D : Type}

def mate [DecidableEq D] (f : H → D) (x : H) : List H → Option H
  | [] => none
  | y::ys => if f x = f y then some y else mate f x ys

theorem mate_none [DecidableEq D] (f : H → D) (x : H) (xs : List H) :
    mate f x xs = none ↔ ∀ y, y ∈ xs → f x ≠ f y := by
  induction xs with
  | nil => simp [mate]
  | cons y ys ih =>
    by_cases he : f x = f y <;> simp [mate,he,ih]

theorem mate_sound [DecidableEq D] (f : H → D) (x : H) (xs : List H) (y : H)
    (h : mate f x xs = some y) : y ∈ xs ∧ f x = f y := by
  induction xs with
  | nil => simp [mate] at h
  | cons z zs ih =>
    by_cases he : f x = f z
    · have hh : z = y := by simpa [mate,he] using h
      subst z; exact ⟨by simp,he⟩
    · have ht := ih (by simpa [mate,he] using h)
      exact ⟨List.mem_cons_of_mem _ ht.1,ht.2⟩

def find [DecidableEq D] (f : H → D) : List H → Option (H × H)
  | [] => none
  | x::xs => match mate f x xs with
    | some y => some (x,y)
    | none => find f xs

theorem find_none_distinct [DecidableEq D] (f : H → D) (xs : List H)
    (h : find f xs = none) : Counting.Distinct (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases hm : mate f x xs with
    | some y => simp [find,hm] at h
    | none =>
      constructor
      · intro hmem
        obtain ⟨y,hy,he⟩ := List.mem_map.mp hmem
        exact (mate_none f x xs).mp hm y hy he.symm
      · exact ih (by simpa [find,hm] using h)

theorem find_sound [DecidableEq D] (f : H → D) (xs : List H)
    (hd : Counting.Distinct xs) (x y : H) (h : find f xs = some (x,y)) :
    x ∈ xs ∧ y ∈ xs ∧ x ≠ y ∧ f x = f y := by
  induction xs with
  | nil => simp [find] at h
  | cons z zs ih =>
    cases hm : mate f z zs with
    | none =>
      have ht := ih hd.2 (by simpa [find,hm] using h)
      exact ⟨List.mem_cons_of_mem _ ht.1,List.mem_cons_of_mem _ ht.2.1,ht.2.2⟩
    | some v =>
      have hh : (z,v) = (x,y) := by simpa [find,hm] using h
      cases hh
      have ht := mate_sound f x zs y hm
      refine ⟨by simp,List.mem_cons_of_mem _ ht.1,?_,ht.2⟩
      intro he; subst y; exact hd.1 ht.1

def firstDifference : {n : Nat} → Ports.Vec n → Ports.Vec n → Option (Fin n)
  | 0, .nil, .nil => none
  | n+1, .snoc x a, .snoc y b =>
    match firstDifference x y with
    | some i => some (Ports.old i)
    | none => if a = b then none else some (Ports.last n)

theorem difference_none (x y : Ports.Vec n) : firstDifference x y = none ↔ x = y := by
  induction x with
  | nil => cases y; simp [firstDifference]
  | @snoc n x a ih =>
    cases y with
    | snoc y b =>
      cases hd : firstDifference x y with
      | none =>
        have he := (ih y).mp hd
        subst y
        by_cases hab : a = b <;> simp [firstDifference,hd,hab]
      | some i =>
        have hne : x ≠ y := by intro he; subst y; have := (ih x).mpr rfl; simp [hd] at this
        simp [firstDifference,hd,hne]

theorem difference_sound (x y : Ports.Vec n) (i : Fin n)
    (h : firstDifference x y = some i) : Ports.read x i ≠ Ports.read y i := by
  induction x with
  | nil => exact Fin.elim0 i
  | @snoc n x a ih =>
    cases y with
    | snoc y b =>
      cases hd : firstDifference x y with
      | some j =>
        have hi : Ports.old j = i := by simpa [firstDifference,hd] using h
        subst i
        simpa [Ports.read_old] using ih y j hd
      | none =>
        by_cases hab : a = b
        · simp [firstDifference,hd,hab] at h
        · have hi : Ports.last n = i := by simpa [firstDifference,hd,hab] using h
          subst i
          simpa [Ports.read_last] using hab

/-- If every supplied image fits but there are too few possible images, the
search MUST return two actual distinct histories with the same image. -/
theorem B3_T5_find_collision (f : Ports.Vec n → Capacity.Image) (b : Capacity.Widths)
    (hb : ∀ x, Capacity.Fits b (f x)) (hc : Capacity.slots b < 2^n) :
    ∃ x y, find f (Counting.vectors n) = some (x,y) ∧ x ≠ y ∧ f x = f y := by
  cases hf : find f (Counting.vectors n) with
  | some p =>
    obtain ⟨hx,hy,hne,he⟩ := find_sound f _ (Counting.vectors_distinct n) p.1 p.2 hf
    exact ⟨p.1,p.2,rfl,hne,he⟩
  | none =>
    have hd := find_none_distinct f (Counting.vectors n) hf
    have hcover : ∀ z, z ∈ (Counting.vectors n).map f → z ∈ Capacity.catalogue b := by
      intro z hz
      obtain ⟨x,_,hx⟩ := List.mem_map.mp hz
      simpa [←hx] using Capacity.fits_member b (f x) (hb x)
    have hlen := Counting.length_le_cover _ _ hd hcover
    simp only [List.length_map,Counting.vectors_length,Capacity.catalogue_length] at hlen
    exact False.elim (Nat.not_lt_of_ge hlen hc)

def witness (f : Ports.Vec n → Capacity.Image) : Option (Ports.Vec n × Ports.Vec n × Fin n) := do
  let (x,y) ← find f (Counting.vectors n)
  let i ← firstDifference x y
  some (x,y,i)

theorem B3_T5_witness (f : Ports.Vec n → Capacity.Image) (b : Capacity.Widths)
    (hb : ∀ x, Capacity.Fits b (f x)) (hc : Capacity.slots b < 2^n) :
    ∃ x y i, witness f = some (x,y,i) ∧ f x = f y ∧ Ports.read x i ≠ Ports.read y i := by
  obtain ⟨x,y,hfind,hne,he⟩ := B3_T5_find_collision f b hb hc
  cases hd : firstDifference x y with
  | none => exact False.elim (hne ((difference_none x y).mp hd))
  | some i => exact ⟨x,y,i,by simp [witness,hfind,hd],he,difference_sound x y i hd⟩

theorem wrong_on_one_side (observe : D → Fin n → Option Bool)
    (f : Ports.Vec n → D) (x y : Ports.Vec n) (i : Fin n)
    (he : f x = f y) (hd : Ports.read x i ≠ Ports.read y i) :
    ¬ (observe (f x) i = some (Ports.read x i) ∧
        observe (f y) i = some (Ports.read y i)) := by
  rintro ⟨hx,hy⟩
  rw [he] at hx
  exact hd (Option.some.inj (hx.symm.trans hy))

end B3.Collision
