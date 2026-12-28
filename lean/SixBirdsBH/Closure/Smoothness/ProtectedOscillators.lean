import SixBirdsBH.Closure.Smoothness.ProtectedModes

/-! Ordered oscillator cores. Only the canonical number/creation relations
and vacuum are needed. Neither normalized occupation embeddings nor
orthogonal code states are hypotheses. -/
noncomputable section
open scoped InnerProductSpace
namespace SixBirdsBH.Closure.Smoothness.ProtectedOscillators
open SixBirdsQGGR SixBirdsBH.Evaporation ProtectedSlots ProtectedModes
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000

variable {F H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [DecidableEq F] {n : ℕ}

structure Canonical (a N : Rows F H) : Prop where
  symm : ∀ b i u v, ⟪N b i u,v⟫_ℂ = ⟪u,N b i v⟫_ℂ
  raise : ∀ b i d j v, N b i (a d j v) =
    a d j (N b i v) + if b = d ∧ i = j then a d j v else 0
  next : ∀ b i u v, ⟪a b i u,a b i v⟫_ℂ = ⟪u,v⟫_ℂ + ⟪u,N b i v⟫_ℂ

variable {a N : Rows F H} (h : Canonical a N)

include h in
theorem number_eigen (b : Bool) (i : Mode F) (d : Bool) (j : Mode F) (k : ℕ)
    (v : H) (z : ℂ) (hv : N b i v = z • v) :
    N b i (number (a d j) k v) =
      (z + if b = d ∧ i = j then (k:ℂ) else 0) • number (a d j) k v := by
  induction k with
  | zero => simpa [number] using hv
  | succ k ih =>
    by_cases he : b = d ∧ i = j
    · simp only [number,map_smul,h.raise,ih,if_pos he,Nat.cast_succ,← add_assoc,add_smul,
        one_smul,smul_add]
      simp only [map_add,map_smul,smul_add,smul_smul,mul_comm]
    · simp [number,map_smul,h.raise,ih,he,smul_smul,mul_comm]

include h in
theorem number_inner (d : Bool) (j : Mode F) (k : ℕ) (u v : H) (hv : N d j v = 0) :
    ⟪number (a d j) k u,number (a d j) k v⟫_ℂ = ⟪u,v⟫_ℂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh := number_eigen h d j d j k v 0 (by rw [hv,zero_smul])
    simp only [and_self, if_true, zero_add] at hh
    have hc : ((Real.sqrt (k+1:ℝ)):ℂ)^2 = (k:ℂ)+1 := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ (k+1:ℝ))
    have hx : (Real.sqrt (k+1:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr
      (by positivity : 0 < (k+1:ℝ))).ne'
    rw [number,number,inner_smul_left,inner_smul_right,h.next,hh,inner_smul_right,ih]
    simp only [Complex.ofReal_div,Complex.ofReal_one,map_div₀,map_one,Complex.conj_ofReal]
    field_simp
    rw [hc]
    ring

include h in
theorem bank_eigen (b : Bool) (i : Mode F) (d : Bool) (x : Rails F n)
    (l : List (Mode F)) (hl : l.Nodup) (v : H) (z : ℂ) (hv : N b i v = z • v) :
    N b i (bank a d x l v) =
      (z + if b = d ∧ i ∈ l then ((x i.1 i.2).val : ℂ) else 0) • bank a d x l v := by
  induction l with
  | nil => simpa [bank] using hv
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    have he := number_eigen h b i d j (x j.1 j.2).val _ _ (ih hl.2)
    by_cases hi : i = j
    · subst j
      simpa [bank,hl.1] using he
    · simpa [bank,hi] using he

include h in
theorem bank_inner (d : Bool) (x : Rails F n) (l : List (Mode F)) (hl : l.Nodup)
    (u v : H) (hv : ∀ i, N d i v = 0) :
    ⟪bank a d x l u,bank a d x l v⟫_ℂ = ⟪u,v⟫_ℂ := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    have he := bank_eigen h d j d x l hl.2 v 0 (by simp [hv])
    simp only [hl.1,and_false,if_false,add_zero,zero_smul] at he
    exact (number_inner h d j (x j.1 j.2).val _ _ he).trans (ih hl.2)

variable [Fintype F]

def prepare (a : Rows F H) (x : Rails F n × Rails F n) (v : H) :=
  bank a false x.1 (enumeration F) (bank a true x.2 (enumeration F) v)

def value (x : Rails F n × Rails F n) (b : Bool) (i : Mode F) : ℕ :=
  if b then (x.2 i.1 i.2).val else (x.1 i.1 i.2).val

include h in
theorem prepare_eigen (x : Rails F n × Rails F n) (v : H) (hv : ∀ b i, N b i v = 0)
    (b : Bool) (i : Mode F) :
    N b i (prepare a x v) = (value x b i:ℂ) • prepare a x v := by
  have hn : (enumeration F).Nodup := Finset.nodup_toList _
  have he := bank_eigen h b i true x.2 _ hn v 0 (by simp [hv])
  have hg := bank_eigen h b i false x.1 _ hn _ _ he
  cases b <;> simpa [prepare,enumeration,value] using hg

include h in
theorem orthogonal (x y : Rails F n × Rails F n) (u v : H)
    (hu : ∀ b i, N b i u = 0) (hv : ∀ b i, N b i v = 0) :
    ⟪prepare a x u,prepare a y v⟫_ℂ = if x=y then ⟪u,v⟫_ℂ else 0 := by
  have hn : (enumeration F).Nodup := Finset.nodup_toList _
  split
  · subst y
    have he (i : Mode F) : N false i (bank a true x.2 (enumeration F) v) = 0 := by
      simpa using bank_eigen h false i true x.2 _ hn v 0 (by simp [hv])
    exact (bank_inner h false x.1 _ hn _ _ he).trans (bank_inner h true x.2 _ hn _ _ (hv true))
  · rename_i hne
    by_contra ht
    have eq (b : Bool) (i : Mode F) : value x b i = value y b i := by
      have hh := h.symm b i (prepare a x u) (prepare a y v)
      rw [prepare_eigen h x u hu, prepare_eigen h y v hv,
        inner_smul_left,inner_smul_right,map_natCast] at hh
      exact_mod_cast mul_right_cancel₀ ht hh
    apply hne
    apply Prod.ext
    · funext i r
      exact Fin.ext (eq false (i,r))
    · funext i r
      exact Fin.ext (eq true (i,r))

#print axioms number_eigen
#print axioms number_inner
#print axioms bank_eigen
#print axioms bank_inner
#print axioms prepare_eigen
#print axioms orthogonal
end SixBirdsBH.Closure.Smoothness.ProtectedOscillators
