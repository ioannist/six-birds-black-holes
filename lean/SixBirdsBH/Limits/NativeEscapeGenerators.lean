import SixBirdsBH.Limits.NativeEscapeSemisimple

/-! Elementary generation on the exact determinant-one carrier. This is
used for both irreducibility and the real point test. -/
noncomputable section
namespace SixBirdsBH.Limits.NativeEscapeSemisimple
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def pairScale (i k : ι) (a : ℂ) (j : ι) : ℂ :=
  if j = i then a else if j = k then a⁻¹ else 1

/-- Two successive signed row interchanges realize a reciprocal scaling. -/
theorem six_shears {i k : ι} (h : i ≠ k) {a : ℂ} (ha : a ≠ 0) :
    transvection i k a * (transvection k i (-a⁻¹) * (transvection i k a *
      (transvection i k (-1 : ℂ) * (transvection k i 1 * transvection i k (-1 : ℂ))))) =
      diagonal (pairScale i k a) := by
  ext u v
  have hn := Ne.symm h
  by_cases hu : u = i
  · subst u
    by_cases hv : v = i
    · subst v
      simp [transvection, Matrix.add_mul, single_mul_apply_of_ne, h, hn, pairScale, ha]
    · by_cases hk : v = k
      · subst v
        simp [transvection, Matrix.add_mul, single_mul_apply_of_ne, h, hn, ha]
      · simp [transvection, Matrix.add_mul, single_mul_apply_of_ne, h, hn,
          Ne.symm hv, Ne.symm hk]
  · by_cases hk : u = k
    · subst u
      by_cases hv : v = i
      · subst v
        simp [transvection, Matrix.add_mul, single_mul_apply_of_ne, h, hn, ha]
      · by_cases hk' : v = k
        · subst v
          simp [transvection, Matrix.add_mul, single_mul_apply_of_ne, h, hn, pairScale]
        · simp [transvection, Matrix.add_mul, single_mul_apply_of_ne, h, hn,
            Ne.symm hv, Ne.symm hk']
    · simp [transvection, Matrix.add_mul, single_mul_apply_of_ne, hu, hk, pairScale,
        Matrix.diagonal_apply, Matrix.one_apply, Ne.symm hu]

private theorem diagonal_from_shears (P : Matrix ι ι ℂ → Prop) (h1 : P 1)
    (ht : ∀ i j : ι, i ≠ j → ∀ t : ℂ, P (transvection i j t))
    (hm : ∀ A B, P A → P B → P (A * B))
    (d : ι → ℂ) (hd : (diagonal d).det = 1) : P (diagonal d) := by
  have pair {i k : ι} (h : i ≠ k) {a : ℂ} (ha : a ≠ 0) :
      P (diagonal (pairScale i k a)) ∧ (diagonal (pairScale i k a)).det = 1 := by
    rw [← six_shears h ha]
    refine ⟨hm _ _ (ht i k h _) (hm _ _ (ht k i h.symm _) (hm _ _ (ht i k h _)
      (hm _ _ (ht i k h _) (hm _ _ (ht k i h.symm _) (ht i k h _))))), ?_⟩
    simp [Matrix.det_mul, det_transvection_of_ne, h, h.symm]
  rcases isEmpty_or_nonempty ι with h | ⟨⟨k⟩⟩
  · rwa [Subsingleton.elim (diagonal d) 1]
  suffices hh : ∀ s : Finset ι, ∀ b : ι → ℂ, (diagonal b).det = 1 →
      (∀ j, j ≠ k → j ∉ s → b j = 1) → P (diagonal b) from
    hh Finset.univ d hd (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro b hb he
    have hk : b k = 1 := by
      rw [det_diagonal, Fintype.prod_eq_single k (fun j hj => he j hj (by simp))] at hb
      exact hb
    have ho : b = fun _ => 1 := funext (fun j => by
      by_cases h : j = k
      · exact h.symm ▸ hk
      · exact he j h (by simp))
    rwa [ho, diagonal_one]
  | @insert i s hi ih =>
    intro b hb he
    by_cases h : i = k
    · exact ih b hb (fun j hj hjs => he j hj (by simp [h,hj,hjs]))
    have ha : b i ≠ 0 := by
      intro hz
      rw [det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) hz] at hb
      exact zero_ne_one hb
    let u := pairScale i k (b i)
    let v := pairScale i k (b i)⁻¹
    have hu := pair h ha
    have hv := pair h (inv_ne_zero ha)
    have hdet : (diagonal (v * b)).det = 1 := by
      change (diagonal (fun j => v j * b j)).det = 1
      rw [← diagonal_mul_diagonal, Matrix.det_mul, hb, hv.2, one_mul]
    have hc : P (diagonal (v * b)) := by
      apply ih _ hdet
      intro j hj hjs
      by_cases hji : j = i
      · subst j
        simp [v, pairScale, ha]
      · simp [v, pairScale, hji, hj, he j hj (by simp [hji, hjs])]
    have hab : diagonal u * diagonal (v * b) = diagonal b := by
      rw [diagonal_mul_diagonal]
      congr 1
      ext j
      by_cases hji : j = i
      · subst j
        simp [u,v,pairScale,ha]
      · by_cases hj : j = k
        · subst j
          simp [u,v,pairScale,hji,ha]
        · simp [u,v,pairScale,hji,hj]
    rw [← hab]
    exact hm _ _ hu.1 hc

/-- Translate polynomial tests by one shear at a time, keeping the
determinant constraint on all intermediate products. -/
theorem induction_shear (P : SLc ι → Prop) (h1 : P 1)
    (hs : ∀ (i j : ι) (h : i ≠ j) (t : ℂ) (A : SLc ι), P A → P (shear h t * A))
    (A : SLc ι) : P A := by
  let Q : Matrix ι ι ℂ → Prop := fun M =>
    ∃ B : SLc ι, B.val = M ∧ ∀ C, P C → P (B * C)
  have ho : Q 1 := ⟨1,rfl,by simp⟩
  have ht (i j : ι) (h : i ≠ j) (t : ℂ) : Q (transvection i j t) :=
    ⟨shear h t,rfl,hs i j h t⟩
  have hm : ∀ B C, Q B → Q C → Q (B * C) := by
    rintro _ _ ⟨B,rfl,hB⟩ ⟨C,rfl,hC⟩
    exact ⟨B*C,rfl,fun D hD => (mul_assoc B C D).symm ▸ hB _ (hC D hD)⟩
  obtain ⟨B,he,hB⟩ := diagonal_transvection_induction Q A.val
    (fun d hd => diagonal_from_shears Q ho ht hm d (hd.trans A.property))
    (fun t => ht t.i t.j t.hij t.c) hm
  have e : B = A := Subtype.ext he
  simpa [e] using hB 1 h1

#print axioms six_shears
#print axioms induction_shear
end SixBirdsBH.Limits.NativeEscapeSemisimple
