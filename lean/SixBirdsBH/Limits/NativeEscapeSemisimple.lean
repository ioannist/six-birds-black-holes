import Mathlib.Topology.Separation.Connected
import Mathlib.Topology.Instances.Matrix
import Mathlib.GroupTheory.Solvable
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Tactic.LinearCombination

/-! Recognition over the algebraic closure for the real form in the
Becker–Breuillard application. We prove the stronger abstract group fact
that every solvable normal subgroup is finite, including nonclosed ones. -/

noncomputable section
namespace SixBirdsBH.Limits.NativeEscapeSemisimple
open Matrix Subgroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev SLc (ι : Type*) [Fintype ι] [DecidableEq ι] := Matrix.SpecialLinearGroup ι ℂ

def shear {i j : ι} (h : i ≠ j) (t : ℂ) : SLc ι :=
  ⟨transvection i j t, det_transvection_of_ne i j h t⟩

@[simp] theorem shear_zero {i j : ι} (h : i ≠ j) : shear h 0 = 1 :=
  Subtype.ext (transvection_zero _ _)

@[simp] theorem shear_inv {i j : ι} (h : i ≠ j) (t : ℂ) : (shear h t)⁻¹ = shear h (-t) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  change transvection i j t * transvection i j (-t) = 1
  rw [transvection_mul_transvection_same i j h,add_neg_cancel,transvection_zero]

theorem continuous_shear {i j : ι} (h : i ≠ j) : Continuous (shear h) := by
  apply continuous_induced_rng.2
  change Continuous (fun t : ℂ => transvection i j t)
  apply continuous_matrix
  intro a b
  simp only [transvection, add_apply, single_apply]
  split <;> first | exact continuous_const.add continuous_id | exact continuous_const

theorem finite_center : ((center (SLc ι)) : Set (SLc ι)).Finite := by
  letI : NeZero (max (Fintype.card ι) 1) := ⟨by omega⟩
  letI : Finite (center (SLc ι)) :=
    Finite.of_equiv _ (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity
      (n:=ι) (R:=ℂ)).symm.toEquiv
  exact Set.toFinite _

theorem commute_shear {H : Subgroup (SLc ι)} [hH : H.Normal]
    (hd : ((⁅H,H⁆ : Subgroup (SLc ι)) : Set (SLc ι)).Finite)
    {A : SLc ι} (ha : A ∈ H) {i j : ι} (h : i ≠ j) (t : ℂ) :
    A * (shear h t * A * (shear h t)⁻¹) = (shear h t * A * (shear h t)⁻¹) * A := by
  let f := fun u : ℂ => ⁅A, shear h u * A * (shear h u)⁻¹⁆
  have hc : Continuous f := by
    unfold f
    simp only [commutatorElement_def]
    have ht := continuous_shear h
    exact ((continuous_const.mul ((ht.mul continuous_const).mul ht.inv)).mul
      continuous_const).mul ((ht.mul continuous_const).mul ht.inv).inv
  have hfin : (Set.range f).Finite := hd.subset (by
    rintro _ ⟨u,rfl⟩
    exact commutator_mem_commutator ha (hH.conj_mem A ha (shear h u)))
  letI : T1Space (SLc ι) :=
    inferInstanceAs (T1Space {M : Matrix ι ι ℂ // M.det = 1})
  have he : f t = f 0 := by
    by_contra hn
    exact (isPreconnected_range hc).infinite_of_nontrivial
      ⟨f t,⟨t,rfl⟩,f 0,⟨0,rfl⟩,hn⟩ hfin
  apply commutatorElement_eq_one_iff_mul_comm.mp
  exact he.trans (by simp [f,commutatorElement_def])

private theorem sandwich (A : Matrix ι ι ℂ) (i j : ι) (t : ℂ) :
    (A * transvection i j t * A) j i = (A * A) j i + A j i * t * A j i := by
  rw [transvection, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, add_apply]
  congr 1
  rw [Matrix.mul_apply, Fintype.sum_eq_single j]
  · rw [mul_single_apply_same]
  · intro k hk
    rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]

theorem off_diagonal {H : Subgroup (SLc ι)} [H.Normal]
    (hd : ((⁅H,H⁆ : Subgroup (SLc ι)) : Set (SLc ι)).Finite)
    {A : SLc ι} (ha : A ∈ H) {i j : ι} (h : i ≠ j) : A.val j i = 0 := by
  have e := commute_shear hd ha h 1
  rw [shear_inv] at e
  have he := congrArg (fun M : SLc ι => M.val j i) e
  change (A.val * (transvection i j (1 : ℂ) * A.val * transvection i j (-1 : ℂ))) j i =
    (transvection i j (1 : ℂ) * A.val * transvection i j (-1 : ℂ) * A.val) j i at he
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_transvection_apply_of_ne i j j i h,
    Matrix.mul_assoc (transvection i j (1 : ℂ) * A.val), Matrix.mul_assoc (transvection i j (1 : ℂ)),
    transvection_mul_apply_of_ne i j j i (Ne.symm h), ← Matrix.mul_assoc,
    sandwich, sandwich] at he
  apply sq_eq_zero_iff.mp
  linear_combination he / 2

theorem central_of_finite_derived {H : Subgroup (SLc ι)} [hH : H.Normal]
    (hd : ((⁅H,H⁆ : Subgroup (SLc ι)) : Set (SLc ι)).Finite) :
    H ≤ center (SLc ι) := by
  intro A ha
  have same (i j : ι) : A.val i i = A.val j j := by
    by_cases h : i = j
    · rw [h]
    have he := off_diagonal hd (hH.conj_mem A ha (shear h 1)) (Ne.symm h)
    rw [shear_inv] at he
    change (transvection i j (1 : ℂ) * A.val * transvection i j (-1 : ℂ)) i j = 0 at he
    rw [mul_transvection_apply_same, transvection_mul_apply_same,
      transvection_mul_apply_same, off_diagonal hd ha (Ne.symm h), off_diagonal hd ha h] at he
    linear_combination -he
  apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
  rcases isEmpty_or_nonempty ι with h | ⟨⟨k⟩⟩
  · exact ⟨1,one_pow _,Subsingleton.elim _ _⟩
  have hsc : scalar ι (A.val k k) = A.val := by
    ext i j
    by_cases h : i = j
    · subst j
      simpa using same k i
    · simp [h, off_diagonal hd ha (Ne.symm h)]
  refine ⟨A.val k k, ?_, hsc⟩
  have he := congrArg Matrix.det hsc
  simpa [A.property] using he

/-- Descend the derived series inside the ambient group. -/
theorem finite_solvable_normal (H : Subgroup (SLc ι)) [hH : H.Normal] [IsSolvable H] :
    (H : Set (SLc ι)).Finite := by
  let D := fun n => (derivedSeries H n).map H.subtype
  have h0 : D 0 = H := by
    simp only [D, derivedSeries_zero, ← MonoidHom.range_eq_map, range_subtype]
  have hs (n : ℕ) : D (n+1) = ⁅D n,D n⁆ := by
    simp only [D,derivedSeries_succ,map_commutator]
  have hn : ∀ n, (D n).Normal := by
    intro n
    induction n with
    | zero => rw [h0]; exact hH
    | succ n ih =>
      rw [hs]
      exact @Subgroup.commutator_normal _ _ _ _ ih ih
  have down : ∀ n, (D n : Set (SLc ι)).Finite → (H : Set (SLc ι)).Finite := by
    intro n
    induction n with
    | zero => rw [h0]; exact id
    | succ n ih =>
      intro hd
      rw [hs] at hd
      letI := hn n
      exact ih (finite_center.subset (central_of_finite_derived hd))
  obtain ⟨n,hbot⟩ := IsSolvable.solvable (G:=H)
  apply down n
  simp [D,hbot]

#print axioms commute_shear
#print axioms off_diagonal
#print axioms central_of_finite_derived
#print axioms finite_solvable_normal
end SixBirdsBH.Limits.NativeEscapeSemisimple
