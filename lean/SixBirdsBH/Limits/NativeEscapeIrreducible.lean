import SixBirdsBH.Limits.NativeEscapeCurves

/-! Geometric irreducibility by moving a nonvanishing test through the
elementary generators. No topological connectedness assumption is used. -/
noncomputable section
namespace SixBirdsBH.Limits.NativeEscapeCurves
open NativeEscapeSemisimple MvPolynomial
variable {ι J : Type*} [Fintype ι] [DecidableEq ι]

/-- The two entries are the real and imaginary coordinates on the real
form, continued polynomially via the inverse transpose on SL. -/
def graph (A : SLc ι) : ι × ι × Bool → ℂ :=
  fun ⟨i,j,b⟩ => if b then (A.val i j - (A⁻¹).val j i)/(2*Complex.I)
    else (A.val i j + (A⁻¹).val j i)/2

theorem Path.evaluate {S : Set ℂ} {A : ℂ → SLc ι} (h : Path S A)
    (p : MvPolynomial (ι × ι × Bool) ℂ) :
    Regular S (fun t => eval (graph (A t)) p) := by
  apply Regular.poly
  rintro ⟨i,j,b⟩
  cases b
  · exact ((h.1 i j).add (h.2 j i)).divConst 2
  · exact ((h.1 i j).sub (h.2 j i)).divConst (2*Complex.I)

/-- No two proper polynomial zero sets cover the complex points. -/
def NoSplit {G : Type*} (e : G → J → ℂ) : Prop :=
  ∀ p q : MvPolynomial J ℂ, (∀ A, eval (e A) p * eval (e A) q = 0) →
    (∀ A, eval (e A) p = 0) ∨ ∀ A, eval (e A) q = 0

theorem graph_irreducible : NoSplit (graph (ι:=ι)) := by
  intro p q hz
  by_cases hp : ∀ A, eval (graph A) p = 0
  · exact Or.inl hp
  right
  push Not at hp
  obtain ⟨A,hA⟩ := hp
  have move (M : SLc ι) : ∀ B : SLc ι, eval (graph B) p ≠ 0 →
      eval (graph (B * M)) q = 0 := by
    refine induction_shear (fun M => ∀ B, eval (graph B) p ≠ 0 →
      eval (graph (B * M)) q = 0) ?_ ?_ M
    · intro B hb
      rw [mul_one]
      exact (mul_eq_zero.mp (hz B)).resolve_left hb
    intro i j h t C ih B hb
    have hc : Path Set.univ (fun u => B * shear h u) :=
      (Path.const B).mul (Path.shearPath h Regular.param)
    have hprod (u : ℂ) : eval (graph (B * shear h u)) p *
        eval (graph (B * shear h u * C)) q = 0 := by
      by_cases h0 : eval (graph (B * shear h u)) p = 0
      · exact mul_eq_zero_of_left h0 _
      exact mul_eq_zero_of_right _ (ih _ h0)
    rw [← mul_assoc]
    exact (hc.evaluate p).propagate ((hc.mul (Path.const C)).evaluate q) hprod
      (by simpa using hb) t
  intro B
  simpa only [mul_inv_cancel_left] using move (A⁻¹ * B) A hA

#print axioms graph_irreducible
end SixBirdsBH.Limits.NativeEscapeCurves
