import SixBirdsBH.Closure.Smoothness.JumpUniform
import SixBirdsBH.Closure.Smoothness.JumpFlag

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.GuardedJump
open Filter Set Real
open scoped Topology BigOperators
set_option maxHeartbeats 1300000
variable {x y t z p e u : ℝ}

variable {C : Type} [Fintype C] {k : ℝ}

def spent (C : Type) [Fintype C] : ℝ := log 2 / (32*((Fintype.card C:ℝ)+1))

theorem reserve (C : Type) [Fintype C] :
    0 < spent C ∧ (Fintype.card C:ℝ)*(2*spent C) < log 2/8 := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc : 0 ≤ (Fintype.card C:ℝ) := by positivity
  unfold spent
  refine ⟨by positivity,?_⟩
  field_simp
  nlinarith

/-- Two possibly null new outcomes at each pre-existing record. -/
def drop (F : Block → ℝ) (A : C → Block) (B : C → Bool → Block) :=
  ((∑ i, F (A i)) - ∑ i, (F (B i true) + F (B i false)))/log 2

theorem strict (F : Block → ℝ) (f : C → Flag) (A : C → Block) (B : C → Bool → Block)
    (hf : ∑ i, (f i).p = 1)
    (hstep : ∀ i, F (f i).before-2*F (f i).after = (f i).p * log 2)
    (hA : ∀ i, |F (A i)-F (f i).before| ≤ spent C)
    (hB : ∀ i s, |F (B i s)-F (f i).after| ≤ spent C) :
    3/4 < drop F A B := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hh (i : C) : (f i).p*log 2 - 3*spent C ≤
      F (A i) - (F (B i true) + F (B i false)) := by
    linarith [(abs_le.mp (hA i)).1,(abs_le.mp (hB i true)).2,
      (abs_le.mp (hB i false)).2,hstep i]
  have hu := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hh i)
  simp only [Finset.sum_sub_distrib,← Finset.sum_mul,hf,one_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at hu
  rw [drop,lt_div_iff₀ hp]
  linarith [(reserve C).2]

theorem jumps (C : Type) [Fintype C] (hk : 1 ≤ k) :
    ∃ r : ℝ, 0 < r ∧ ∀ (f : C → Flag) (A : C → Block) (B : C → Bool → Block)
      (D a E : ℝ), (∑ i, (f i).p) = 1 →
      (∀ i, Prices (A i) (f i).before D a k E) →
      (∀ i s, Prices (B i s) (f i).after D a k E) →
      D ≤ r → a ≤ r → a*log (2+E) ≤ r →
      3/4 < drop Block.vn A B ∧ 3/4 < drop Block.re A B := by
  obtain ⟨r,hr,h⟩ := uniform hk (reserve C).1
  refine ⟨r,hr,?_⟩
  intro f A B D a E hf hA hB hD ha haE
  exact ⟨strict _ f _ _ hf (fun i => (f i).first)
      (fun i => (h (hA i) hD ha haE).1) (fun i s => (h (hB i s) hD ha haE).1),
    strict _ f _ _ hf (fun i => (f i).two)
      (fun i => (h (hA i) hD ha haE).2) (fun i s => (h (hB i s) hD ha haE).2)⟩

#print axioms reserve
#print axioms strict
#print axioms jumps
end SixBirdsBH.Closure.Smoothness.GuardedJump
