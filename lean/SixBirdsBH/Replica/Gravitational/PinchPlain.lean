import SixBirdsBH.Replica.Gravitational.PinchCompress

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Pinch
open Filter MeasureTheory
open scoped BigOperators Topology
set_option maxHeartbeats 620000


variable {c n k m d : ℕ} {l q r : ℝ} {a b t : Fin c} {Q : Fin c → Fin c → ℝ}
open Polynomial

theorem poly {P : ℝ[X] → Prop} (p : ℝ[X]) (power : ∀ i : ℕ, P (X^i))
    (plus : ∀ f g, P f → P g → P (f + g)) (scale : ∀ (u : ℝ) f, P f → P (u • f)) :
    P p := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg => exact plus f g hf hg
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,← smul_eq_C_mul]
    exact scale _ _ (power n)

def plain (t : Fin c) := Algebra.adjoin ℝ { x : SynchronizedAlgebra c | ∃ d, d ≠ t ∧ x = Sym d }

theorem present (hn : a ≠ t) : Sym a ∈ plain t :=
  Algebra.subset_adjoin ⟨a,hn,rfl⟩

theorem scalar (hn : a ≠ t) (f : ℝ[X]) : eval a f ∈ plain t := by
  induction f using poly with
  | power i => rw [map_pow,Polynomial.aeval_X];exact pow_mem (present hn) _
  | plus f g hf hg => rw [map_add]; exact add_mem hf hg
  | scale u f hf => rw [map_smul];exact Subalgebra.smul_mem _ hf _

theorem outside {P : SynchronizedAlgebra c → Prop} {x : SynchronizedAlgebra c} (hx : x ∈ plain t)
    (basis : ∀ w : List (Fin c), t ∉ w → P (letters w))
    (zero : P 0) (plus : ∀ f g, P f → P g → P (f + g))
    (scale : ∀ (u : ℝ) f, P f → P (u • f)) : P x := by
  change x ∈ (plain t).toSubmodule at hx
  rw [plain,Algebra.adjoin_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ : ∃ w : List (Fin c), t ∉ w ∧ x = letters w := by
      induction hx using Submonoid.closure_induction_left with
      | one => exact ⟨[],by simp,rfl⟩
      | mul_left u hu v _ ih =>
        obtain ⟨i,hi,rfl⟩ := hu
        obtain ⟨w,hw,rfl⟩ := ih
        exact ⟨i::w,by simp [Ne.symm hi,hw],rfl⟩
    exact basis w hw
  | zero => exact zero
  | add _ _ _ _ hp hq => exact plus _ _ hp hq
  | smul r x _ hp => exact scale _ _ hp

#print axioms poly
#print axioms present
#print axioms scalar
#print axioms outside
end SixBirdsBH.Replica.Gravitational.Pinch
