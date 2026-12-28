import SixBirdsBH.Closure.Smoothness.RetimedRankCharges

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1050000
open scoped Matrix Kronecker Topology
open Filter
namespace Source
variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {P F G Z : A}

open SixBirdsBH.Singularity.MatchedSource SixBirdsBH.Singularity.MatchedSource.Sphere
open SixBirdsBH.Singularity.MatchedHistory SixBirdsBH.Singularity.MatchedHistoryCoframeAndStock
open Retimed SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
variable {I J R : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R]
namespace Scale
variable {W D M a c γ C r k z H ℓ : ℝ} {T : Form} {N : ℕ}

/-- Compact entries are *normalized trace reversals*. T is the
    unscaled physical stress, g is the metric and j its inverse. -/
def compactRead (g j : Form) (κ q : ℝ) (T : Form) :=
  q⁻¹ • rev g j (κ • T)

theorem compact_total (g j : Form) (κ q : ℝ) (T : Fin N → Form) :
    ∑ i, compactRead g j κ q (T i) = compactRead g j κ q (∑ i, T i) := by
  simp only [compactRead,rev,Finset.smul_sum,Matrix.mul_sum,Matrix.trace_sum,
    Finset.sum_div,Finset.sum_smul]
  simp only [← Finset.smul_sum,Finset.sum_sub_distrib]

theorem sign_test {g j : Form} (hi : j*g = 1) (t : ℝ) :
    rev g j (t • g) = (-t) • g := by
  rw [rev,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,four hi,
    show t*4/2 = t+t by ring,add_smul,neg_smul]
  abel

theorem raw_total (κ : ℝ) (T : Fin N → Form) :
    ∑ i, κ • T i = κ • ∑ i, T i := by rw [Finset.smul_sum]

theorem unscale {g j A : Form} {q p κ : ℝ} (hq : 0 < q)
    (h : Positive (kinetic g (q⁻¹ • A - compactRead g j κ q T) (q⁻¹*p))) :
    Positive (kinetic g (remainder g j A T κ) p) := by
  have he : kinetic g (q⁻¹ • A - compactRead g j κ q T) (q⁻¹*p) =
      q⁻¹ • kinetic g (remainder g j A T κ) p := by
    simp only [kinetic,remainder,compactRead,smul_add,smul_sub,mul_smul]
  rw [he] at h
  intro v hv
  obtain ⟨f,hf⟩ := SixBirdsBH.Singularity.MatchedSource.linear v
  have hu : 0 < test (q⁻¹ • kinetic g (remainder g j A T κ) p) v := h v hv
  rw [← hf,map_smul,smul_eq_mul,hf] at hu
  exact pos_of_mul_pos_right hu (inv_nonneg.mpr hq.le)

theorem rescale_floor {g A : Form} {p q : ℝ} (hq : 0 < q)
    (h : ∀ v, q*c*dotProduct v v ≤ test (kinetic g A p) v) :
    ∀ v, c*dotProduct v v ≤ test (kinetic g (q⁻¹ • A) (q⁻¹*p)) v := by
  intro v
  obtain ⟨f,hf⟩ := SixBirdsBH.Singularity.MatchedSource.linear v
  rw [show kinetic g (q⁻¹ • A) (q⁻¹*p) = q⁻¹ • kinetic g A p by
      rw [kinetic,kinetic,smul_add,mul_smul], ← hf,map_smul,smul_eq_mul,hf,
      ← div_eq_inv_mul,le_div_iff₀ hq]
  linarith [h v]

/-- At the active collars q=1. At all late dates q is the same positive
    clock value in both the geometric lower bound and every upper bound. -/
theorem compact_raw {g j A : Form} {q p κ : ℝ}
    (hc : 0 < c) (hq : 0 < q)
    (h : ∀ v, q*c*dotProduct v v ≤ test (kinetic g A p) v)
    (T : Fin N → Form) (u : Fin N → ℝ)
    (hp : ∀ i, 0 ≤ u i)
    (ht : ∀ i x y, |rev g j (κ • T i) x y| ≤ q*(u i/4)) (hu : ∑ i, u i ≤ c/2)
    (s : Fin N → FactorizedCQStep I J) (x y : Fin 4) :
    Positive (kinetic g (remainder g j A (∑ i, T i) κ) p) ∧
    (∑ i, (slot (s i) (compactRead g j κ q (T i) x y)).stressVal) ≤ c/2 ∧
    ∀ (b : Fin N → Bool) (ρ : Density (R × I)),
      ∑ i, slotUnconditionedStress (slot (s i) (compactRead g j κ q (T i) x y)) (b i) ρ.matrix =
        (compactRead g j κ q (∑ i, T i) x y : ℂ) := by
  have hh (i : Fin N) : ∑ r, ∑ t, compactRead g j κ q (T i) r t ^ 2 ≤ u i ^ 2 := by
    apply compact_sum (hp i)
    intro a b
    rw [compactRead,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hq),
       ← div_eq_inv_mul,div_le_iff₀ hq,mul_comm]
    exact ht i a b
  have hr := point (R:=R) hc (rescale_floor hq h) (fun i => compactRead g j κ q (T i))
    u hp hh hu s x y
  rw [compact_total] at hr
  exact ⟨unscale hq hr.1,hr.2⟩
end Scale
end Source

#print axioms Source.Scale.compactRead
#print axioms Source.Scale.compact_total
#print axioms Source.Scale.sign_test
#print axioms Source.Scale.raw_total
#print axioms Source.Scale.unscale
#print axioms Source.Scale.rescale_floor
#print axioms Source.Scale.compact_raw
end SixBirdsBH.Closure.Smoothness.NarrowStation
