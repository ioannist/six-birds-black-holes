import SixBirdsBH.Replica.Gravitational.MarkedWeights
import SixBirdsBH.Replica.Gravitational.MarkedCount

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
variable {h : 0 < l} {ha : 0 < a} {J : Band} {p : ℕ × Sample}

def rawNum (β : ℝ) (J : Band) (E v : ListOf D) :=
  (D : ℝ)⁻¹ * ∑ i ∈ slots E J, wt β E i * v i

theorem raw_eq (β : ℝ) (J : Band) (E v : ListOf D) (hs : (slots E J).Nonempty) :
    rawNum β J E v / rawNum β J E (fun _ => 1) = ∑ i, gibbs β E J i * v i := by
  have hd : (D : ℝ) ≠ 0 := by
    obtain ⟨i,_⟩ := hs
    have hD : 0 < D := Nat.zero_lt_of_lt i.isLt
    positivity
  simp only [rawNum,gibbs,filled,if_pos hs,BohrSourcePriors.population,mul_one,
    ite_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter,div_mul_eq_mul_div,← Finset.sum_div]
  exact mul_div_mul_left _ _ (inv_ne_zero hd)

theorem weighted_eq (h : 0 < l) (a Φ β : ℝ) (J : Band) (p : ℕ × Sample) (v : SingleTest l) :
    countMean (fun i => (region l Φ J).indicator (⇑(weight l Φ β * v))
      (live h a p.1 p.2 i)) =
    rawNum β J (X l a Φ p.1 p.2) (fun i => v (live h a p.1 p.2 i)) := by
  unfold countMean rawNum
  congr 1
  let E := X l a Φ p.1 p.2
  rw [← Finset.univ_inter (slots (X l a Φ p.1 p.2) J),← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : energyAt l Φ (live h a p.1 p.2 i) = E i := physical_value h Φ p.2 i
  have hs : live h a p.1 p.2 i ∈ region l Φ J ↔ i ∈ slots E J := by
    rw [region,mem_preimage,he]
    rcases J with _|⟨u,v⟩ <;> simp [window,slots]
  change (region l Φ J).indicator (⇑(weight l Φ β * v)) (live h a p.1 p.2 i) =
    if i ∈ slots E J then wt β E i * v (live h a p.1 p.2 i) else 0
  by_cases hu : i ∈ slots E J
  · rw [indicator_of_mem (hs.mpr hu),if_pos hu,ContinuousMap.mul_apply]
    change Real.exp (-(β * energyAt l Φ (live h a p.1 p.2 i))) * _ = _
    rw [he]; rfl
  · rw [indicator_of_notMem (mt hs.mp hu),if_neg hu]

theorem rich (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (hΦ : 0 < Φ) (hβ : 0 ≤ β)
    (hn : Tendsto n atTop atTop) (hm : Admitted h (SourceLimit.unitCost Φ l) J) :
    ∃ z, 0 < z ∧ ∀ᶠ p in physicalDraws h ha n, Rich β z (X l a Φ p.1 p.2) J := by
  have hc : 0 < SourceLimit.unitCost Φ l := by unfold SourceLimit.unitCost; positivity
  obtain ⟨z,K,hz,_,he⟩ := good_law bey h ha hc hβ hm
  refine ⟨z,hz,?_⟩
  have hs : ∀ᶠ p in physicalDraws h ha n,
      p.2 ∈ accepted h ha (SourceLimit.unitCost Φ l) β z K J p.1 := he.comp hn
  exact hs.mono fun _ hw => (kept hw).2

theorem initial_law (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (hΦ : 0 < Φ) (hβ : 0 ≤ β)
    (hn : Tendsto n atTop atTop) (hm : Admitted h (SourceLimit.unitCost Φ l) J)
    (v : SingleTest l) :
    Tendsto (fun p : ℕ × Sample => ∑ i, gibbs β (X l a Φ p.1 p.2) J i *
      v (live h a p.1 p.2 i)) (physicalDraws h ha n) (𝓝 (prior l Φ β J v)) := by
  obtain ⟨z,_,hz⟩ := rich bey h ha hΦ hβ hn hm
  have ht (f : SingleTest l) := band_both bey h ha hΦ hn J (weight l Φ β * f)
  refine ((ht v).div (ht 1) (denom h Φ β hm).ne').congr' ?_
  filter_upwards [hz] with p hp
  rw [Pi.div_apply,weighted_eq h a Φ β J p v,weighted_eq h a Φ β J p 1]
  exact raw_eq _ _ _ _ hp.1

#print axioms raw_eq
#print axioms weighted_eq
#print axioms rich
#print axioms initial_law
end SixBirdsBH.Replica.Gravitational.MarkedLimit
