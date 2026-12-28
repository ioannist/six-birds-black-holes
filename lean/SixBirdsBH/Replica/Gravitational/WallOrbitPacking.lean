import SixBirdsBH.Replica.Gravitational.WallOrbitLift

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium
variable {lam : ℝ} {f g : ℝ → ℝ}

open BohrSpectralQuantiles
variable {D : ℕ} {a b C K : ℝ} (hl : 0 < lam) (hd : 0 < D)

variable {X : Fin D → ℝ}

variable {V v : ℝ → ℝ}

open BohrBeyRigidity

variable (bey : BeyTheorem24)


variable {b₀ : ℝ} (hb₀ : 0 < b₀) (m : ℕ)

variable {P Q : ℕ → ℝ} {R T : ℝ}

open Metric
variable {B L : ℝ} (hB : 0 < B) (hL : 0 ≤ L) {e : ℕ → ℝ}


variable {S U : Type} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
  [MetricSpace U] [MeasurableSpace U] [BorelSpace U]


namespace Funnel
variable (q : Funnel S U B L e) (he : ∀ i, B ≤ e i) {s : Finset ℕ}
    (hs : ∀ i ∈ s, e i ≤ T)


theorem disk_price (hR : 0 ≤ R) : diskArea R ≤ (2*π)*exp R := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [cosh_eq]
  linarith [exp_le_exp.mpr (neg_le_self hR)]

def pointPrice (B : ℝ) := (2*π)*exp (2*(B/8)+B/2) / diskArea (B/2)

include hB in
theorem pointPrice_pos : 0 < pointPrice B :=
  div_pos (by positivity) (diskArea_pos (by positivity))

include he hs hB in
theorem pack (p : S) (ht : 0 ≤ T) (hp : ∀ i ∈ s, p ∈ ball (q.point i) (B/8)) :
    (s.card:ℝ) ≤ pointPrice B * exp T := by
  let A (i : ℕ) := ball (q.orbit p i) (B/2)
  let r := T + (2*(B/8)+B/2)
  have hr : 0 < r := by unfold r;positivity
  have hd : Set.PairwiseDisjoint (↑s) A := fun i _ j _ hij =>
    ball_disjoint_ball ((le_of_eq (by ring : B/2+B/2 = B)).trans (q.separate he p hij))
  have hi : (⋃ i ∈ s, A i) ⊆ ball (q.base p) r := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
    have hu : dist x (q.orbit p i) < B/2 := hx
    have hv : dist p (q.point i) < B/8 := hp i hi
    refine (dist_triangle x (q.orbit p i) (q.base p)).trans_lt ?_
    unfold r
    linarith [hs i hi,q.travel p i]
  have h₀ (i : ℕ) : q.plane (A i) = ENNReal.ofReal (diskArea (B/2)) :=
    q.plane_ball _ _ (by positivity)
  have h₁ (i : ℕ) : q.plane.real (A i) = diskArea (B/2) := by
    rw [measureReal_def,h₀,ENNReal.toReal_ofReal (diskArea_pos (by positivity)).le]
  have hc := measureReal_mono (μ := q.plane) hi
    (by rw [q.plane_ball _ _ hr];exact ENNReal.ofReal_ne_top)
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
    (fun i _ => by rw [h₀];exact ENNReal.ofReal_ne_top)] at hc
  simp only [h₁,Finset.sum_const,nsmul_eq_mul] at hc
  rw [measureReal_def,q.plane_ball _ _ hr,ENNReal.toReal_ofReal (diskArea_pos hr).le] at hc
  rw [pointPrice,div_mul_eq_mul_div,le_div_iff₀ (diskArea_pos (by positivity))]
  refine hc.trans ((disk_price hr.le).trans_eq ?_)
  rw [show r = 2*(B/8) + B/2 + T by unfold r;ring,exp_add]
  ring
end Funnel

#print axioms Funnel.disk_price
#print axioms Funnel.pointPrice
#print axioms Funnel.pointPrice_pos
#print axioms Funnel.pack
end SixBirdsBH.Replica.Gravitational.WallInverse
