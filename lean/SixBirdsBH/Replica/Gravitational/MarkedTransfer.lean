import SixBirdsBH.Replica.Gravitational.MarkedKernels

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
variable {h : 0 < l} {ha : 0 < a} {R : ∀ d, Reference d} {p : ℕ × Sample}
variable (g Φ : ℝ) (hΩ : 0 < Ω) (T : ℝ) (W : Writer H)

def work (h : 0 < l) (k : ℕ) (V : Score H (Cell l)) (q : ℝ × H) : SquareTest l :=
  test g Φ hΩ (((native h g Φ hΩ).next T W k V).curry q)

theorem work_compact (h : 0 < l) (k : ℕ) (V : Score H (Cell l)) :
    IsCompact (work g Φ hΩ T W h k V '' (Icc 0 T ×ˢ univ)) := by
  apply (isCompact_Icc.prod isCompact_univ).image
  let F := ((native h g Φ hΩ).next T W k V).curry
  have he : work g Φ hΩ T W h k V = fun q => (test g Φ hΩ (1 : SquareTest l)) * F q := by
    funext q
    ext z
    simp [work,test,F]
  rw [he]
  exact continuous_const.mul F.continuous

theorem finite_transfer (E : ListOf D) (B : Coupling D)
    (k : ℕ) (V : Score H (Fin D)) (q : ℝ × H) (i : Fin D) :
    (chain E B g hΩ).transfer T W k V (q,i) =
      ∑ j, bohrSimpleTransitionRate E B g Ω i j *
        V ((q.1,W k (T-q.1,E i-E j,q.2)),j) := integral_count _

theorem transfer_diff (h : 0 < l) (ha : 0 < a) (R : ∀ d, Reference d)
    (p : ℕ × Sample) (k : ℕ) (V : Score H (Cell l)) (P : Score H (Fin p.1))
    (q : ℝ × H) (i : Fin p.1) (e : Fin p.1 → ℝ)
    (he : ∀ z j, |P ((q.1,z),j) - V ((q.1,z),here h (a := a) p j)| ≤ e j) :
    let A := native h g Φ hΩ
    let B := actual h ha g Φ hΩ R p
    |B.transfer T W k P (q,i) - A.transfer T W k V (q,here h (a := a) p i)| ≤
      (∑ j, B.kernel (i,j) * e j) + |err h ha R p (work g Φ hΩ T W h k V q) i| := by
  intro A B
  let x := here h (a := a) p
  let u := (A.next T W k V).curry q
  refine (abs_sub_le _ (∑ j, B.kernel (i,j) * u (x i,x j)) _).trans (add_le_add ?_ ?_)
  · have hs : B.transfer T W k P (q,i) =
        ∑ j, B.kernel (i,j) * B.next T W k P (q,i,j) := integral_count _
    rw [hs,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg (B.positive _ _)]
    apply mul_le_mul_of_nonneg_left _ (B.positive _ _)
    have hx (y : Fin p.1) : A.en (x y) = B.en y := physical_value h Φ p.2 y
    change |P ((q.1,W k (T-q.1,B.en i - B.en j,q.2)),j) -
      V ((q.1,W k (T-q.1,A.en (x i) - A.en (x j),q.2)),x j)| ≤ _
    rw [hx,hx]
    exact he _ _
  · exact le_of_eq (congrArg (fun z : ℝ => |z|) (physical_err h ha g Φ hΩ R p u i))

#print axioms work_compact
#print axioms finite_transfer
#print axioms transfer_diff
end SixBirdsBH.Replica.Gravitational.MarkedLimit
