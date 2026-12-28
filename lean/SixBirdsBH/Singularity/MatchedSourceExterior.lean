import SixBirdsBH.Singularity.MatchedSourceWeights

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Sphere
variable {W Z M a b c γ r s t R u D : ℝ} {E F : Form}

/-- The homogeneous contribution has three scalar readouts only
after quarter-turn invariance on both slots has been checked.
Entries are in units of κ T, before trace reversal. -/
inductive Base (W D a : ℝ) (T : Form) : ℝ → Prop where
  | advance (γ : ℝ) (k : |T 0 0| ≤ a*W) (n : |T 1 1| ≤ a*W)
      (p : |joint T| ≤ a*W) : Base W D a T γ
  | early (k : |T 0 0| ≤ a*W) (n : |T 1 1| ≤ a*D)
      (p : |joint T| ≤ a*Real.sqrt (W*D)) : Base W D a T 1
  | paid (γ : ℝ) (k : |T 0 0| ≤ a*W) (n : |T 1 1| ≤ a*(W+D))
      (p : |joint T| ≤ a*angles γ W D) : Base W D a T γ

structure Relative (W Z M u : ℝ) (T : Form) : Prop where
  nonneg : 0 ≤ u
  sym : Tᵀ = T
  k : |T 0 0| ≤ u*W
  n : |T 1 1| ≤ u*Z
  p : |joint T| ≤ u*M
  angular : ∀ i j, |alAnisotropy T i j| ≤ u*M
  transverse : sides T 0 / W + sides T 1 / Z ≤ u^2 * W

/-- Includes a possibly empty finite decomposition of the nonspherical
part. On the finite strip and late end every relative summand keeps
both transverse rows and its own angular block. -/
structure ExteriorData (T : Form) (W D c γ : ℝ) where
  abs : Form
  a : ℝ
  sym : absᵀ = abs
  rotation : quarterᵀ * abs * quarter = abs
  nonneg : 0 ≤ a
  base : Base W D a abs γ
  count : ℕ
  fields : Fin count → Form
  limits : Fin count → ℝ
  pieces : ∀ i, Relative W (W+D) (angles γ W D) (limits i) (fields i)
  total : T = abs + ∑ i, fields i
  cost : a + ∑ i, limits i ≤ c/64

theorem ExteriorData.full_bill (e : ExteriorData E W D c γ) (hw : 0 < W) (hd : 0 ≤ D) :
    Bounds W (W+D) (angles γ W D) (e.a + ∑ i, e.limits i) (rev nullMetric4D nullMetric4D E) := by
  apply Bounds.reverse
  have hb : Bounds W (W+D) (angles γ W D) e.a e.abs := by
    have apply_base (T : Form) (a γ : ℝ) (hs : Tᵀ = T) (hq : quarterᵀ*T*quarter = T)
        (ha : 0 ≤ a) (h : Base W D a T γ) : Bounds W (W+D) (angles γ W D) a T := by
      cases h with
      | advance γ k n p => exact spatial hw hd ha hs hq k n p
      | early k n p => exact gap hw hd ha hs hq k n p
      | paid γ k n p => exact homogeneous ha hw (mixed hw hd).1 hs hq k n p
    exact apply_base _ _ _ e.sym e.rotation e.nonneg e.base
  have hr (i : Fin e.count) : Bounds W (W+D) (angles γ W D) (e.limits i) (e.fields i) := by
    have h := e.pieces i
    exact apparatus hw (by positivity) h.nonneg h.sym h.k h.n h.p h.angular h.transverse
  exact Eq.mp (congrArg (Bounds W (W+D) (angles γ W D) (e.a+∑ i, e.limits i)) e.total.symm)
    (hb.add (Bounds.sum _ _ hr Finset.univ))

theorem ExteriorData.actual (e : ExteriorData E W D c γ) (hc : 0 < c) (hw : 0 < W)
    (hd : 0 ≤ D) (hg : 0 ≤ γ) (hg' : γ ≤ 1) (hr : c*W ≤ r) (hs : c*(W+D) ≤ s)
    (ht : c*W ≤ t+R) :
    let A := block r R s t - rev nullMetric4D nullMetric4D E
    Positive (kinetic nullMetric4D A (step A γ)) :=
  full hc hw hd hg hg' hr hs ht (e.full_bill hw hd) e.cost
end Sphere

#print axioms Sphere.ExteriorData.full_bill
#print axioms Sphere.ExteriorData.actual
end SixBirdsBH.Singularity.MatchedSource
