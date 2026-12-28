import SixBirdsBH.Replica.Gravitational.WallWindDecay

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

variable {x x' y y' A B U L r m : ℝ} {Y : Fin D → ℝ}
  {F G : ℝ → ℝ → ℝ} {R : ℕ → ℝ → ℝ → ℝ}

variable (h : Kink b A F) (k : Kink b B G)
  (hX : ∀ i, |X i| ≤ b) (hY : ∀ i, |Y i| ≤ b) (hR : ∀ i, |X i-Y i| ≤ r)

variable (hg : Row b C g) (hm : 0 < m) (hj : ∀ x, |x| ≤ b → m ≤ g x)

variable {P : ℕ → ℝ} (t : WindControl lam b R P)
  {Z : (Fin D → ℝ) → (Fin D → ℝ)}

variable {b₀ : ℝ} (hb₀ : 0 < b₀)
  {vD : ℕ → ℝ → ℝ} (hv : driftSmall lam vD) (hw : wall lam < b)

variable {F' G' : ℝ → ℝ → ℝ}
  (hF : matchOn b F F') (hG : matchOn b G G')

def SignedGrid (R : ℕ → ℝ → ℝ → ℝ) (F G : ℝ → ℝ → ℝ) (g : ℝ → ℝ)
    (chart : ∀ d : ℕ, (Fin d → ℝ) → (Fin d → ℝ)) :=
  windLaw (lam := lam) R F G g chart ∧
  ∀ᶠ d : ℕ in atTop, Integrable (weighed lam R F G g (chart d)) (law lam d)

include hl bey hb₀ hv hw t hF hG

theorem transfer_wind (h : Projected hl F) (k : Projected hl G)
    (hg : ContDiff ℝ 2 g) (ht : ∀ x, 0 < g x) :
    SignedGrid (lam := lam) R F' G' g (displaced lam b₀ vD) := by
  have ha := ((wall_pos hl).trans hw).le
  obtain ⟨A,hA⟩ := h.price b ha
  obtain ⟨B,hB⟩ := k.price b ha
  obtain ⟨C,hC⟩ := smooth_row (first hg) b
  obtain ⟨m,hm,hj⟩ := cap_price hg.continuous ht ha
  have he : ∀ᶠ d : ℕ in atTop,
      weighed lam R F G g (displaced lam b₀ vD d) =ᵐ[law lam d]
        weighed lam R F' G' g (displaced lam b₀ vD d) := by
    filter_upwards [displaced_fits hl hb₀ hv hw] with d hd
    filter_upwards [hd] with X hx
    refine observed_eq ?_ hG hx g
    intro x h₁ y h₂
    exact congrArg (· * wind lam R X x y) (hF x h₁ y h₂)
  constructor
  · have hh := weighted_decay hl bey hA hB hC hm hj t hb₀ hv hw
    unfold windLaw at *
    exact hh.congr' (he.mono fun _ eq => congrArg (_ * ·) (integral_congr_ae eq))
  · filter_upwards [eventually_ge_atTop (2:ℕ),displaced_fits hl hb₀ hv hw,hv,he]
      with d hd hu hvd eq
    exact (weighed_int hl hA hB hC hm hj t hd (displaced_measurable hl b₀ hvd.1) hu).congr eq

omit bey t hF hG in
theorem plain_grid (h : Projected hl F) (k : Projected hl G) (hg : ContDiff ℝ 2 g)
    (ht : ∀ x, 0 < g x) (hF : matchOn b F F') (hG : matchOn b G G') :
    ∀ᶠ d in atTop, Integrable (fun X => observed (displaced lam b₀ vD d X) F' G' g)
      (law lam d) := by
  have ha := ((wall_pos hl).trans hw).le
  obtain ⟨A,hA⟩ := h.price b ha
  obtain ⟨B,hB⟩ := k.price b ha
  obtain ⟨m,hm,hj⟩ := cap_price hg.continuous ht ha
  filter_upwards [eventually_ge_atTop (2:ℕ),displaced_fits hl hb₀ hv hw,hv]
    with d hd hu hvd
  haveI := probability hl hd
  refine Integrable.congr (f := fun X => observed (displaced lam b₀ vD d X) F G g) ?_
    (hu.mono fun _ hx => observed_eq hF hG hx g)
  refine (integrable_const (A*B/m)).mono'
    ((observed_measurable hA.cont hB.cont hg.continuous).comp
      (displaced_measurable hl b₀ hvd.1)).aestronglyMeasurable ?_
  filter_upwards [hu] with X hx
  rw [Real.norm_eq_abs]
  exact hA.pair_lip.bounded_ratio (by omega) hB.pair_lip hx hm hj

#print axioms SignedGrid
#print axioms transfer_wind
#print axioms plain_grid
end SixBirdsBH.Replica.Gravitational.WallInverse
