import SixBirdsBH.Closure.Smoothness.RetimedLoadedCalibration
import SixBirdsBH.Closure.Smoothness.RetimedSameExterior
import SixBirdsBH.Closure.Smoothness.RetimedActualExhaustion

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

open SixBirdsBH.Singularity.Retirement Scale
variable {u v w d a b δ : ℝ} {p : Frozen} {clock : Clock}
    {A : Type} [AddCommGroup A] [Module ℝ A]
namespace Plateau

theorem small_width {cap : ℝ} (hc : 0 < cap) :
    ∃ δ : ℝ, 0 < δ ∧ δ < cap ∧ δ ≤ 1/10000 := by
  refine ⟨min (cap/2) (1/10000),lt_min (by positivity) (by norm_num),
    (min_le_left _ _).trans_lt (by linarith),min_le_right _ _⟩

/-- The inferred amplitude is fixed on the very dilation that
pays all four pressure estimates. The measured clocks, masks and
contexts come after this choice. -/
theorem one_member {t : Late.Loaded u v w d a p.k} {hak : a < p.k} {hk : p.k < 1/2}
    (h : Installed p b a clock t hak hk) (geo : ℝ → Geometry)
    (hg : ∀ᶠ M in atTop, (geo M).valid)
    (hδ : 0 < δ) (hw : δ ≤ 1/10000)
    (front suffix band late : Constants) (G K c ℓ : ℝ) (hc : 0 < c) (hl : 0 < ℓ)
    {b₀ d₀ : ℝ} (hb : 0 < b₀) (hd : 0 < d₀) (B : ℝ → ℝ)
    (hB : ∀ᶠ m in atTop, b₀*m^(2/3:ℝ) ≤ B m ∧ B m ≤ d₀*m^(2/3:ℝ)) :
    ∀ᶠ m in atTop, (∃! amplitude, (geo m).attains δ amplitude) ∧
      (0 < B m ∧ 1 ≤ m/B m) ∧
      (∀ y : ℝ, 1 ≤ y →
       m^2/(B m)^4*Real.sqrt (B m/m)*(y^(-8:ℝ)/y^(-4-t.σ)) ≤
         (m/B m)^Piece.active.power p.k/m^2) ∧
      Pieces.CompactPoint A Unit Unit Unit (front.use (innerList false)) G K c p.k ℓ m (B m) ∧
      Late.Released t A Unit Unit Unit suffix G K c ℓ m (B m) ∧
      Pieces.ExteriorPoint A Unit Unit Unit (band.use (outerList .rank)) c p.k ℓ m (B m) ∧
      Pieces.ExteriorPoint A Unit Unit Unit
        (late.use (outerList (.late _ (Late.room t.s (t.slow.trans hak) hk t.band)))) c p.k ℓ m (B m) ∧
      ∀ (E H 𝒜 : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [AddCommGroup H] [Module ℝ H] [Ring 𝒜] [Algebra ℂ 𝒜]
        (visit : Visit H 𝒜) (energy : Travel E), Ready p b a clock visit energy := by
  filter_upwards [hg,h.2.2 A front suffix band late G K c ℓ hc hl b₀ d₀ hb hd B hB]
    with m hm ha
  exact ⟨true_event _ hm hδ hw,ha⟩
end Plateau

#print axioms Plateau.small_width
#print axioms Plateau.one_member
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
