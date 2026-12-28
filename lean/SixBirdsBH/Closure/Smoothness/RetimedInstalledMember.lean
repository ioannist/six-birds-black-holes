import SixBirdsBH.Closure.Smoothness.RetimedPreparedCuts
import SixBirdsBH.Closure.Smoothness.RetimedMeasuredPressure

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
variable {u v w d a : ℝ} {p : Frozen}

def Installed (p : Frozen) (b a : ℝ) (clock : Clock) {u v w d : ℝ}
    (t : Late.Loaded u v w d a p.k) (hak : a < p.k) (hk : p.k < 1/2) : Prop :=
  clock.σ = t.σ ∧ clock.Fits ∧
  ∀ (A : Type) [AddCommGroup A] [Module ℝ A]
    (front suffix band late : Constants) (G K c ℓ : ℝ), 0 < c → 0 < ℓ →
    ∀ (b₀ d₀ : ℝ), 0 < b₀ → 0 < d₀ → ∀ (B : ℝ → ℝ),
      (∀ᶠ m in atTop, b₀*m^(2/3:ℝ) ≤ B m ∧ B m ≤ d₀*m^(2/3:ℝ)) →
    ∀ᶠ m in atTop, (0 < B m ∧ 1 ≤ m/B m) ∧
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
        (visit : Visit H 𝒜) (energy : Travel E), Ready p b a clock visit energy

theorem install {b : ℝ} {clock : Clock} (tube : Tube p b) (ha : 0 < a)
    (hak : a < p.k) (hk : p.k < 1/2) (t : Late.Loaded u v w d a p.k)
    (hw : clock.Fits) (he : clock.σ = t.σ) : Installed p b a clock t hak hk := by
  refine ⟨he,hw,?_⟩
  intro A gA mA front suffix band late G K c ℓ hc hl b₀ d₀ hb hd B hB
  filter_upwards [installed_load (E:=A) (I:=Unit) (J:=Unit) (R:=Unit)
    front suffix band late G K hak hk t hc hl hb hd B hB] with m h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,fun _ _ _ _ _ _ _ _ _ visit energy =>
    prepare tube ha hak hw visit energy⟩

#print axioms Installed
#print axioms install
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
