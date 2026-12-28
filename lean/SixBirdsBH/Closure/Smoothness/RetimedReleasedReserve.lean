import SixBirdsBH.Closure.Smoothness.RetimedReleasedCharge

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

namespace Late
variable {u v w d Y : ℝ} (t : Loaded u v w d a k)

/-- The late compact test at the actual age. All other terms
stay at their original rates. No estimate on the released term
in the old fourth-power chart is used. -/
def Released (E I J R : Type) [AddCommGroup E] [Module ℝ E]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    (suffix : Constants) (G K c ℓ m B : ℝ) : Prop :=
  ∀ (g j A : Form) (p q κ : ℝ), 0 < q → j*g = 1 →
    (∀ x y, |g x y| ≤ |G|) → (∀ x y, |j x y| ≤ |K|) →
    (∀ v, q*c*dotProduct v v ≤ test (kinetic g A p) v) →
    ∀ z : Pieces E, ∀ Y U L₀ : ℝ, 1 ≤ Y → 0 < U → 0 ≤ L₀ →
    1 ≤ q*U*Y^t.σ → (1+8*|K| * |G|)*U*L₀ ≤ |suffix.width 1| →
    (∀ i w, |rev g j (κ • z.terms 1) i w| ≤
      L₀*L ℓ m^suffix.logs 1*(m^2/B^4) * min 1 ((m/B)^d*Y^(-t.p))) →
    (∀ i, i ≠ 1 → ∀ x y, |(κ • z.terms i) x y| ≤
      q*(share 7 c/amplify G K+(suffix.use (innerList true) i).raw k ℓ m B)) →
    ∀ (s : Fin 8 → FactorizedCQStep I J) (x y : Fin 4),
      Positive (kinetic g (remainder g j A z.measured κ) p) ∧
      (∑ i, (slot (s i) (compactRead g j κ q (z.terms i) x y)).stressVal) ≤ c/2 ∧
      ∀ (b : Fin 8 → Bool) (ρ : Density (R × I)),
        ∑ i, slotUnconditionedStress (slot (s i) (compactRead g j κ q (z.terms i) x y)) (b i) ρ.matrix =
          (compactRead g j κ q z.measured x y : ℂ)

theorem at_point {E : Type} [AddCommGroup E] [Module ℝ E] {G K B : ℝ}
    (suffix : Constants) (hm : 0 < M) (hb : 0 < B) (hc : 0 < c)
    (h : Pieces.CompactPoint E I J R (suffix.use (loadedList t)) G K c k ℓ M B) :
    Released t E I J R suffix G K c ℓ M B := by
  intro g j A p q κ hq hi hg hj he z Y U L₀ hy hu hL hqY hw hl rest
  apply h g j A p q κ hq hg hj he z
  intro i
  by_cases hh : i = 1
  · subst i
    exact entry t suffix hi hg hj hm hb hc hy hL hu hq hqY hw hl
  · intro x y
    rw [Constants.entry,(correct t).2.2.2 i hh,← Constants.entry]
    exact rest i hh x y
end Late

theorem installed_load {E : Type} [AddCommGroup E] [Module ℝ E]
    {u v w D₀ : ℝ} (front suffix band late : Constants) (G K : ℝ)
    (hak : a < k) (hk : k < 1/2) (t : Late.Loaded u v w D₀ a k)
    (hc : 0 < c) (hl : 0 < ℓ) {b d : ℝ} (hb : 0 < b) (hd : 0 < d)
    (B : ℝ → ℝ) (hw : ∀ᶠ m in atTop, b*m^(2/3:ℝ) ≤ B m ∧ B m ≤ d*m^(2/3:ℝ)) :
    ∀ᶠ m in atTop, (0 < B m ∧ 1 ≤ m/B m) ∧
      (∀ y : ℝ, 1 ≤ y →
       m^2/(B m)^4*Real.sqrt (B m/m)*(y^(-8:ℝ)/y^(-4-t.σ)) ≤
         (m/B m)^Piece.active.power k/m^2) ∧
      Pieces.CompactPoint E I J R (front.use (innerList false)) G K c k ℓ m (B m) ∧
      Late.Released t E I J R suffix G K c ℓ m (B m) ∧
      Pieces.ExteriorPoint E I J R (band.use (outerList .rank)) c k ℓ m (B m) ∧
      Pieces.ExteriorPoint E I J R
        (late.use (outerList (.late _ (Late.room t.s (t.slow.trans hak) hk t.band)))) c k ℓ m (B m) := by
  have he := physical_width hb hd hl B hw
  have hh : 0 < ℓ^(1/3:ℝ)/b := by positivity
  have hw' := he.mono (fun _ h => And.intro h.1 h.2.2)
  have hk' : k ∈ Set.Ioo (0:ℝ) 1 := ⟨t.s.trans (t.slow.trans hak),by linarith⟩
  have h₀ := Pieces.compact_point (E:=E) (I:=I) (J:=J) (R:=R)
    (front.use (innerList false)) G K hk' hc hl hh B hw'
  have h₁ := Pieces.compact_point (E:=E) (I:=I) (J:=J) (R:=R)
    (suffix.use (Late.loadedList t)) G K hk' hc hl hh B hw'
  have h₂ := Pieces.exterior_point (E:=E) (I:=I) (J:=J) (R:=R)
    (band.use (outerList .rank)) hk' hc hl hh B hw'
  have h₃ := Pieces.exterior_point (E:=E) (I:=I) (J:=J) (R:=R)
    (late.use (outerList (.late _ (Late.room t.s (t.slow.trans hak) hk t.band)))) hk' hc hl hh B hw'
  filter_upwards [h₀,h₁,h₂,h₃,he,eventually_gt_atTop 0] with m h₀ h₁ h₂ h₃ hm hp
  exact ⟨⟨hm.1,hm.2.1⟩,fun y hy => sound_cost (t.slow.trans (hak.trans hk))
    hy hp hm.1 hm.2.1 k,h₀,Late.at_point t suffix hp hm.1 hc h₁,h₂,h₃⟩
end Scale
end Source

#print axioms Source.Scale.Late.Released
#print axioms Source.Scale.Late.at_point
#print axioms Source.Scale.installed_load
end SixBirdsBH.Closure.Smoothness.NarrowStation
