import SixBirdsBH.Replica.Gravitational.WallWidthExpectation

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
variable {lam b₀ B R x y z S K A L m a c t J : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} {X Y : Fin d → ℝ}

open Joint
variable {D J₀ j : ℕ → ℕ} {F : ℕ → Type*} [∀ n, Fintype (F n)]

def slotsAt (c : ℝ) (D J₀ : ℕ) :=
  J₀ * 2^⌈c * (⌈12 * log (D:ℝ)/log (log (D:ℝ))⌉₊ : ℝ)/log 2⌉₊

abbrev CellsAt (c : ℝ) (D J₀ : ℕ) :=
  Fin J₀ × Fin (slotsAt c D J₀)

theorem slots_real (c : ℝ) (D J₀ : ℕ) :
    (slotsAt c D J₀ : ℝ) = Joint.head c D J₀ := by
  simp [slotsAt,Joint.head]

theorem cells_real (c : ℝ) (D J₀ : ℕ) :
    size (CellsAt c D J₀) = (J₀:ℝ) * (slotsAt c D J₀ : ℝ) := by
  simp [CellsAt,size]

def Stages (c : ℝ) (D J₀ j : ℕ → ℕ) (F : ℕ → Type*) [∀ n, Fintype (F n)] :=
  ∀ᶠ i in atTop, (1:ℝ) ≤ J₀ i ∧ (J₀ i:ℝ) ≤ log (D i) ∧
    (j i:ℝ) = Joint.head c (D i) (J₀ i) ∧ size (F i) = (J₀ i:ℝ)*(j i:ℝ)

theorem actual_stages (c : ℝ)
    (hs : ∀ᶠ i in atTop, (1:ℝ) ≤ J₀ i ∧ (J₀ i:ℝ) ≤ log (D i)) :
    Stages c D J₀ (fun i => slotsAt c (D i) (J₀ i)) (fun i => CellsAt c (D i) (J₀ i)) :=
  hs.mono fun _ h => ⟨h.1,h.2,slots_real _ _ _,cells_real _ _ _⟩

theorem Stages.applies (h : Stages c D J₀ j F) (hd : Tendsto D atTop atTop)
    (hc : 0 < c) (hL : 0 ≤ L) :
    Schedule atTop c L (fun i => (D i:ℝ)) (fun i => (J₀ i:ℝ))
      (fun i => diameter L (j i) (D i)) (fun i => size (F i)) := by
  refine ⟨tendsto_natCast_atTop_atTop.comp hd,hc,h.mono (fun _ x => ⟨x.1,x.2.1⟩),?_,?_⟩
  · filter_upwards [h] with i hi
    refine ⟨by unfold diameter; positivity,?_⟩
    rw [hi.2.2.1]
  · filter_upwards [h] with i hi
    rw [hi.2.2.2,hi.2.2.1]

#print axioms slotsAt
#print axioms CellsAt
#print axioms slots_real
#print axioms cells_real
#print axioms Stages
#print axioms actual_stages
#print axioms Stages.applies
end SixBirdsBH.Replica.Gravitational.WallInverse
