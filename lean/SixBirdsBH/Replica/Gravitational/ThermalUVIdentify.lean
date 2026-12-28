import SixBirdsBH.Replica.Gravitational.ThermalUVTransport

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalUV
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
set_option maxHeartbeats 560000
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {u v t r x y z δ ε b : ℝ} {n m k : ℕ}


open SoftClock hiding unitCost window prior weight
open TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium
open BohrThermalEmissionContinuumReturn BohrBeyRigidity SourceLimit MarkedLimit
variable {J : Band}

variable (s : Setup) (f : Payoffs)

theorem match_head (k j : ℕ) (ht : t ∈ Icc 0 s.T)
    (hu : u ∈ domain s.l) (z : Memory s.radius k) :
    oldHead s f k j ((t,z),angle s u) =
      probe (liveArm s) s.T f k j ((t,view s k z),u) := by
  induction j generalizing t u z with
  | zero =>
    change Real.exp (-t*(native s.h s.g s.Φ s.hΩ).hazard (bohrRawQAngleMap s.l u)) *
      f k (view s k z) = _
    rw [change_hazard s.h s.g s.hΦ s.hΩ hu]
    rfl
  | succ j ih =>
    let q := (original s).transfer s.T (put s.radius_pos k) j (oldHead s f k j)
    change (∫ x in (0:ℝ)..t,
      Real.exp (-(t-x)*(original s).hazard (angle s u)) * q ((x,z),angle s u)) =
      (liveArm s).step t u (probeRow s f k j u z)
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le ht.1] at hx
    have hh : x ∈ Icc 0 s.T := ⟨hx.1,hx.2.trans ht.2⟩
    exact congrArg₂ (· * ·)
      (congrArg (fun r => Real.exp (-(t-x)*r)) (change_hazard s.h s.g s.hΦ s.hΩ hu))
      (transport_row s f k j hh z hu (fun a ha b => ih hh ha b))

def oldTerm (k : ℕ) := first s.l s.Φ s.T (blank s.radius_pos k) (oldHead s f k k)
def term (A : Rates) (T : ℝ) (f : Payoffs) (k : ℕ) (u : ℝ) :=
  probe A T f k k ((T,start k (A.en u)),u)

theorem identify (k : ℕ) (hu : u ∈ domain s.l) :
    oldTerm s f k (angle s u) = term (liveArm s) s.T f k u := by
  change oldHead s f k k ((s.T,blank s.radius_pos k (energyAt s.l s.Φ (angle s u))),angle s u) = _
  rw [match_head s f k k (right_mem_Icc.mpr s.hT) hu,exported]
  unfold angle
  rw [en_angle s.h]
  rfl

theorem old_bound (k : ℕ) (hf : ∀ x, |f k x| ≤ M) (x : Cell s.l) :
    |oldTerm s f k x| ≤ M := by
  obtain ⟨u,hu,rfl⟩ := angle_covers s x
  rw [identify s f k hu]
  exact (liveArm s).run_le s.T (insert k) hf k s.hT hu.1 _

theorem old_value (k : ℕ) :
    s.nativeValue (s.books f k) k = prior s.l s.Φ s.β s.J (oldTerm s f k) := rfl

#print axioms match_head
#print axioms oldTerm
#print axioms term
#print axioms identify
#print axioms old_bound
#print axioms old_value
end SixBirdsBH.Replica.Gravitational.ThermalUV
