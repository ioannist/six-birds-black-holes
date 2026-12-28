import SixBirdsBH.Replica.Gravitational.ThermalUVMemory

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

def oldHead (k j : ℕ) := (original s).head s.T (put s.radius_pos k)
  ((f k).comp (view s k)) j

def probe (A : Rates) (T : ℝ) (f : Payoffs) (k j : ℕ) :=
  A.run T (insert k) (f k) j

def probeRow (k j : ℕ) (u : ℝ) (z : Memory s.radius k) :=
  (liveArm s).next s.T (insert k) j (view s k z) u
    (probe (liveArm s) s.T f k j)

theorem write (k j : ℕ) (ht : t ∈ Icc 0 s.T) (z : Memory s.radius k)
    (hu : u ∈ domain s.l) (hv : v ∈ Icc 0 u)
    (ih : ∀ a ∈ domain s.l, ∀ b,
      oldHead s f k j ((t,b),angle s a) =
      probe (liveArm s) s.T f k j ((t,view s k b),a)) :
    (original s).next s.T (put s.radius_pos k) j (oldHead s f k j)
        ((t,z),angle s u,angle s v) =
      probeRow s f k j u z (t,v) := by
  let x := angle s u
  let y := angle s v
  let e (x : Cell s.l) := energyAt s.l s.Φ x
  change oldHead s f k j
    ((t,put s.radius_pos k j (s.T-t,e x-e y,z)),angle s v) = _
  rw [ih v ⟨hv.1,hv.2.trans hu.2⟩]
  unfold e
  rw [unclip s ht]
  unfold x y angle
  rw [en_angle s.h,en_angle s.h]
  rfl

theorem transport_row (k j : ℕ) (ht : t ∈ Icc 0 s.T) (z : Memory s.radius k)
    (hu : u ∈ domain s.l)
    (ih : ∀ a ∈ domain s.l, ∀ b,
      oldHead s f k j ((t,b),angle s a) =
      probe (liveArm s) s.T f k j ((t,view s k b),a)) :
    (original s).transfer s.T (put s.radius_pos k) j (oldHead s f k j)
        ((t,z),angle s u) = (liveArm s).row u (probeRow s f k j u z) t := by
  let q := (original s).next s.T (put s.radius_pos k) j (oldHead s f k j)
  let r : SingleTest s.l := ⟨fun y => q ((t,z),angle s u,y),by fun_prop⟩
  refine (change s.h s.g s.hΦ s.hΩ hu r).trans ?_
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le hu.1] at hv
  exact congrArg (fun a => (liveArm s).jump (u,v) * a)
    (write s f k j ht z hu hv ih)

#print axioms oldHead
#print axioms probe
#print axioms probeRow
#print axioms write
#print axioms transport_row
end SixBirdsBH.Replica.Gravitational.ThermalUV
