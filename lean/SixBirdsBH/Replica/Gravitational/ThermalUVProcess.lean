import SixBirdsBH.Replica.Gravitational.ThermalUVStep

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

variable {H : Type*} [MetricSpace H]
namespace Rates
variable (A : Rates) {V Z : Plane}

theorem step_cont {X : Type*} [TopologicalSpace X] {t u : X → ℝ} (ht : Continuous t)
    (hu : Continuous u) (f : X → Plane)
    (hf : Continuous (fun p : X × ℝ × ℝ => f p.1 p.2)) :
    Continuous (fun x => A.step (t x) (u x) (f x)) := by
  have hr : Continuous (fun p : X × ℝ => A.row (u p.1) (f p.1) p.2) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun (p : X × ℝ) v => A.jump (u p.1,v) * f p.1 (p.2,v)) ?_ (hu.comp continuous_fst)
    unfold Function.uncurry
    exact (by fun_prop : Continuous
      (fun p : (X × ℝ) × ℝ => A.jump (u p.1.1,p.2))).mul
        (hf.comp (show Continuous (fun p : (X × ℝ) × ℝ => (p.1.1,p.1.2,p.2)) by fun_prop))
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f:=fun x s => A.stay (t x-s) (u x) * A.row (u x) (f x) s) ?_ ht
  have ha := A.hazard_cont
  unfold Function.uncurry stay
  exact Continuous.mul (by fun_prop) hr

def iterate (V : Plane) : Plane :=
  ⟨fun p => A.step p.1 p.2 V,A.step_cont continuous_fst continuous_snd (fun _ => V)
    (V.continuous.comp continuous_snd)⟩

def tail : ℕ → Plane
  | 0 => 1
  | n+1 => A.iterate (tail n)

def mass (k : ℕ) : Plane := A.tail k - A.tail (k+1)

variable (T : ℝ) (W : Writer H)

def next (k : ℕ) (m : H) (u : ℝ) (V : Score H ℝ) : Plane :=
  ⟨fun p => V ((p.1,W k (T-p.1,A.en u - A.en p.2,m)),p.2),by fun_prop⟩

def advance (k : ℕ) (V : Score H ℝ) : Score H ℝ := by
  let f (p : (ℝ × H) × ℝ) := A.next T W k p.1.2 p.2 V
  exact ⟨fun p => A.step p.1.1 p.2 (f p),
    A.step_cont (continuous_fst.comp continuous_fst) continuous_snd f
      (by unfold f next; simp only [ContinuousMap.coe_mk];fun_prop)⟩

def run (f : C(H,ℝ)) : ℕ → Score H ℝ
  | 0 => ⟨fun p => A.stay p.1.1 p.2 * f p.1.2,by
      have ha := A.hazard_cont
      unfold stay
      fun_prop⟩
  | k+1 => A.advance T W k (run f k)

end Rates

#print axioms Rates.step_cont
#print axioms Rates.iterate
#print axioms Rates.tail
#print axioms Rates.mass
#print axioms Rates.next
#print axioms Rates.advance
#print axioms Rates.run
end SixBirdsBH.Replica.Gravitational.ThermalUV
