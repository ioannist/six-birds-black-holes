import SixBirdsBH.Replica.Gravitational.CenteredEditClass

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


variable {A R B S : ℕ → Coupling D} {a r b e : Coupling D}

theorem Bill.limit (ha : Tendsto A atTop (𝓝 a)) (h : ∀ i, Bill (A i) M) :
    Bill a M := by
  refine ⟨(h 0).1,fun Y => ?_⟩
  have ht : Continuous (fun X : Coupling D => (X*Y).trace) :=
    (continuous_id.mul continuous_const).matrix_trace
  exact le_of_tendsto' ((ht.continuousAt.tendsto.comp ha).norm) fun i => (h i).2 Y

theorem Near.limit (ha : Tendsto A atTop (𝓝 a)) (hr : Tendsto R atTop (𝓝 r))
    (h : ∀ i, Near (A i) (R i) M δ) : Near a r M δ :=
  ⟨le_of_tendsto' ha.norm fun i => (h i).live,
   le_of_tendsto' hr.norm fun i => (h i).ref,
   le_of_tendsto' (ha.sub hr).norm fun i => (h i).change⟩

theorem Local.limit (ha : Tendsto A atTop (𝓝 a)) (hr : Tendsto R atTop (𝓝 r))
    (h : ∀ i, Local (A i) (R i) M δ) : Local a r M δ :=
  ⟨Bill.limit ha fun i => (h i).live, Bill.limit hr fun i => (h i).ref,
   Bill.limit (ha.sub hr) fun i => (h i).change⟩

theorem Stable.limit (ha : Tendsto A atTop (𝓝 a)) (hr : Tendsto R atTop (𝓝 r))
    (hb : Tendsto B atTop (𝓝 b)) (he : Tendsto S atTop (𝓝 e))
    (h : ∀ i, Stable (A i) (R i) (B i) (S i) M δ) : Stable a r b e M δ :=
  ⟨Near.limit ha hr fun i => (h i).base, Near.limit hb he fun i => (h i).edit,
   Local.limit (hb.sub ha) (he.sub hr) fun i => (h i).shift⟩

theorem stable_zero (D : ℕ) (δ : ℝ) :
    Stable (0:Coupling D) 0 0 0 0 δ := by
  constructor
  · constructor <;> simp
  · constructor <;> simp
  · constructor <;> simp [Bill]

#print axioms Bill.limit
#print axioms Near.limit
#print axioms Local.limit
#print axioms Stable.limit
#print axioms stable_zero
end SixBirdsBH.Replica.Gravitational.CenteredEdit
