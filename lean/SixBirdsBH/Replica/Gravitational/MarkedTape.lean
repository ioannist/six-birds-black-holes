import SixBirdsBH.Replica.Gravitational.MarkedPath

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.MarkedLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}
variable {H : Type*} [MetricSpace H] [CompactSpace H]
open RecordKernel
variable (T δ : ℝ) (W : Writer H) (f : C(H,ℝ))

/-- The clock of the first tick in an (m+1)-tick suffix is T-mδ.
All earlier measured data are in z. The test contributes only on the
chosen count, including the case of no emissions. -/
def inspect : (m : ℕ) → ℕ → H → Tape m → ℝ
  | 0,k,z,_ => if k = 0 then f z else 0
  | m+1,k,z,r =>
    match r 0 with
    | none => inspect m k z (Fin.tail r)
    | some ω => match k with
      | 0 => 0
      | k+1 => inspect m k (W k (T-m*δ,ω,z)) (Fin.tail r)

omit [CompactSpace H] in
theorem vacuum (r : Tape m) (k : ℕ) (z : H) :
    inspect T δ W f (m+1) k z (Fin.cons none r) = inspect T δ W f m k z r := by
  simp [inspect]

omit [CompactSpace H] in
theorem counted (r : Tape m) (k : ℕ) (z : H) (ω : ℝ) :
    inspect T δ W f (m+1) (k+1) z (Fin.cons (some ω) r) =
      inspect T δ W f m k (W k (T-m*δ,ω,z)) r := by
  simp [inspect]

theorem inspect_le (r : Tape m) (k : ℕ) (z : H) : |inspect T δ W f m k z r| ≤ ‖f‖ := by
  induction m generalizing z k with
  | zero =>
    simp only [inspect]
    split
    · exact f.norm_coe_le_norm _
    · simp
  | succ m ih =>
    rw [inspect]
    cases r 0 with
    | none => exact ih _ _ _
    | some ω =>
      cases k with
      | zero => simp
      | succ k => exact ih _ _ _

omit [CompactSpace H] in
theorem continuous_section {Z : Type*} [TopologicalSpace Z] (m k : ℕ)
    (b : Fin m → Bool) (x : Z → Fin m → ℝ) (hx : Continuous x) {u : Z → H} (hu : Continuous u) :
    Continuous (fun z => inspect T δ W f m k (u z) (mask b (x z))) := by
  induction m generalizing k u with
  | zero =>
    by_cases h : k = 0 <;> simp [inspect,h] <;> fun_prop
  | succ m ih =>
    have he (z) : Fin.tail (mask b (x z)) = mask (Fin.tail b) (Fin.tail (x z)) := rfl
    have hc : Continuous (fun z => Fin.tail (x z)) :=
      continuous_pi fun i => (continuous_apply i.succ).comp hx
    by_cases hb : b 0 = true
    · have hpos (z) : mask b (x z) 0 = some (x z 0) := by simp [mask,hb]
      cases k with
      | zero => simp [inspect,hpos]; exact continuous_const
      | succ k =>
        simp only [inspect,hpos,he]
        exact ih k (Fin.tail b) (fun z => Fin.tail (x z)) hc
          ((W k).continuous.comp (continuous_const.prodMk
            (((continuous_apply (0 : Fin (m+1))).comp hx).prodMk hu)))
    · have hneg (z) : mask b (x z) 0 = none := by simp [mask,hb]
      simp only [inspect,hneg,he]
      exact ih k _ _ hc hu

omit [CompactSpace H] in
theorem inspect_borel (init : C(ℝ,H)) (m k : ℕ) :
    JointBorel (fun e => inspect T δ W f m k (init e)) := fun b =>
  (continuous_section T δ W f m k b _ continuous_snd
    (init.continuous.comp continuous_fst)).measurable

#print axioms vacuum
#print axioms counted
#print axioms inspect_le
#print axioms continuous_section
#print axioms inspect_borel
end SixBirdsBH.Replica.Gravitational.MarkedLimit
