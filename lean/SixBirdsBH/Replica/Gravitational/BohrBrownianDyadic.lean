import SixBirdsBH.Replica.Gravitational.BohrBrownianRefinement
import Mathlib.Probability.Independence.InfinitePi

/-! Simultaneous dyadic increment arrays on the positive half-line.
Each level uses one further independent layer of Gaussian coordinates.
The recursive laws and endpoint identities concern a single product measure. -/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

namespace SixBirdsBH.Replica.Gravitational.BohrRrvComparison

/-- Unit intervals at level zero, then a left or right half of each old cell. -/
def DyadicCell : ℕ → Type
  | 0 => ℕ
  | n+1 => DyadicCell n × Bool

/-- The length of a level-`n` cell. -/
def dyadicLength (n : ℕ) : ℝ≥0 := (2 : ℝ≥0)⁻¹ ^ n

private theorem dyadicLength_succ (n : ℕ) : dyadicLength (n+1) = dyadicLength n / 2 := by
  simp [dyadicLength, pow_succ, div_eq_mul_inv]

/-- Layer zero contains unit increments. Layer `n+1` contains the independent
correction for every level-`n` midpoint. -/
abbrev DyadicNoise := (n : ℕ) → DyadicCell n.pred → ℝ

private def layerLaw (n : ℕ) : Measure (DyadicCell n.pred → ℝ) :=
  Measure.infinitePi fun _ => gaussianReal 0 (dyadicLength n.pred)

private instance (n : ℕ) : IsProbabilityMeasure (layerLaw n) := by
  unfold layerLaw
  infer_instance

/-- The single probability space supporting all refinements. -/
def dyadicWienerMeasure : Measure DyadicNoise := Measure.infinitePi layerLaw

instance : IsProbabilityMeasure dyadicWienerMeasure := by
  unfold dyadicWienerMeasure
  infer_instance

/-- Coupled increment arrays, so that each old increment is exactly the sum
of its own two new increments on every draw. -/
def dyadicIncrement : (n : ℕ) → DyadicCell n → DyadicNoise → ℝ
  | 0, i, w => w 0 i
  | n+1, i, w => splitIncrement (fun j z => if j.2 then z (n+1) j.1 else dyadicIncrement n j.1 z) i w

private def layerSpace (n : ℕ) : MeasurableSpace DyadicNoise :=
  MeasurableSpace.comap (fun w : DyadicNoise => w n) inferInstance

private def pastSpace (n : ℕ) : MeasurableSpace DyadicNoise := ⨆ j ∈ Iic n, layerSpace j

private theorem measurable_layer (n k : ℕ) (hk : k ≤ n) :
    Measurable[pastSpace n] (fun w : DyadicNoise => w k) :=
  Measurable.of_comap_le (le_iSup_of_le k (le_iSup_of_le hk le_rfl))

private theorem pastSpace_mono : Monotone pastSpace :=
  fun _ _ h => iSup₂_le fun j hj => le_iSup_of_le j (le_iSup_of_le (hj.trans h) le_rfl)

private theorem measurable_increment_past (n : ℕ) (i : DyadicCell n) :
    Measurable[pastSpace n] (dyadicIncrement n i) := by
  induction n with
  | zero =>
    exact (measurable_pi_apply i).comp (measurable_layer 0 0 le_rfl)
  | succ n ih =>
    have hold := (ih i.1).mono (pastSpace_mono n.le_succ) le_rfl
    have hnew := (measurable_pi_apply i.1).comp (measurable_layer (n+1) (n+1) le_rfl)
    exact (hold.add (hnew.const_mul _)).const_mul _

theorem measurable_increment (n : ℕ) (i : DyadicCell n) : Measurable (dyadicIncrement n i) :=
  (measurable_increment_past n i).mono
    (iSup₂_le fun k _ => (measurable_pi_apply k).comap_le) le_rfl

private theorem layer_independent : iIndepFun (fun n (w : DyadicNoise) => w n) dyadicWienerMeasure :=
  iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)

private theorem layer_coord_independent (n : ℕ) :
    iIndepFun (fun (i : DyadicCell n.pred) (w : DyadicNoise) => w n i) dyadicWienerMeasure := by
  have h := iIndepFun_uncurry_infinitePi
    (μ := fun (j : ℕ) (_ : DyadicCell j.pred) => gaussianReal 0 (dyadicLength j.pred))
    (X := fun _ _ => id) (fun _ _ => measurable_id)
  let f (i : DyadicCell n.pred) : (j : ℕ) × DyadicCell j.pred := ⟨n,i⟩
  exact iIndepFun.precomp (g := f) (fun i j h => by simpa [f] using h) h

private theorem layer_coord_law (n : ℕ) (i : DyadicCell n.pred) :
    dyadicWienerMeasure.map (fun w => w n i) = gaussianReal 0 (dyadicLength n.pred) := by
  change dyadicWienerMeasure.map ((fun x : DyadicCell n.pred → ℝ => x i) ∘ fun w : DyadicNoise => w n) = _
  rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_apply n)]
  change ((Measure.infinitePi layerLaw).map _).map _ = _
  rw [Measure.infinitePi_map_eval layerLaw n]
  unfold layerLaw
  rw [Measure.infinitePi_map_eval]

/-- Each midpoint correction has exactly the variance of its own parent cell. -/
theorem dyadic_midpoint_law (n : ℕ) (i : DyadicCell n) :
    dyadicWienerMeasure.map (fun w => w (n+1) i) = gaussianReal 0 (dyadicLength n) :=
  layer_coord_law (n+1) i

private theorem old_fresh_independence (n : ℕ) :
    IndepFun (fun w i => dyadicIncrement n i w) (fun w : DyadicNoise => w (n+1)) dyadicWienerMeasure := by
  have hsep : Disjoint (Iic n) ({n+1} : Set ℕ) := by
    rw [Set.disjoint_singleton_right]
    exact Nat.not_succ_le_self n
  have h := indep_iSup_of_disjoint (m := layerSpace)
    (fun j => (measurable_pi_apply j).comap_le) layer_independent.iIndep hsep
  have hOld : Measurable[pastSpace n] (fun w i => dyadicIncrement n i w) := by
    letI : MeasurableSpace DyadicNoise := pastSpace n
    exact measurable_pi_lambda _ (measurable_increment_past n)
  have hNow : layerSpace (n+1) ≤ ⨆ j ∈ ({n+1} : Set ℕ), layerSpace j :=
    le_iSup_of_le (n+1) (le_iSup_of_le (mem_singleton _) le_rfl)
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left h hOld.comap_le) hNow

private theorem indep_bool {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → Z} (h : IndepFun X Y μ) :
    iIndepFun (fun b : Bool => if b then Y else X) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s A hA
  by_cases h0 : false ∈ s <;> by_cases h1 : true ∈ s
  · have hs : s = {false,true} := by
      ext i; cases i <;> simp [h0,h1]
    rw [hs] at hA ⊢
    have he : (⋂ i : Bool, (if i then Y else X) ⁻¹' A i) = X ⁻¹' A false ∩ Y ⁻¹' A true := by
      ext w
      simp only [mem_iInter, mem_inter_iff]
      exact ⟨fun h => ⟨by simpa using h false, by simpa using h true⟩,
        fun ⟨hf,ht⟩ b => by cases b <;> simp [hf,ht]⟩
    simpa [he] using h.measure_inter_preimage_eq_mul (A false) (A true)
      (hA false (by simp)) (hA true (by simp))
  · have hs : s = {false} := by ext i; cases i <;> simp [h0,h1]
    simp [hs]
  · have hs : s = {true} := by ext i; cases i <;> simp [h0,h1]
    simp [hs]
  · have hs : s = ∅ := by ext i; cases i <;> simp [h0,h1]
    simp [hs]

/-- Every refinement level has the actual joint law of independent centered
Gaussian increments with variance equal to the cell length. -/
theorem dyadic_increment_law (n : ℕ) :
    iIndepFun (dyadicIncrement n) dyadicWienerMeasure ∧
      ∀ i, dyadicWienerMeasure.map (dyadicIncrement n i) = gaussianReal 0 (dyadicLength n) := by
  induction n with
  | zero => exact ⟨layer_coord_independent 0, layer_coord_law 0⟩
  | succ n ih =>
    let X (b : Bool) (i : DyadicCell n) (w : DyadicNoise) :=
      if b then w (n+1) i else dyadicIncrement n i w
    have hgroups : iIndepFun (fun b w i => X b i w) dyadicWienerMeasure := by
      have hEq : (fun b w i => X b i w) =
          (fun b : Bool => if b then (fun w : DyadicNoise => w (n+1)) else fun w i => dyadicIncrement n i w) := by
        funext b w i
        cases b <;> rfl
      rw [hEq]
      exact indep_bool (old_fresh_independence n)
    have hMeas (b : Bool) (i : DyadicCell n) : Measurable (X b i) := by
      cases b
      · exact measurable_increment n i
      · exact (measurable_pi_apply i).comp (measurable_pi_apply (n+1))
    have hgroup (b : Bool) : iIndepFun (X b) dyadicWienerMeasure := by
      cases b
      · exact ih.1
      · exact layer_coord_independent (n+1)
    have hall := iIndepFun_uncurry' hMeas hgroups hgroup
    have hin := iIndepFun.precomp (g := Prod.swap) Prod.swap_injective hall
    have hInput (p : DyadicCell n × Bool) :
        dyadicWienerMeasure.map (X p.2 p.1) = gaussianReal 0 (dyadicLength n) := by
      rcases p with ⟨i,b⟩
      cases b
      · exact ih.2 i
      · exact layer_coord_law (n+1) i
    have hout := split_independent_gaussian_family (fun p w => X p.2 p.1 w) hin hInput
    simpa only [dyadicLength_succ] using hout

/-- The simultaneous arrays preserve every parent increment exactly. -/
theorem dyadic_increment_compatibility (n : ℕ) (i : DyadicCell n) (w : DyadicNoise) :
    dyadicIncrement (n+1) (i,false) w + dyadicIncrement (n+1) (i,true) w = dyadicIncrement n i w := by
  simpa only [dyadicIncrement, Bool.false_eq_true, if_false] using
    split_add_children (fun j (z : DyadicNoise) => if j.2 then z (n+1) j.1 else dyadicIncrement n j.1 z) i w

#print axioms dyadic_increment_law
#print axioms dyadic_increment_compatibility

end SixBirdsBH.Replica.Gravitational.BohrRrvComparison
