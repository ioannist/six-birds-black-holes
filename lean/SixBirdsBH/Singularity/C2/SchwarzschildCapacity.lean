import SixBirdsQGGR.Continuum.C2GlobalNativeSampling
import SixBirdsQGGR.Continuum.KruskalNativePatches
import SixBirdsQGGR.Continuum.NativeContinuumMinimum

/-! Actual Schwarzschild finite whole-path capacity protocol.  The alphabet,
sites, cells, and whole-cell volumes are those of C2GlobalNativeSampling.
Channels and their genuine finite native-arc paths are frozen before a window
or a source/sink query is selected.  No continuum answer is a data field. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 1200
noncomputable section
open Set Function MeasureTheory
open scoped Classical BigOperators Topology ENNReal

namespace SixBirdsBH.Singularity.C2.SchwarzschildCapacity
open SixBirdsQGGR.Continuum
open C2GlobalSphere C2GlobalSphereVolume C2KruskalExhaustion
open C2NativePatches C2NativeCutKernelStability C2NativeContinuumMinimum

theorem productFuture_smul {M : ℝ} {hM : 0 < M} {x : ProductSpace}
    {v : Fiber x} (hv : ProductFuture M hM x v) {r : ℝ} (hr : 0 ≤ r) :
    ProductFuture M hM x (r • v) := by
  have hleft (u w : Fiber x) :
      productPairing M hM x (r • u) w = r * productPairing M hM x u w := by
    simp [productPairing, C2GlobalSphere.round, inner_smul_left]
    <;> ring
  have hright (u w : Fiber x) :
      productPairing M hM x u (r • w) = r * productPairing M hM x u w := by
    simp [productPairing, C2GlobalSphere.round, inner_smul_right]
    <;> ring
  constructor
  · rw [hleft, hright]
    exact mul_nonpos_of_nonneg_of_nonpos hr
      (mul_nonpos_of_nonneg_of_nonpos hr hv.1)
  · rw [hleft]
    exact mul_nonpos_of_nonneg_of_nonpos hr hv.2

private theorem affine_mem {s t u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) (hu : u ∈ Icc (0 : ℝ) 1) :
    s + (t-s)*u ∈ Icc (0 : ℝ) 1 := by
  have hp := mul_nonneg (sub_nonneg.mpr hst) hu.1
  have hq := mul_nonneg (sub_nonneg.mpr hst) (sub_nonneg.mpr hu.2)
  constructor <;> nlinarith only [hs.1, ht.2, hp, hq]

/-- Actual affine restriction, retaining the original sphere curve and cone. -/
def restrictArc {M : ℝ} {hM : 0 < M} (c : NativeFutureArc M hM)
    (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hst : s ≤ t) : NativeFutureArc M hM where
  curve := fun u => c.curve (s + (t-s)*u)
  velocity := fun u => (t-s) • c.velocity (s + (t-s)*u)
  inside := fun u hu => c.inside _ (affine_mem hs ht hst hu)
  derivativeU := by
    intro u hu
    have hd := (c.derivativeU _ (affine_mem hs ht hst hu)).comp u
      (((hasDerivAt_id u).const_mul (t-s)).const_add s)
    simpa [mul_comm] using hd
  derivativeV := by
    intro u hu
    have hd := (c.derivativeV _ (affine_mem hs ht hst hu)).comp u
      (((hasDerivAt_id u).const_mul (t-s)).const_add s)
    simpa [mul_comm] using hd
  derivativeAngular := by
    intro u hu
    have hd := (c.derivativeAngular _ (affine_mem hs ht hst hu)).scomp u
      (((hasDerivAt_id u).const_mul (t-s)).const_add s)
    simpa using hd
  future := fun u hu => productFuture_smul
    (c.future _ (affine_mem hs ht hst hu)) (sub_nonneg.mpr hst)

theorem arc_between {M : ℝ} {hM : 0 < M} (c : NativeFutureArc M hM)
    {x y z : FullTarget} (hx : c.curve 0 = x.val) (hy : c.curve 1 = y.val)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hz : c.curve t = z.val) :
    NativeCausal M hM x z ∧ NativeCausal M hM z y := by
  constructor
  · apply nativeCausal_of_arc (restrictArc c 0 t (by norm_num) ht ht.1)
    · simpa [restrictArc] using hx
    · simpa [restrictArc] using hz
  · apply nativeCausal_of_arc (restrictArc c t 1 ht (by norm_num) ht.2)
    · simpa [restrictArc] using hz
    · simpa [restrictArc] using hy

/-- A finite syntax of actual arcs; no trace, order, or retention law is a field. -/
inductive NativePath (M : ℝ) (hM : 0 < M) : FullTarget → FullTarget → Type
  | refl (x : FullTarget) : NativePath M hM x x
  | arc {x y : FullTarget} (c : NativeFutureArc M hM)
      (hx : c.curve 0 = x.val) (hy : c.curve 1 = y.val) : NativePath M hM x y
  | trans {x y z : FullTarget} (p : NativePath M hM x y)
      (q : NativePath M hM y z) : NativePath M hM x z

namespace NativePath
variable {M : ℝ} {hM : 0 < M} {x y : FullTarget}

def trace : {x y : FullTarget} → NativePath M hM x y → Set FullTarget
  | _, _, .refl x => {x}
  | _, _, .arc c _ _ => {z | ∃ t ∈ Icc (0 : ℝ) 1, c.curve t = z.val}
  | _, _, .trans p q => trace p ∪ trace q

theorem causal (p : NativePath M hM x y) : NativeCausal M hM x y := by
  induction p with
  | refl x => exact nativeCausal_refl M hM x
  | arc c hx hy => exact nativeCausal_of_arc c hx hy
  | trans p q hp hq => exact nativeCausal_trans hp hq

theorem endpoints (p : NativePath M hM x y) : x ∈ p.trace ∧ y ∈ p.trace := by
  induction p with
  | refl x => exact ⟨rfl,rfl⟩
  | arc c hx hy => exact ⟨⟨0,by norm_num,hx⟩,⟨1,by norm_num,hy⟩⟩
  | trans p q hp hq => exact ⟨Or.inl hp.1,Or.inr hq.2⟩

theorem between (p : NativePath M hM x y) {z : FullTarget} (hz : z ∈ p.trace) :
    NativeCausal M hM x z ∧ NativeCausal M hM z y := by
  induction p with
  | refl x =>
    have he : z = x := hz
    subst z
    exact ⟨nativeCausal_refl M hM x,nativeCausal_refl M hM x⟩
  | arc c hx hy =>
    obtain ⟨t,ht,hz⟩ := hz
    exact arc_between c hx hy ht hz
  | trans p q hp hq =>
    rcases hz with hz | hz
    · exact ⟨(hp hz).1,nativeCausal_trans (hp hz).2 q.causal⟩
    · exact ⟨nativeCausal_trans p.causal (hq hz).1,(hq hz).2⟩

theorem trace_subset_iff (p : NativePath M hM x y) {U : Set FullTarget}
    (hU : NativeOrderConvex M hM U) : p.trace ⊆ U ↔ x ∈ U ∧ y ∈ U := by
  constructor
  · intro h; exact ⟨h p.endpoints.1,h p.endpoints.2⟩
  · rintro ⟨hx,hy⟩ z hz
    exact hU hx hy (p.between hz).1 (p.between hz).2
end NativePath

theorem path_nonempty {M : ℝ} {hM : 0 < M} {x y : FullTarget}
    (hxy : NativeCausal M hM x y) : Nonempty (NativePath M hM x y) := by
  induction hxy using Relation.ReflTransGen.trans_induction_on with
  | refl x => exact ⟨.refl x⟩
  | single h =>
    obtain ⟨c,hx,hy⟩ := h
    exact ⟨.arc c hx hy⟩
  | trans hxy hyz hp hq => exact ⟨.trans (Classical.choice hp) (Classical.choice hq)⟩

abbrev Label (M : ℝ) (hM : 0 < M) (n : ℕ) := C2GlobalNativeSampling.Sample M hM n
abbrev site := C2GlobalNativeSampling.site
abbrev nativeMeasure := C2GlobalNativeSampling.nativeMeasure

instance nativeMeasure_sigmaFinite (M : ℝ) (hM : 0 < M) :
    SigmaFinite (nativeMeasure M hM) := by
  apply Measure.sigmaFinite_of_countable (Set.countable_range targetStage)
  · rintro _ ⟨n, rfl⟩
    rw [C2GlobalNativeSampling.nativeMeasure_stage]
    exact stage_mass_lt_top M hM n
  · simpa only [sUnion_range] using iUnion_targetStage

def primitive (M : ℝ) (hM : 0 < M) (n : ℕ) (i j : Label M hM n) : Prop :=
  i ≠ j ∧ NativeCausal M hM (site M hM n i) (site M hM n j)

/-- One path per original comparable distinct label pair, independent of U,S,T. -/
def channelPath (M : ℝ) (hM : 0 < M) (n : ℕ) (i j : Label M hM n)
    (h : primitive M hM n i j) : NativePath M hM (site M hM n i) (site M hM n j) :=
  Classical.choice (path_nonempty h.2)

def retained (M : ℝ) (hM : 0 < M) (n : ℕ) (U : Set FullTarget)
    (i j : Label M hM n) : Prop :=
  ∃ h : primitive M hM n i j, (channelPath M hM n i j h).trace ⊆ U

theorem retained_iff (M : ℝ) (hM : 0 < M) (n : ℕ) (U : Set FullTarget)
    (hU : NativeOrderConvex M hM U) (i j : Label M hM n) :
    retained M hM n U i j ↔ primitive M hM n i j ∧
      site M hM n i ∈ U ∧ site M hM n j ∈ U := by
  constructor
  · rintro ⟨h,hr⟩
    exact ⟨h,((channelPath M hM n i j h).trace_subset_iff hU).mp hr⟩
  · rintro ⟨h,hi,hj⟩
    exact ⟨h,((channelPath M hM n i j h).trace_subset_iff hU).mpr ⟨hi,hj⟩⟩

theorem named_retained_iff (M : ℝ) (hM : 0 < M) (n : ℕ) (δ : ℝ)
    (p : PatchName) (i j : Label M hM n) :
    retained M hM n (region δ p) i j ↔ primitive M hM n i j ∧
      site M hM n i ∈ region δ p ∧ site M hM n j ∈ region δ p :=
  retained_iff M hM n _ (region_orderConvex M hM δ p) i j

def density (M : ℝ) (hM : 0 < M) (n : ℕ) (U : Set FullTarget)
    (i j : Label M hM n) : ℝ := if retained M hM n U i j then 1 else 0

theorem density_diagonal (M : ℝ) (hM : 0 < M) (n : ℕ) (U : Set FullTarget)
    (i : Label M hM n) : density M hM n U i i = 0 := by
  have hn : ¬retained M hM n U i i := by rintro ⟨h,_⟩; exact h.1 rfl
  simp [density,hn]

theorem density_endpoint_formula (M : ℝ) (hM : 0 < M) (n : ℕ) (U : Set FullTarget)
    (hU : NativeOrderConvex M hM U) (i j : Label M hM n) :
    density M hM n U i j = if i ≠ j ∧
      NativeCausal M hM (site M hM n i) (site M hM n j) ∧
      site M hM n i ∈ U ∧ site M hM n j ∈ U then 1 else 0 := by
  unfold density
  rw [retained_iff M hM n U hU]
  simp only [primitive, and_assoc]

/-- Original whole cells embedded into the full native domain. -/
def cell (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Label M hM n) : Set FullTarget :=
  Subtype.val '' C2GlobalNativeSampling.cell M hM n i

theorem cell_measurable (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Label M hM n) :
    MeasurableSet (cell M hM n i) :=
  (MeasurableEmbedding.subtype_coe (targetStage_measurable n)).measurableSet_image.mpr
    (C2GlobalNativeSampling.cell_measurable M hM n i)

theorem cell_weight (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Label M hM n) :
    nativeMeasure M hM (cell M hM n i) = C2GlobalNativeSampling.weight M hM n i := by
  symm
  exact comap_subtype_coe_apply (targetStage_measurable n) _ _

theorem cell_finite (M : ℝ) (hM : 0 < M) (n : ℕ) (i : Label M hM n) :
    nativeMeasure M hM (cell M hM n i) < ∞ := by
  rw [cell_weight]
  exact C2GlobalNativeSampling.weight_lt_top M hM n i

theorem cell_disjoint (M : ℝ) (hM : 0 < M) (n : ℕ) :
    Pairwise (Disjoint on (cell M hM n)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  have he : x = y := Subtype.ext (hxz.trans hyz.symm)
  subst y
  exact Set.disjoint_left.mp (C2GlobalNativeSampling.cells_disjoint M hM n hij) hx hy

def capacity (M : ℝ) (hM : 0 < M) (n : ℕ) (U : Set FullTarget)
    (i j : Label M hM n) : ℝ :=
  (C2GlobalNativeSampling.weight M hM n i).toReal *
    (C2GlobalNativeSampling.weight M hM n j).toReal * density M hM n U i j

theorem capacity_nonneg (M : ℝ) (hM : 0 < M) (n : ℕ) (U : Set FullTarget)
    (i j : Label M hM n) : 0 ≤ capacity M hM n U i j := by
  unfold capacity density
  split_ifs <;> positivity

theorem zero_weight_capacity (M : ℝ) (hM : 0 < M) (n : ℕ) (U : Set FullTarget)
    (i j : Label M hM n)
    (h : C2GlobalNativeSampling.weight M hM n i = 0 ∨
      C2GlobalNativeSampling.weight M hM n j = 0) : capacity M hM n U i j = 0 := by
  rcases h with h | h <;> simp [capacity,h]

/-- Source and sink queries are fixed native sets, evaluated on unchanged sites. -/
def boundary (M : ℝ) (hM : 0 < M) (n : ℕ) (S T : Set FullTarget)
    (hST : Disjoint S T) : BlockBoundary (B := Label M hM n) where
  sources := Finset.univ.filter (fun i => site M hM n i ∈ S)
  sinks := Finset.univ.filter (fun i => site M hM n i ∈ T)
  separated := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Set.disjoint_left.mp hST (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

/-- Full original label alphabet, including zero-weight and outside-window labels. -/
abbrev Cut (M : ℝ) (hM : 0 < M) (n : ℕ) (S T : Set FullTarget)
    (hST : Disjoint S T) := BlockCut (boundary M hM n S T hST)

def cutCapacity (M : ℝ) (hM : 0 < M) (n : ℕ) (U S T : Set FullTarget)
    (hST : Disjoint S T) (q : Cut M hM n S T hST) : ℝ :=
  energy (capacity M hM n U) (bit q.val)

def finiteMinimum (M : ℝ) (hM : 0 < M) (n : ℕ) (U S T : Set FullTarget)
    (hST : Disjoint S T) : ℝ := minimum (cutCapacity M hM n U S T hST)

def step (M : ℝ) (hM : 0 < M) (n : ℕ) (U : Set FullTarget) : FullTarget × FullTarget → ℝ :=
  stepKernel (cell M hM n) (density M hM n U)

def selectedBoundary (M : ℝ) (hM : 0 < M) (n : ℕ) (S T : Set FullTarget)
    (hST : Disjoint S T) : BoundaryData (X := FullTarget) :=
  cellBoundary (cell M hM n) (cell_measurable M hM n) (cell_disjoint M hM n)
    (boundary M hM n S T hST)

theorem step_integrable (M : ℝ) (hM : 0 < M) (n : ℕ) (U : Set FullTarget) :
    Integrable (step M hM n U) ((nativeMeasure M hM).prod (nativeMeasure M hM)) :=
  stepKernel_integrable (nativeMeasure M hM) (cell M hM n)
    (cell_measurable M hM n) (cell_finite M hM n) (density M hM n U)

theorem finiteMinimum_eq_finiteCellValue (M : ℝ) (hM : 0 < M) (n : ℕ)
    (U S T : Set FullTarget) (hST : Disjoint S T) :
    finiteMinimum M hM n U S T hST = finiteCellValue (nativeMeasure M hM)
      (cell M hM n) (boundary M hM n S T hST) (density M hM n U) := by
  unfold finiteMinimum cutCapacity finiteCellValue capacity
  congr 1
  funext q
  congr 1
  funext i j
  simp only [measureReal_def,cell_weight]

/-- Exact finite whole-path minimum = infimum over ALL lawful measurable cuts.
No continuum optimizer, positivity of individual cells, or cell cover is assumed.
Both sides use the actual native spacetime-volume squared normalization. -/
theorem finiteMinimum_eq_all_measurable_step_infimum (M : ℝ) (hM : 0 < M) (n : ℕ)
    (U S T : Set FullTarget) (hST : Disjoint S T) :
    finiteMinimum M hM n U S T hST = continuumMinimum (nativeMeasure M hM)
      (step M hM n U) (selectedBoundary M hM n S T hST) := by
  rw [finiteMinimum_eq_finiteCellValue]
  exact (stepKernel_continuumMinimum_eq (nativeMeasure M hM) (cell M hM n)
    (cell_measurable M hM n) (cell_finite M hM n) (cell_disjoint M hM n)
    (boundary M hM n S T hST) (density M hM n U)
    (density_diagonal M hM n U)).symm

end SixBirdsBH.Singularity.C2.SchwarzschildCapacity
end
