import SixBirdsBH.Singularity.C2.KerrCapacityConsumer

/-! Full native-carrier completion of the stationary rotating-Kerr capacity
consumer. The physical Source, parameters, exterior and specified outgoing-EF
receiver are unchanged. Only the geometric infall-extension context is completed
to r < infallRadius, without a lower radius bound. Its name does not assert that
one physical infaller reaches every point. The local native causal windows and
full original minima are constructed from the accepted all-point local temporal
cover and full continuum-minimum basis, including negative and off-ring zero r.

This supplies a cofinal local profile on the entire Attached carrier. It does
not identify global event/Cauchy horizons, physical Hawking radiation, quantum
or area-normalized capacity, a global context minimum, or evaporation. -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology

namespace SixBirdsBH.Singularity.C2.FullKerrCapacity
open SixBirdsQGGR.Continuum
open C2GlobalSphere C2KerrVaidya C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedHausdorff C2KerrAttachedRadius
open C2KerrNativeLocalOrders C2KerrNativeGlobalMeasure C2KerrNativeSampling
open C2KerrNativeMeasurementLimit C2KerrNativePathCapacity
open C2KerrNativeWindowedKernel C2NativeContinuumMinimum

abbrev Source := KerrCapacityConsumer.Source
abbrev parameters := KerrCapacityConsumer.parameters
abbrev observer := KerrCapacityConsumer.observer
abbrev Spacetime := KerrCapacityConsumer.Spacetime
abbrev ContextName := KerrCapacityConsumer.ContextName

local instance sourceMeasurable (s : Source) : MeasurableSpace (Spacetime s) :=
  borel (Spacetime s)
local instance sourceBorel (s : Source) : BorelSpace (Spacetime s) := ⟨rfl⟩

def sourceDomain (s : Source) : Set (Spacetime s) := univ
def U_ext (s : Source) : Set (Spacetime s) := KerrCapacityConsumer.U_ext s
def U_rad (s : Source) : Set (Spacetime s) := KerrCapacityConsumer.U_rad s

/-- Geometric native completion of the paid positive-radius infall context.
There is deliberately no positive-radius membership premise. -/
def U_infall (s : Source) : Set (Spacetime s) :=
  {z | attachedRadius (parameters s) z < s.infallRadius}

def context (s : Source) : ContextName → Set (Spacetime s)
  | .ext => U_ext s
  | .infall => U_infall s
  | .rad => U_rad s

theorem context_open (s : Source) (i : ContextName) : IsOpen (context s i) := by
  cases i
  · exact KerrCapacityConsumer.context_open s .ext
  · exact isOpen_lt (attachedRadius_continuous (parameters s)) continuous_const
  · exact KerrCapacityConsumer.context_open s .rad

theorem exact_full_cover (s : Source) :
    (U_ext s ∪ U_infall s) ∪ U_rad s = sourceDomain s := by
  apply Set.eq_univ_of_forall
  intro z
  by_cases he : C2KerrHorizonTransition.rp s.mass s.spin <
      attachedRadius (parameters s) z
  · exact Or.inl (Or.inl he)
  · exact Or.inl (Or.inr (lt_of_le_of_lt (le_of_not_gt he)
      (C2KerrStationaryBHConsumer.infall_radius_above_outer (parameters s) (observer s))))

theorem every_point_covered (s : Source) (z : Spacetime s) :
    ∃ i : ContextName, z ∈ context s i := by
  have hz : z ∈ (U_ext s ∪ U_infall s) ∪ U_rad s := by
    rw [exact_full_cover]
    exact mem_univ z
  rcases hz with (he | hi) | hr
  · exact ⟨.ext,he⟩
  · exact ⟨.infall,hi⟩
  · exact ⟨.rad,hr⟩

theorem old_context_subset (s : Source) (i : ContextName) :
    KerrCapacityConsumer.context s i ⊆ context s i := by
  cases i
  · exact Subset.rfl
  · intro z hz
    exact hz.2
  · exact Subset.rfl

/-- Exact restriction to the original positive-radius sector. This compares
the actual contexts, without assuming coherence of independent choice terms. -/
theorem positive_context_restriction (s : Source) (i : ContextName) :
    context s i ∩ KerrCapacityConsumer.sourceDomain s =
      KerrCapacityConsumer.context s i := by
  have hpos : ∀ z, z ∈ KerrCapacityConsumer.U_ext s ∨
      z ∈ KerrCapacityConsumer.U_infall s ∨ z ∈ KerrCapacityConsumer.U_rad s →
      z ∈ KerrCapacityConsumer.sourceDomain s := by
    intro z hz
    rw [← KerrCapacityConsumer.exact_source_cover s]
    rcases hz with he | hi | hr
    · exact Or.inl (Or.inl he)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hr
  cases i
  · ext z
    exact ⟨fun hz => hz.1,fun hz => ⟨hz,hpos z (Or.inl hz)⟩⟩
  · ext z
    constructor
    · intro hz
      exact ⟨hz.2,hz.1⟩
    · intro hz
      exact ⟨hz.2,hz.1⟩
  · ext z
    exact ⟨fun hz => hz.1,fun hz => ⟨hz,hpos z (Or.inr (Or.inr hz))⟩⟩

/-- Every original stage and original label is retained in at least one
context. No weight positivity predicate, reindexing, or new site is used. -/
theorem original_site_cover (s : Source) (a : Piece) (p : Sphere)
    (u0 : Coord) (n : ℕ) :
    (retainedSites (parameters s) a p u0 n (U_ext s) ∪
      retainedSites (parameters s) a p u0 n (U_infall s)) ∪
      retainedSites (parameters s) a p u0 n (U_rad s) = Finset.univ := by
  ext i
  simp only [Finset.mem_union,mem_retained_site,Finset.mem_univ,iff_true]
  exact Set.ext_iff.mp (exact_full_cover s) (site (parameters s) n i.val) |>.mpr
    (mem_univ _)

theorem all_bifurcation_spheres_in_infall (s : Source) (inner : Bool)
    (k : ℤ) (q : Sphere) : (Sum.inr ((inner,k),q) : Spacetime s) ∈ U_infall s :=
  (C2KerrStationaryBHConsumer.all_bifurcation_spheres_in_infall
    (parameters s) (observer s) inner k q).2

/-- Every negative-radius regular original EF representative, in every
branch and at every angle, is admitted by the completed native context. -/
theorem negative_radius_admitted (s : Source) (c : C2CarterRegularEF.Patches.Chart)
    (t r : ℝ) (hr : r < 0) (q : Sphere) :
    (angles t r,q) ∈ (parameter (parameters s) (.ef c)).source ∧
    attachedRadius (parameters s) (parameter (parameters s) (.ef c) (angles t r,q)) = r ∧
    parameter (parameters s) (.ef c) (angles t r,q) ∈ U_infall s := by
  have hs := C2KerrStationaryBHConsumer.ef_source_of_radius_ne_zero
    (parameters s) c (angles t r,q) (by simpa only [angles] using ne_of_lt hr)
  have he := C2KerrStationaryBHConsumer.ef_radius_return (parameters s) c (angles t r,q) hs
  change attachedRadius (parameters s) (parameter (parameters s) (.ef c) (angles t r,q)) = r at he
  refine ⟨hs,he,?_⟩
  change attachedRadius (parameters s) (parameter (parameters s) (.ef c) (angles t r,q)) < _
  rw [he]
  have hM := s.mass_positive
  linarith [s.receiver_far,s.radial_overlap]

/-- The actual regular r=0 off-ring representatives are admitted. The
regularity check precedes radius transport; the excised ring is not filled. -/
theorem off_ring_zero_admitted (s : Source) (c : C2CarterRegularEF.Patches.Chart)
    (t : ℝ) (q : Sphere) (hq : (q : E3) 2 ≠ 0) :
    (angles t 0,q) ∈ (parameter (parameters s) (.ef c)).source ∧
    attachedRadius (parameters s) (parameter (parameters s) (.ef c) (angles t 0,q)) = 0 ∧
    parameter (parameters s) (.ef c) (angles t 0,q) ∈ U_infall s := by
  have hs : (angles t 0,q) ∈ (parameter (parameters s) (.ef c)).source := by
    rw [parameter_source]
    exact (C2CarterRegularEF.regular_at_radius_zero
      (C2KerrPuncturedCollarEmbeddings.regularParameters (parameters s)) t q).mpr hq
  have he := C2KerrStationaryBHConsumer.ef_radius_return (parameters s) c (angles t 0,q) hs
  change attachedRadius (parameters s) (parameter (parameters s) (.ef c) (angles t 0,q)) = 0 at he
  refine ⟨hs,he,?_⟩
  change attachedRadius (parameters s) (parameter (parameters s) (.ef c) (angles t 0,q)) < _
  rw [he]
  have hM := s.mass_positive
  linarith [s.receiver_far,s.radial_overlap]

theorem north_zero_admitted (s : Source) :
    parameter (parameters s) (.ef (false,(0,false))) (angles 0 0,north) ∈ U_infall s := by
  exact (off_ring_zero_admitted s (false,(0,false)) 0 north
    (by change (1 : ℝ) ≠ 0; norm_num)).2.2

/-! The auxiliary layer retains context name, actual Attached point and every
requested open neighborhood. Its base protocol is selected from the accepted
all-point temporal cover, independently of any capacity answer. -/
structure Request (s : Source) where
  name : ContextName
  center : Spacetime s
  neighborhood : Set (Spacetime s)
  neighborhood_open : IsOpen neighborhood
  center_mem : center ∈ neighborhood
  in_context : neighborhood ⊆ context s name

def refineRequest (s : Source) (i : ContextName) (z : Spacetime s)
    (hz : z ∈ context s i) (O : Set (Spacetime s)) (hO : IsOpen O) (hzO : z ∈ O) :
    Request s :=
  ⟨i,z,O ∩ context s i,hO.inter (context_open s i),⟨hzO,hz⟩,inter_subset_right⟩

def base (s : Source) (r : Request s) :=
  C2KerrStationaryBHConsumer.baseProtocol (parameters s) r.center

theorem request_window_exists (s : Source) (r : Request s) :
    ∃ U : Region (parameters s), IsOpen U.val ∧ r.center ∈ U.val ∧
      IsCompact (closure U.val) ∧
      closure U.val ⊆ patch (parameters s) (base s r).piece (base s r).angle
        (base s r).origin ∩ r.neighborhood ∧
      ∀ S T : Region (parameters s), ∀ hSU : S.val ⊆ U.val, ∀ hTU : T.val ⊆ U.val,
        ∀ hST : Disjoint S.val T.val,
        Tendsto (fun n => minimumValue (parameters s) (base s r).piece (base s r).angle
          (base s r).origin n
          (windowBoundary (parameters s) (base s r).piece (base s r).angle
            (base s r).origin n U.val S T hSU hTU hST)) atTop
          (𝓝 (continuumMinimum (nativeVolume (parameters s))
            (targetKernel (parameters s) (base s r).piece (base s r).angle
              (base s r).origin U.val U.val)
            (nativeBoundaryData (parameters s) S T hST))) :=
  original_full_continuum_minimum_basis (parameters s) (base s r).piece
    (base s r).angle (base s r).origin ⟨r.center,(base s r).center_mem⟩
    r.neighborhood r.neighborhood_open r.center_mem

def window (s : Source) (r : Request s) : Region (parameters s) :=
  Classical.choose (request_window_exists s r)

theorem request_window_geometry (s : Source) (r : Request s) :
    IsOpen (window s r).val ∧ r.center ∈ (window s r).val ∧
      IsCompact (closure (window s r).val) ∧
      closure (window s r).val ⊆ r.neighborhood ∩ context s r.name := by
  have h := Classical.choose_spec (request_window_exists s r)
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro z hz
  exact ⟨(h.2.2.2.1 hz).2,r.in_context ((h.2.2.2.1 hz).2)⟩

theorem windows_cofinal (s : Source) (i : ContextName) (z : Spacetime s)
    (hz : z ∈ context s i) (O : Set (Spacetime s)) (hO : IsOpen O) (hzO : z ∈ O) :
    ∃ r : Request s, r.name = i ∧ r.center = z ∧
      IsOpen (window s r).val ∧ z ∈ (window s r).val ∧
      IsCompact (closure (window s r).val) ∧
      closure (window s r).val ⊆ O ∩ context s i := by
  let r := refineRequest s i z hz O hO hzO
  have h := request_window_geometry s r
  refine ⟨r,rfl,rfl,h.1,h.2.1,h.2.2.1,?_⟩
  intro w hw
  exact ⟨(h.2.2.2 hw).1.1,(h.2.2.2 hw).2⟩

/-- Strong carrier-level admission: EVERY point and EVERY open neighborhood
receives a local window in one of the three completed contexts. -/
theorem every_point_windows_cofinal (s : Source) (z : Spacetime s)
    (O : Set (Spacetime s)) (hO : IsOpen O) (hzO : z ∈ O) :
    ∃ r : Request s, r.center = z ∧ IsOpen (window s r).val ∧
      z ∈ (window s r).val ∧ IsCompact (closure (window s r).val) ∧
      closure (window s r).val ⊆ O := by
  obtain ⟨i,hi⟩ := every_point_covered s z
  obtain ⟨r,_,hr,ho,hz,hc,hs⟩ := windows_cofinal s i z hi O hO hzO
  exact ⟨r,hr,ho,hz,hc,hs.trans inter_subset_left⟩

/-- Full boundary-query type: every disjoint measurable null-frontier source
and sink Region in the earned window is admitted, before the stage n. -/
structure Query (s : Source) (r : Request s) where
  source : Region (parameters s)
  sink : Region (parameters s)
  source_in : source.val ⊆ (window s r).val
  sink_in : sink.val ⊆ (window s r).val
  separated : Disjoint source.val sink.val

abbrev ProfileIndex (s : Source) := Σ r : Request s, Query s r

theorem every_boundary_query_admitted (s : Source) (r : Request s)
    (S T : Region (parameters s)) (hS : S.val ⊆ (window s r).val)
    (hT : T.val ⊆ (window s r).val) (hST : Disjoint S.val T.val) :
    ∃ q : Query s r, q.source = S ∧ q.sink = T :=
  ⟨⟨S,T,hS,hT,hST⟩,rfl,rfl⟩

/-- Raw original whole-path minimum, with the original site alphabet,
zero-weight labels, full native cell weights and frozen chosen paths. -/
def finiteProfile (s : Source) (n : ℕ) (j : ProfileIndex s) : ℝ :=
  minimumValue (parameters s) (base s j.1).piece (base s j.1).angle
    (base s j.1).origin n
    (windowBoundary (parameters s) (base s j.1).piece (base s j.1).angle
      (base s j.1).origin n (window s j.1).val
      j.2.source j.2.sink j.2.source_in j.2.sink_in j.2.separated)

/-- Infimum over ALL lawful measurable native cuts in the SAME native
spacetime-volume-squared units. No target optimizer is an input. -/
def continuumProfile (s : Source) (j : ProfileIndex s) : ℝ :=
  continuumMinimum (nativeVolume (parameters s))
    (targetKernel (parameters s) (base s j.1).piece (base s j.1).angle
      (base s j.1).origin (window s j.1).val (window s j.1).val)
    (nativeBoundaryData (parameters s) j.2.source j.2.sink j.2.separated)

/-- Coordinatewise native full-minimum convergence returns the complete
request/query profile in its ordinary product topology; it is not uniform
convergence or a limit for one unbounded macroscopic context minimum. -/
theorem native_capacity_profile_tendsto (s : Source) :
    Tendsto (finiteProfile s) atTop (𝓝 (continuumProfile s)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact (Classical.choose_spec (request_window_exists s j.1)).2.2.2.2
    j.2.source j.2.sink j.2.source_in j.2.sink_in j.2.separated

theorem exterior_stationary (s : Source) (τ : ℝ) (z : Spacetime s) :
    C2KerrAttachedTimeFlow.flow (parameters s) τ z ∈ U_ext s ↔ z ∈ U_ext s :=
  KerrCapacityConsumer.exterior_stationary s τ z

theorem infall_stationary (s : Source) (τ : ℝ) (z : Spacetime s) :
    C2KerrAttachedTimeFlow.flow (parameters s) τ z ∈ U_infall s ↔ z ∈ U_infall s := by
  change attachedRadius (parameters s) (C2KerrAttachedTimeFlow.flow (parameters s) τ z) <
    s.infallRadius ↔ _
  rw [C2KerrAttachedTimeFlow.flow_radius]
  rfl

theorem receiver_clock_transport (s : Source) (τ : ℝ) :
    C2KerrAttachedTimeFlow.flow (parameters s) τ '' U_rad s =
      U_rad (KerrCapacityConsumer.shiftedSource s τ) :=
  KerrCapacityConsumer.receiver_clock_transport s τ

/-- Exact return to the original full native carrier, alongside the paid
positive-sector restriction and the raw native capacity-profile limit. -/
theorem full_stationary_capacity_return (s : Source) :
    (U_ext s ∪ U_infall s) ∪ U_rad s = univ ∧
    (∀ i, context s i ∩ KerrCapacityConsumer.sourceDomain s =
      KerrCapacityConsumer.context s i) ∧
    (∀ τ z, C2KerrAttachedTimeFlow.flow (parameters s) τ z ∈ U_ext s ↔ z ∈ U_ext s) ∧
    (∀ τ z, C2KerrAttachedTimeFlow.flow (parameters s) τ z ∈ U_infall s ↔ z ∈ U_infall s) ∧
    Tendsto (finiteProfile s) atTop (𝓝 (continuumProfile s)) :=
  ⟨exact_full_cover s,positive_context_restriction s,exterior_stationary s,
    infall_stationary s,native_capacity_profile_tendsto s⟩

end SixBirdsBH.Singularity.C2.FullKerrCapacity
