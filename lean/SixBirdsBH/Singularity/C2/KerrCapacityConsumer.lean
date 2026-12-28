import SixBirdsQGGR.Continuum.KerrStationaryBHConsumer

/-! Concrete BH consumption of the accepted stationary rotating-Kerr native
capacity law. The source consists only of physical parameters and frozen
observer thresholds. The finite readout is the original native whole-path
minimum and the continuum readout is the infimum over all lawful measurable
cuts in the SAME native volume. The profile topology is the ordinary product
topology of real coordinates, with native spacetime-volume-squared units.

This cofinal local positive-radius return does not recognize maximality,
event/Cauchy horizons, physical Hawking radiation, a quantum-record/entropy
capacity, a triple-free access cover, or a genuinely evaporating spacetime.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology

namespace SixBirdsBH.Singularity.C2.KerrCapacityConsumer
open SixBirdsQGGR.Continuum
open C2GlobalSphere C2KerrVaidya C2KerrCornerAttachment C2KerrAttachedAnalyticAtlas
open C2KerrAttachedHausdorff
open C2KerrAttachedRadius C2KerrNativeLocalOrders C2KerrNativeGlobalMeasure
open C2KerrNativeSampling C2KerrNativeMeasurementLimit C2KerrNativePathCapacity
open C2KerrNativeWindowedKernel C2NativeContinuumMinimum

/-- Declared BH stationary source and observation protocol. No successful
matching, minimum, convergence, or continuum-answer field is supplied. -/
structure Source where
  mass : ℝ
  spin : ℝ
  mass_positive : 0 < mass
  rotating : spin ≠ 0
  subextremal : spin^2 < mass^2
  receiverRadius : ℝ
  infallRadius : ℝ
  earlyTime : ℝ
  receiver_far : 2*mass < receiverRadius
  radial_overlap : receiverRadius < infallRadius

def parameters (s : Source) : C2KerrCornerAttachment.Parameters :=
  ⟨s.mass,s.spin,s.mass_positive,s.rotating,s.subextremal⟩

def observer (s : Source) : C2KerrStationaryBHConsumer.Observer (parameters s) :=
  ⟨s.receiverRadius,s.infallRadius,s.earlyTime,s.receiver_far,s.radial_overlap⟩

def fromParameters (P : C2KerrCornerAttachment.Parameters) (t : ℝ) : Source where
  mass := P.M
  spin := P.a
  mass_positive := P.hM
  rotating := P.ha
  subextremal := P.hsub
  receiverRadius := 2*P.M+1
  infallRadius := 2*P.M+2
  earlyTime := t
  receiver_far := by linarith
  radial_overlap := by linarith

theorem every_rotating_parameter_admitted (P : C2KerrCornerAttachment.Parameters)
    (t : ℝ) : parameters (fromParameters P t) = P ∧
      (fromParameters P t).earlyTime = t := by
  constructor <;> rfl

/-- A populated physical parameter/observer example: M=2, a=1,
receiver radius 5, infall cutoff 6, and early-time cutoff 0. -/
def rationalSource : Source where
  mass := 2
  spin := 1
  mass_positive := by norm_num
  rotating := by norm_num
  subextremal := by norm_num
  receiverRadius := 5
  infallRadius := 6
  earlyTime := 0
  receiver_far := by norm_num
  radial_overlap := by norm_num

theorem physical_source_nonempty : Nonempty Source := ⟨rationalSource⟩

theorem mass_spin_return (s : Source) :
    (parameters s).M = s.mass ∧ (parameters s).a = s.spin := ⟨rfl,rfl⟩

abbrev Spacetime (s : Source) := Attached (parameters s)
abbrev ContextName := C2KerrStationaryBHConsumer.ContextName

local instance sourceMeasurable (s : Source) : MeasurableSpace (Spacetime s) :=
  borel (Spacetime s)
local instance sourceBorel (s : Source) : BorelSpace (Spacetime s) := ⟨rfl⟩

/-- Actual native positive-radius domain; the cover is not declared to
include the nonpositive-radius sectors of the attached Kerr carrier. -/
def sourceDomain (s : Source) : Set (Spacetime s) :=
  {z | 0 < attachedRadius (parameters s) z}

def U_ext (s : Source) : Set (Spacetime s) :=
  {z | C2KerrHorizonTransition.rp s.mass s.spin < attachedRadius (parameters s) z}

def U_infall (s : Source) : Set (Spacetime s) :=
  {z | 0 < attachedRadius (parameters s) z ∧
    attachedRadius (parameters s) z < s.infallRadius}

/-- Fixed outgoing EF receiver branch. Coordinate zero is the retarded-time
cutoff, without an identification with Hawking-radiation observables. -/
def U_rad (s : Source) : Set (Spacetime s) :=
  parameter (parameters s) (.ef (false,(0,false))) ''
    {x : Space | s.receiverRadius < x.1 1 ∧ x.1 0 < s.earlyTime}

def context (s : Source) : ContextName → Set (Spacetime s)
  | .ext => U_ext s
  | .infall => U_infall s
  | .rad => U_rad s

theorem context_match (s : Source) (i : ContextName) :
    context s i = C2KerrStationaryBHConsumer.context (parameters s) (observer s) i := by
  cases i <;> rfl

theorem context_open (s : Source) (i : ContextName) : IsOpen (context s i) := by
  rw [context_match]
  exact C2KerrStationaryBHConsumer.context_open (parameters s) (observer s) i

theorem exact_source_cover (s : Source) :
    (U_ext s ∪ U_infall s) ∪ U_rad s = sourceDomain s :=
  C2KerrStationaryBHConsumer.exact_positive_cover (parameters s) (observer s)

/-- Exact cover at every original sampling stage, without a positive-weight
filter, new alphabet, common refinement, or replacement path. -/
theorem original_site_cover (s : Source) (a : Piece) (p : Sphere)
    (u0 : Coord) (n : ℕ) :
    (retainedSites (parameters s) a p u0 n (U_ext s) ∪
      retainedSites (parameters s) a p u0 n (U_infall s)) ∪
      retainedSites (parameters s) a p u0 n (U_rad s) =
      retainedSites (parameters s) a p u0 n (sourceDomain s) :=
  C2KerrStationaryBHConsumer.original_site_cover (parameters s) (observer s) a p u0 n

/-- Populated overlap is an applicability witness for this native geometric
cover; it is not a triple-free T5 access-cover certificate. -/
theorem overlap_all_angles (s : Source) (q : Sphere) :
    parameter (parameters s) (.ef (false,(0,false)))
      (angles (s.earlyTime-1) ((s.receiverRadius+s.infallRadius)/2),q) ∈
        (U_ext s ∩ U_infall s) ∩ U_rad s :=
  C2KerrStationaryBHConsumer.triple_overlap_all_angles (parameters s) (observer s) q

/-- BH requests contain only a context, a point and its chosen open
neighborhood; these choices are frozen before sample stage n. -/
structure Request (s : Source) where
  name : ContextName
  center : Spacetime s
  neighborhood : Set (Spacetime s)
  neighborhood_open : IsOpen neighborhood
  center_mem : center ∈ neighborhood
  in_context : neighborhood ⊆ context s name

def nativeRequest (s : Source) (r : Request s) :
    C2KerrStationaryBHConsumer.Request (parameters s) (observer s) where
  name := r.name
  center := r.center
  neighborhood := r.neighborhood
  neighborhood_open := r.neighborhood_open
  center_mem := r.center_mem
  in_context := by
    rw [← context_match]
    exact r.in_context

def ofNativeRequest (s : Source)
    (r : C2KerrStationaryBHConsumer.Request (parameters s) (observer s)) : Request s where
  name := r.name
  center := r.center
  neighborhood := r.neighborhood
  neighborhood_open := r.neighborhood_open
  center_mem := r.center_mem
  in_context := by
    rw [context_match]
    exact r.in_context

def window (s : Source) (r : Request s) : Region (parameters s) :=
  C2KerrStationaryBHConsumer.requestWindow (parameters s) (observer s) (nativeRequest s r)

def base (s : Source) (r : Request s) :=
  C2KerrStationaryBHConsumer.requestBase (parameters s) (observer s) (nativeRequest s r)

/-- All measurable null-frontier source/sink queries in the derived window;
no desired cut or optimum is part of the query. -/
structure Query (s : Source) (r : Request s) where
  source : Region (parameters s)
  sink : Region (parameters s)
  source_in : source.val ⊆ (window s r).val
  sink_in : sink.val ⊆ (window s r).val
  separated : Disjoint source.val sink.val

abbrev ProfileIndex (s : Source) := Σ r : Request s, Query s r

def nativeIndex (s : Source) (j : ProfileIndex s) :
    C2KerrStationaryBHConsumer.ProfileIndex (parameters s) (observer s) :=
  ⟨nativeRequest s j.1,⟨j.2.source,j.2.sink,j.2.source_in,j.2.sink_in,j.2.separated⟩⟩

/-- Every upstream request/query is admitted: the local interpretation
has not obtained convergence by narrowing the original profile. -/
theorem nativeIndex_surjective (s : Source) : Function.Surjective (nativeIndex s) := by
  rintro ⟨r,q⟩
  refine ⟨⟨ofNativeRequest s r,⟨q.source,q.sink,?_,?_,q.separated⟩⟩,?_⟩
  · exact q.source_in
  · exact q.sink_in
  · rfl

/-- Explicit raw finite BH capacity readout. `minimumValue` retains every
original label, full whole-cell weights and whole frozen chosen paths. -/
def finiteProfile (s : Source) (n : ℕ) (j : ProfileIndex s) : ℝ :=
  minimumValue (parameters s) (base s j.1).piece (base s j.1).angle
    (base s j.1).origin n
    (windowBoundary (parameters s) (base s j.1).piece (base s j.1).angle
      (base s j.1).origin n (window s j.1).val
      j.2.source j.2.sink j.2.source_in j.2.sink_in j.2.separated)

/-- Explicit raw continuum readout in the same physical parameters and
nativeVolume: an infimum over ALL lawful measurable cuts, not a presumed
minimizer or a fitted area/entropy normalization. -/
def continuumProfile (s : Source) (j : ProfileIndex s) : ℝ :=
  continuumMinimum (nativeVolume (parameters s))
    (targetKernel (parameters s) (base s j.1).piece (base s j.1).angle
      (base s j.1).origin (window s j.1).val (window s j.1).val)
    (nativeBoundaryData (parameters s) j.2.source j.2.sink j.2.separated)

theorem finite_readout_match (s : Source) (n : ℕ) (j : ProfileIndex s) :
    finiteProfile s n j = C2KerrStationaryBHConsumer.finiteProfile
      (parameters s) (observer s) n (nativeIndex s j) := rfl

theorem continuum_readout_match (s : Source) (j : ProfileIndex s) :
    continuumProfile s j = C2KerrStationaryBHConsumer.continuumProfile
      (parameters s) (observer s) (nativeIndex s j) := rfl

/-- Actual local BH capacity return in the ordinary product topology of
real profiles. All observer/request/boundary choices precede stage n. -/
theorem native_capacity_profile_tendsto (s : Source) :
    Tendsto (finiteProfile s) atTop (𝓝 (continuumProfile s)) := by
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_pi_nhds.mp
    (C2KerrStationaryBHConsumer.full_native_context_profile_tendsto
      (parameters s) (observer s)) (nativeIndex s j)

/-- The requests cover every open neighborhood of every native context
point; their windows remain relatively compact and inside that neighborhood. -/
theorem windows_cofinal (s : Source) (i : ContextName) (z : Spacetime s)
    (hz : z ∈ context s i) (O : Set (Spacetime s)) (hO : IsOpen O) (hzO : z ∈ O) :
    ∃ r : Request s, r.name = i ∧ r.center = z ∧
      IsOpen (window s r).val ∧ z ∈ (window s r).val ∧
      IsCompact (closure (window s r).val) ∧
      closure (window s r).val ⊆ O ∩ context s i := by
  let r : Request s := ⟨i,z,O ∩ context s i,hO.inter (context_open s i),
    ⟨hzO,hz⟩,inter_subset_right⟩
  have h := C2KerrStationaryBHConsumer.request_window_geometry
    (parameters s) (observer s) (nativeRequest s r)
  refine ⟨r,rfl,rfl,h.1,h.2.1,h.2.2.1,?_⟩
  intro w hw
  exact (h.2.2.2 hw).1

theorem exterior_stationary (s : Source) (τ : ℝ) (z : Spacetime s) :
    C2KerrAttachedTimeFlow.flow (parameters s) τ z ∈ U_ext s ↔ z ∈ U_ext s :=
  C2KerrStationaryBHConsumer.ext_stationary (parameters s) τ z

theorem infall_stationary (s : Source) (τ : ℝ) (z : Spacetime s) :
    C2KerrAttachedTimeFlow.flow (parameters s) τ z ∈ U_infall s ↔ z ∈ U_infall s :=
  C2KerrStationaryBHConsumer.infall_stationary (parameters s) (observer s) τ z

def shiftedSource (s : Source) (τ : ℝ) : Source :=
  { s with earlyTime := s.earlyTime+τ }

/-- The receiver cutoff TRANSPORTS under the stationary time action; it is
not falsely held fixed. Geometry and mass/spin remain the original ones. -/
theorem receiver_clock_transport (s : Source) (τ : ℝ) :
    C2KerrAttachedTimeFlow.flow (parameters s) τ '' U_rad s =
      U_rad (shiftedSource s τ) :=
  C2KerrStationaryBHConsumer.receiver_time_transport (parameters s) (observer s) τ

def massHistory (s : Source) (_ : ℝ) : ℝ := s.mass
def spinHistory (s : Source) (_ : ℝ) : ℝ := s.spin

/-- A nonzero linear mass-loss history cannot be identified with this
stationary source. This does not assert nonexistence of evaporating models. -/
theorem stationary_not_mass_loss (s : Source) (m0 κ : ℝ) (hκ : κ ≠ 0) :
    ¬ ∀ t : ℝ, massHistory s t = m0-κ*t := by
  intro h
  have h0 := h 0
  have h1 := h 1
  simp only [massHistory,mul_zero,sub_zero] at h0
  simp only [massHistory,mul_one] at h1
  apply hκ
  linarith

/-- Exact demanded stationary marginal, with no evaporating or quantum
clause inserted as a premise or inferred as an output. -/
theorem stationary_capacity_return (s : Source) :
    (U_ext s ∪ U_infall s) ∪ U_rad s = sourceDomain s ∧
    (∀ τ z, C2KerrAttachedTimeFlow.flow (parameters s) τ z ∈ U_ext s ↔ z ∈ U_ext s) ∧
    Tendsto (finiteProfile s) atTop (𝓝 (continuumProfile s)) :=
  ⟨exact_source_cover s,exterior_stationary s,native_capacity_profile_tendsto s⟩

end SixBirdsBH.Singularity.C2.KerrCapacityConsumer
