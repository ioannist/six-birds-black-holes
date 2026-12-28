import SixBirdsBH.Singularity.Localization.Geometry
import SixBirdsBH.Singularity.Completion.Core
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt

/-! Actual SAME native growing route vectors, embedded by zero padding in the
common carrier Nat→Real with the product topology. Their completed vector data
are zero; this is NOT a normalized quantum-state limit or a trace-preserving
quantum completion. The gauge-invariant target is an actual scaled population
contrast at each finite depth. Its unbounded resolution-dependent scale is
explicit. Physical/geometric recognition of this completion remains separate.
F36 is invoked from the full unchanged source module, rebuilt against the
existing receipt owner of its F2 dependency. -/
noncomputable section
open Filter Topology
open scoped BigOperators
namespace SixBirdsBH.Singularity.Completion.Model
open SixBirdsBH.Singularity.Localization
open SixBirdsMetaMath.FoundationsIV.Transport.DescentRepair
open SixBirdsBH.Singularity.Completion.Core

/-- Explicit depth adapter: every process stage j uses native resolution j+2. -/
def resolutionDepth (j : Nat) : Nat := j+2

theorem shifted_cell_count_lower (j : Nat) : 4≤cellCount (resolutionDepth j) := by
  have h : 1≤(2 : Nat)^j := Nat.succ_le_of_lt (pow_pos (by decide) j)
  simpa [cellCount,resolutionDepth,pow_add] using Nat.mul_le_mul_right 4 h

inductive Process where
  | smooth | plus | minus
  deriving DecidableEq,Fintype

/-- Actual first-cell dipole in the shared contiguous physical site chart. -/
def needleNat (n : Nat) : ℝ := if n=0 then 1 else if n=1 then -1 else 0

/-- Zero padding of the actual finite native vector, expressed in its contiguous
coordinate chart. The chart theorem below earns identity with normalizedRoute. -/
def paddedRoute (j : Nat) (plus : Bool) (n : Nat) : ℝ :=
  if n<cellCount (resolutionDepth j)*2 then
    (1+(if plus then 1 else -1)*delta (resolutionDepth j)*needleNat n)/Real.sqrt (routeNormSq (resolutionDepth j))
  else 0

theorem needle_nat_chart (j : Nat) (p : Sites (resolutionDepth j)) :
    needleNat (siteChart (resolutionDepth j) p).val=needle p := by
  rcases p with ⟨r,s⟩
  fin_cases s
  · by_cases hr : r.val=0
    · simp [needleNat,site_chart_value,needle,hr]
    · have h0 : 2*r.val≠0 := by omega
      have h1 : 2*r.val≠1 := by omega
      simp [needleNat,site_chart_value,needle,hr,h0,h1]
  · have h0 : 2*r.val+1≠0 := by omega
    by_cases hr : r.val=0
    · simp [needleNat,site_chart_value,needle,hr]
    · have h1 : 2*r.val+1≠1 := by omega
      simp [needleNat,site_chart_value,needle,hr,h0,h1]

theorem padded_route_chart (j : Nat) (plus : Bool) (p : Sites (resolutionDepth j)) :
    paddedRoute j plus (siteChart (resolutionDepth j) p).val=normalizedRoute (resolutionDepth j) plus p := by
  rw [paddedRoute,if_pos (siteChart (resolutionDepth j) p).isLt,needle_nat_chart]
  rfl

theorem padded_route_first_cell (j : Nat) (plus : Bool) (s : Fin 2) :
    paddedRoute j plus s.val=normalizedRoute (resolutionDepth j) plus (0,s) := by
  simpa only [site_chart_value,Fin.val_zero,Nat.mul_zero,Nat.zero_add] using
    padded_route_chart j plus (0,s)

/-- The common-coordinate vectors are the SAME unit source vectors used by
native route localization, before their coordinatewise mass escapes. -/
theorem actual_finite_unit_norm (j : Nat) (plus : Bool) :
    (∑p : Sites (resolutionDepth j),(paddedRoute j plus (siteChart (resolutionDepth j) p).val)^2)=1 := by
  simp_rw [padded_route_chart]
  exact normalized_route_unit_norm (resolutionDepth j) plus

theorem padded_support (j : Nat) (plus : Bool) (n : Nat)
    (hn : cellCount (resolutionDepth j)*2≤n) : paddedRoute j plus n=0 := by
  simp [paddedRoute,Nat.not_lt.mpr hn]

theorem cell_count_nat_limit : Tendsto (fun j => cellCount (resolutionDepth j)) atTop atTop := by
  simpa [cellCount,resolutionDepth] using
    (tendsto_add_atTop_iff_nat 2).2
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2 : Nat)))

theorem cell_count_real_limit : Tendsto (fun j => (cellCount (resolutionDepth j) : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp cell_count_nat_limit

theorem route_delta_limit : Tendsto (fun j => delta (resolutionDepth j)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp cell_count_real_limit

theorem route_norm_sq_limit : Tendsto (fun j => routeNormSq (resolutionDepth j)) atTop atTop := by
  apply tendsto_atTop_mono (fun j => ?_)
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ)<2) cell_count_real_limit)
  dsimp [routeNormSq]
  nlinarith [sq_nonneg (delta (resolutionDepth j))]

theorem inverse_route_norm_limit :
    Tendsto (fun j => (Real.sqrt (routeNormSq (resolutionDepth j)))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp route_norm_sq_limit)

theorem eventually_inside (n : Nat) : ∀ᶠ j in atTop,n<cellCount (resolutionDepth j)*2 := by
  filter_upwards [cell_count_nat_limit.eventually (eventually_ge_atTop (n+1))] with j hj
  omega

theorem actual_padded_coordinate_limit (plus : Bool) (n : Nat) :
    Tendsto (fun j => paddedRoute j plus n) atTop (𝓝 0) := by
  have hc : Tendsto (fun j => 1+(if plus then (1 : ℝ) else -1)*delta (resolutionDepth j)*needleNat n)
      atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (((tendsto_const_nhds (x := if plus then (1 : ℝ) else -1)).mul route_delta_limit).mul_const (needleNat n))
  have hh := hc.mul inverse_route_norm_limit
  apply (show Tendsto (fun j =>
    (1+(if plus then (1 : ℝ) else -1)*delta (resolutionDepth j)*needleNat n)/(Real.sqrt (routeNormSq (resolutionDepth j))))
      atTop (𝓝 0) from by simpa [div_eq_mul_inv] using hh).congr'
  filter_upwards [eventually_inside n] with j hj
  simp [paddedRoute,hj]

/-- The regular control is a fixed unit basis vector outside the observed pair. -/
def smoothField (n : Nat) : ℝ := if n=2 then 1 else 0

def history (p : Process) (j : Nat) : Nat → ℝ :=
  match p with
  | .smooth => smoothField
  | .plus => paddedRoute j true
  | .minus => paddedRoute j false

def ell : Process → Bool
  | .smooth => true
  | .plus => false
  | .minus => false

/-- Reached product-limit DATA. False means zero local vector data; it is not
an additional normalized quantum state. -/
def limitChart (q : Bool) : Nat → ℝ := if q then smoothField else 0

theorem actual_coordinate_limit (p : Process) (n : Nat) :
    Tendsto (fun j => history p j n) atTop (𝓝 (limitChart (ell p) n)) := by
  cases p
  · exact tendsto_const_nhds
  · exact actual_padded_coordinate_limit true n
  · exact actual_padded_coordinate_limit false n

/-- Genuine full product-topology limit in ONE common ambient carrier. -/
theorem actual_full_limit (p : Process) :
    Tendsto (history p) atTop (𝓝 (limitChart (ell p))) :=
  tendsto_pi_nhds.2 (actual_coordinate_limit p)

theorem limit_chart_injective : Function.Injective limitChart := by
  intro a b he
  cases a <;> cases b <;> try rfl
  all_goals
    have hh := congrFun he 2
    norm_num [limitChart,smoothField] at hh

theorem ell_surjective : Function.Surjective ell := by
  intro q
  cases q
  · exact ⟨.plus,rfl⟩
  · exact ⟨.smooth,rfl⟩

/-- The actual diagonal two-site population observable has these coefficients,
independent of the unknown route and process. -/
def populationWeight (j : Nat) : ℝ := routeNormSq (resolutionDepth j)/(4*delta (resolutionDepth j))

def populationProbe (p : Process) (j : Nat) : ℝ :=
  populationWeight j*((history p j 0)^2-(history p j 1)^2)

def target (p : Process) : ℝ := populationProbe p 0

theorem population_probe_return (p : Process) (j : Nat) :
    populationProbe p j=match p with | .smooth => 0 | .plus => 1 | .minus => -1 := by
  cases p
  · simp [populationProbe,history,smoothField]
  · change routeNormSq (resolutionDepth j)/(4*delta (resolutionDepth j))*
      ((paddedRoute j true 0)^2-(paddedRoute j true 1)^2)=1
    have h0 : paddedRoute j true 0=normalizedRoute (resolutionDepth j) true (0,0) := by
      simpa using padded_route_first_cell j true (0 : Fin 2)
    have h1 : paddedRoute j true 1=normalizedRoute (resolutionDepth j) true (0,1) := by
      simpa using padded_route_first_cell j true (1 : Fin 2)
    rw [h0,h1]
    exact first_cell_population_contrast (resolutionDepth j) true
  · change routeNormSq (resolutionDepth j)/(4*delta (resolutionDepth j))*
      ((paddedRoute j false 0)^2-(paddedRoute j false 1)^2)=-1
    have h0 : paddedRoute j false 0=normalizedRoute (resolutionDepth j) false (0,0) := by
      simpa using padded_route_first_cell j false (0 : Fin 2)
    have h1 : paddedRoute j false 1=normalizedRoute (resolutionDepth j) false (0,1) := by
      simpa using padded_route_first_cell j false (1 : Fin 2)
    rw [h0,h1]
    exact first_cell_population_contrast (resolutionDepth j) false

theorem target_return (p : Process) :
    target p=match p with | .smooth => 0 | .plus => 1 | .minus => -1 := population_probe_return p 0

theorem actual_target_limit (p : Process) :
    Tendsto (populationProbe p) atTop (𝓝 (target p)) := by
  have he : populationProbe p=(fun _ : Nat => target p) := by
    funext j
    rw [population_probe_return,target_return]
  rw [he]
  exact tendsto_const_nhds

theorem population_weight_formula (j : Nat) :
    populationWeight j=(cellCount (resolutionDepth j) : ℝ)^2/2+1/(2*(cellCount (resolutionDepth j) : ℝ)) := by
  have hk : (cellCount (resolutionDepth j) : ℝ)≠0 := ne_of_gt (by exact_mod_cast cellCount_pos (resolutionDepth j))
  dsimp [populationWeight,routeNormSq,delta]
  field_simp [hk]
  ring

/-- A growing coefficient is an explicit control against mistaking the target
for a uniformly bounded continuous observable on the limiting vector data. -/
theorem population_weight_diverges : Tendsto populationWeight atTop atTop := by
  apply tendsto_atTop_mono (fun j => ?_)
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ)<1/2) cell_count_real_limit)
  rw [population_weight_formula]
  have hk : (1 : ℝ)≤cellCount (resolutionDepth j) := by
    exact_mod_cast Nat.succ_le_of_lt (cellCount_pos (resolutionDepth j))
  have hp : (0 : ℝ)≤1/(2*(cellCount (resolutionDepth j) : ℝ)) := by positivity
  nlinarith [sq_nonneg ((cellCount (resolutionDepth j) : ℝ)-1)]

def p0 : Process := .plus

/-- A declared finite recognized-regular subcarrier, without a smooth-geometry
recognition claim. -/
def classicalEmbedding (_ : Unit) : Bool := true

def sectionPlus (q : Bool) : Process := if q then .smooth else .plus

def sectionMinus (q : Bool) : Process := if q then .smooth else .minus

theorem section_plus_return : Function.RightInverse sectionPlus ell := by intro q; cases q <;> rfl
theorem section_minus_return : Function.RightInverse sectionMinus ell := by intro q; cases q <;> rfl

theorem sections_split_at_singular_value :
    target (sectionPlus false)=1 ∧ target (sectionMinus false)=-1 := by
  norm_num [sectionPlus,sectionMinus,target_return]

theorem actual_split_pair : SingularTargetObstruction ell target (.plus,.minus) := by
  constructor
  · rfl
  · norm_num [target_return]

theorem raw_path_dependent : PathDependentLimit ell target :=
  ⟨(.plus,.minus),actual_split_pair⟩

theorem raw_not_completed : ¬TargetLimitCompleted ell target :=
  (path_dependent_iff_not_completed ell target ell_surjective).1 raw_path_dependent

theorem raw_no_full_factor : ¬∃ bar : Bool → ℝ,bar ∘ ell=target := by
  rw [←target_limit_completed_iff_factorization]
  exact raw_not_completed

theorem section_choice_does_not_complete :
    ¬(∀ p,target (sectionPlus (ell p))=target p) ∧
    ¬(∀ p,target (sectionMinus (ell p))=target p) := by
  constructor
  · intro h
    have hh := h .minus
    norm_num [sectionPlus,ell,target_return] at hh
  · intro h
    have hh := h .plus
    norm_num [sectionMinus,ell,target_return] at hh

theorem selected_not_current : ¬CurrentRealizedLimit classicalEmbedding ell p0 := by
  simp [CurrentRealizedLimit,classicalEmbedding,ell,p0]

theorem smooth_is_current : CurrentRealizedLimit classicalEmbedding ell .smooth := ⟨(),rfl⟩

theorem raw_signature_not_removable : ¬RemovableByCompletion classicalEmbedding ell target p0 := by
  intro hr
  exact raw_not_completed hr.2

/-- A changed-target control. Squaring erases the sign of the genuine readout;
this is NOT the target-preserving path-memory repair. -/
def squaredSignature (p : Process) : ℝ := (target p)^2

def squareFactor (q : Bool) : ℝ := if q then 0 else 1

theorem squared_signature_completed : TargetLimitCompleted ell squaredSignature := by
  refine ⟨squareFactor,?_⟩
  funext p
  cases p <;> norm_num [squareFactor,ell,squaredSignature,target_return]

theorem squared_signature_removable : RemovableByCompletion classicalEmbedding ell squaredSignature p0 :=
  ⟨selected_not_current,squared_signature_completed⟩

theorem squaring_is_lossy : target .plus≠target .minus ∧ squaredSignature .plus=squaredSignature .minus := by
  norm_num [squaredSignature,target_return]

theorem target_preserving_repair :
    SourceRefinement (singularPathRepairQuotient ell target) ell ∧
    TargetLimitCompleted (singularPathRepairQuotient ell target) target :=
  ⟨singular_path_repair_refines ell target,singular_path_repair_completes ell target⟩

theorem repaired_target_and_limit_return (p : Process) :
    (singularPathRepairQuotient ell target p).1=ell p ∧
    (singularPathRepairQuotient ell target p).2=target p := ⟨rfl,rfl⟩

theorem repaired_processes_separate :
    singularPathRepairQuotient ell target .plus≠singularPathRepairQuotient ell target .minus := by
  intro he
  exact actual_split_pair.2 (congrArg Prod.snd he)

/-- Actual instance of the FULL strengthened upstream F36 theorem, with every
surjectivity/current/signature/renormalization object supplied independently. -/
def actual_F36_paper_return :=
  singular_limit_completion_paper_strengthened classicalEmbedding ell target
    target squaredSignature p0 ell_surjective

end SixBirdsBH.Singularity.Completion.Model
