import SixBirdsBH.Limits.Witness.CellQuantum
import SixBirdsBH.Limits.Witness.CapacityReturn

/-! Corrected original cell × internal-qubit protocol interface. The uniform
M₂ readouts are derived from the SAME original route density before applying
the fixed-pool payload theorem. The older scalar-unitization return is only
a restriction/control. No normal spatial density or curvature is claimed.
Source-only construction; root owns compiler checks and routine repairs.
-/
noncomputable section
open Filter Topology
open scoped BigOperators Matrix
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

namespace SixBirdsBH.Limits.WitnessReturn
attribute [local instance] Classical.propDecidable
open SixBirdsQGGR SixBirdsQGGR.Continuum
open SixBirdsBH.Singularity.Localization
open SixBirdsBH.Singularity.Completion.Model

def routeBitSign (s : Fin 2) : ℝ := if s=0 then 1 else -1

theorem raw_route_internal_sum (d : ℕ) (b : Bool) (s t : Fin 2) :
    (∑ c : Fin (cellCount d),rawRoute d b (c,s)*rawRoute d b (c,t)) =
      (cellCount d : ℝ)+analyticSign b*delta d*(routeBitSign s+routeBitSign t)+
        (delta d)^2*routeBitSign s*routeBitSign t := by
  have hterm (c : Fin (cellCount d)) :
      rawRoute d b (c,s)*rawRoute d b (c,t) =
        1+(if c=0 then analyticSign b*delta d*(routeBitSign s+routeBitSign t)+
          (delta d)^2*routeBitSign s*routeBitSign t else 0) := by
    by_cases hc : c=0
    · subst c
      cases b <;> fin_cases s <;> fin_cases t <;>
        simp [rawRoute,broad,needle,analyticSign,routeBitSign] <;> ring
    · have hv : c.val≠0 := fun h => hc (Fin.ext h)
      simp [rawRoute,broad,needle,hc,hv]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp
  ring

theorem normalized_route_internal_sum (d : ℕ) (b : Bool) (s t : Fin 2) :
    (∑ c : Fin (cellCount d),normalizedRoute d b (c,s)*normalizedRoute d b (c,t)) =
      ((cellCount d : ℝ)+analyticSign b*delta d*(routeBitSign s+routeBitSign t)+
        (delta d)^2*routeBitSign s*routeBitSign t)/routeNormSq d := by
  simp only [normalizedRoute,div_mul_div_comm,←pow_two,
    Real.sq_sqrt (route_norm_sq_pos d).le]
  rw [←Finset.sum_div,raw_route_internal_sum]

/-- Actual partial trace of the original finite source over the CELL factor. -/
def routeInternalDensity (j : ℕ) (b : Bool) : Density (Fin 2) :=
  ((routeDensity j b).reindex
    (Equiv.prodComm (Fin (cellCount (resolutionDepth j))) (Fin 2))).marginalRight

theorem routeInternalDensity_entry (j : ℕ) (b : Bool) (s t : Fin 2) :
    (routeInternalDensity j b).matrix s t =
      ((((cellCount (resolutionDepth j) : ℝ)+
        analyticSign b*delta (resolutionDepth j)*(routeBitSign s+routeBitSign t)+
        (delta (resolutionDepth j))^2*routeBitSign s*routeBitSign t)/
          routeNormSq (resolutionDepth j) : ℝ) : ℂ) := by
  change (∑ c : Fin (cellCount (resolutionDepth j)),
    (normalizedRoute (resolutionDepth j) b (c,s) : ℂ)*
      star (normalizedRoute (resolutionDepth j) b (c,t) : ℂ)) = _
  simp only [Complex.star_def,Complex.conj_ofReal,←Complex.ofReal_mul,
    ←Complex.ofReal_sum]
  exact congrArg (fun x : ℝ => (x : ℂ))
    (normalized_route_internal_sum (resolutionDepth j) b s t)

theorem padded_route_cell_coordinate (j : ℕ) (b : Bool)
    (c : Fin (cellCount (resolutionDepth j))) (s : Fin 2) :
    paddedRoute j b (2*c.val+s.val)=normalizedRoute (resolutionDepth j) b (c,s) := by
  simpa only [site_chart_value] using padded_route_chart j b (c,s)

/-- Exact return of the uniform internal protocol to the original partial
trace. The full original cell sum is retained, including off-diagonal B. -/
theorem cell_background_density_trace (j : ℕ) (b : Bool)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    cellBackgroundEval (cellCount (resolutionDepth j))
      (fun n => (paddedRoute j b n : ℂ)) B =
      Matrix.trace ((routeInternalDensity j b).matrix*B) := by
  have htrace : Matrix.trace ((routeInternalDensity j b).matrix*B) =
      ∑ s : Fin 2,∑ t : Fin 2,∑ c : Fin (cellCount (resolutionDepth j)),
        star (normalizedRoute (resolutionDepth j) b (c,s) : ℂ)*B s t*
          (normalizedRoute (resolutionDepth j) b (c,t) : ℂ) := by
    change (∑ s : Fin 2,∑ t : Fin 2,
      (∑ c : Fin (cellCount (resolutionDepth j)),
        (normalizedRoute (resolutionDepth j) b (c,s) : ℂ)*
          star (normalizedRoute (resolutionDepth j) b (c,t) : ℂ))*B t s) = _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    ring
  calc
    _ = ∑ c : Fin (cellCount (resolutionDepth j)),∑ s : Fin 2,∑ t : Fin 2,
        star (normalizedRoute (resolutionDepth j) b (c,s) : ℂ)*B s t*
          (normalizedRoute (resolutionDepth j) b (c,t) : ℂ) := by
      unfold cellBackgroundEval
      rw [←Fin.sum_univ_eq_sum_range
        (fun c => ∑ s : Fin 2,∑ t : Fin 2,
          star (paddedRoute j b (2*c+s.val) : ℂ)*B s t*
            (paddedRoute j b (2*c+t.val) : ℂ)) (cellCount (resolutionDepth j))]
      simp_rw [padded_route_cell_coordinate]
    _ = _ := by
      rw [htrace,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]

/-- All four internal reduced entries are derived from normalizedRoute.
This is a consequence of the partial trace, not its definition. -/
theorem cell_background_exact (j : ℕ) (b : Bool)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    cellBackgroundEval (cellCount (resolutionDepth j))
      (fun n => (paddedRoute j b n : ℂ)) B =
      cellLimitEval (B,0) +
        (((analyticSign b*delta (resolutionDepth j) : ℝ) : ℂ)*(B 0 0-B 1 1)-
          (((delta (resolutionDepth j))^2 : ℝ) : ℂ)*(B 0 1+B 1 0))/
            (((cellCount (resolutionDepth j) : ℝ)+
              (delta (resolutionDepth j))^2 : ℝ) : ℂ) := by
  have hD : (0 : ℝ)<(cellCount (resolutionDepth j) : ℝ)+
      (delta (resolutionDepth j))^2 := by
    have hk : (0 : ℝ)<cellCount (resolutionDepth j) := by
      exact_mod_cast cellCount_pos (resolutionDepth j)
    positivity
  have hDC : ((((cellCount (resolutionDepth j) : ℝ)+
      (delta (resolutionDepth j))^2 : ℝ) : ℂ))≠0 := by
    exact_mod_cast ne_of_gt hD
  have hN : (routeNormSq (resolutionDepth j) : ℂ)≠0 := by
    exact_mod_cast ne_of_gt (route_norm_sq_pos (resolutionDepth j))
  rw [cell_background_density_trace]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  simp_rw [routeInternalDensity_entry]
  norm_num [cellLimitEval,Fin.sum_univ_two,routeBitSign]
  unfold routeNormSq at hN ⊢
  push_cast at hDC hN ⊢
  field_simp [hDC,hN]
  <;> ring

def cellRouteFunctional (j : ℕ) (b : Bool) : CellObservable → ℂ :=
  cellFieldEval (cellCount (resolutionDepth j)) (fun n => (paddedRoute j b n : ℂ))

theorem cellRouteFunctional_valid (j : ℕ) (b : Bool) :
    ValidCellQuantumState (cellRouteFunctional j b) := actual_route_cell_state_valid j b

theorem cellRouteFunctional_split (j : ℕ) (b : Bool) (A : CellObservable) :
    cellRouteFunctional j b A =
      cellBackgroundEval (cellCount (resolutionDepth j))
        (fun n => (paddedRoute j b n : ℂ)) A.1 + routeFunctional j b (0,A.2) := by
  simp [cellRouteFunctional,cellFieldEval,routeFunctional,fieldEval,matrixEval]

def cellBackgroundConstant (B : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ s : Fin 2,∑ t : Fin 2,‖B s t‖

theorem cellBackground_rate (j : ℕ) (b : Bool) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖cellBackgroundEval (cellCount (resolutionDepth j))
        (fun n => (paddedRoute j b n : ℂ)) B-cellLimitEval (B,0)‖ ≤
      cellBackgroundConstant B*delta (resolutionDepth j) := by
  let d := delta (resolutionDepth j)
  let D : ℝ := (cellCount (resolutionDepth j) : ℝ)+d^2
  have hd0 : 0≤d := (delta_pos _).le
  have hk : (4 : ℝ)≤cellCount (resolutionDepth j) := by
    exact_mod_cast shifted_cell_count_lower j
  have hk0 : (0 : ℝ)<cellCount (resolutionDepth j) := by linarith
  have hd1 : d≤1 := by
    simpa only [d,delta,one_div] using (div_le_one hk0).mpr (by linarith :
      (1 : ℝ)≤cellCount (resolutionDepth j))
  have hdsq : d^2≤d := by nlinarith [mul_nonneg hd0 (sub_nonneg.mpr hd1)]
  have hD1 : 1≤D := by dsimp [D]; nlinarith [sq_nonneg d]
  have hD0 : 0<D := by linarith
  have hs : ‖((analyticSign b*d : ℝ) : ℂ)‖=d := by
    cases b <;> simp [analyticSign,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd0,d]
  have hs2 : ‖((d^2 : ℝ) : ℂ)‖=d^2 := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg d)]
  have hden : ‖(D : ℂ)‖=D := by
    simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD0]
  rw [cell_background_exact]
  simp only [add_sub_cancel_left,norm_div]
  change ‖((analyticSign b*d : ℝ) : ℂ)*(B 0 0-B 1 1)-
    ((d^2 : ℝ) : ℂ)*(B 0 1+B 1 0)‖/‖(D : ℂ)‖≤cellBackgroundConstant B*d
  rw [hden]
  calc
    _ ≤ (d*(‖B 0 0‖+‖B 1 1‖)+d^2*(‖B 0 1‖+‖B 1 0‖))/D := by
      apply div_le_div_of_nonneg_right _ hD0.le
      calc
        _ ≤ ‖((analyticSign b*d : ℝ) : ℂ)*(B 0 0-B 1 1)‖+
            ‖((d^2 : ℝ) : ℂ)*(B 0 1+B 1 0)‖ := norm_sub_le _ _
        _ = d*‖B 0 0-B 1 1‖+d^2*‖B 0 1+B 1 0‖ := by rw [norm_mul,norm_mul,hs,hs2]
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hd0)
          (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg d))
    _ ≤ d*(‖B 0 0‖+‖B 1 1‖)+d^2*(‖B 0 1‖+‖B 1 0‖) := by
      apply div_le_self
      · positivity
      · exact hD1
    _ ≤ _ := by
      unfold cellBackgroundConstant
      norm_num [Fin.sum_univ_two]
      nlinarith [mul_le_mul_of_nonneg_right hdsq
        (add_nonneg (norm_nonneg (B 0 1)) (norm_nonneg (B 1 0)))]

def cellTestConstant (A : CellObservable) : ℝ :=
  cellBackgroundConstant A.1+testConstant (0,A.2)

theorem cellRouteFunctional_rate (j : ℕ) (b : Bool) (A : CellObservable) :
    ‖cellRouteFunctional j b A-cellLimitEval A‖ ≤
      cellTestConstant A*delta (resolutionDepth j) := by
  rw [cellRouteFunctional_split]
  have hF := routeFunctional_rate j b (0,A.2)
  have hB := cellBackground_rate j b A.1
  have he : cellLimitEval (A.1,0)=cellLimitEval A := rfl
  have hz : limitEval (0,A.2)=0 := rfl
  rw [he] at hB
  rw [hz,sub_zero] at hF
  calc
    _ = ‖(cellBackgroundEval (cellCount (resolutionDepth j))
      (fun n => (paddedRoute j b n : ℂ)) A.1-cellLimitEval A)+
        routeFunctional j b (0,A.2)‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ cellBackgroundConstant A.1*delta (resolutionDepth j)+
        testConstant (0,A.2)*delta (resolutionDepth j) := add_le_add hB hF
    _ = _ := by unfold cellTestConstant; ring

theorem cellRouteFunctional_limit (b : Bool) (A : CellObservable) :
    Tendsto (fun j => cellRouteFunctional j b A) atTop (𝓝 (cellLimitEval A)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun j => norm_nonneg _) (fun j => cellRouteFunctional_rate j b A)
    (by simpa using route_delta_limit.const_mul (cellTestConstant A))

/-- Exact restriction to the earlier smaller algebra, not equality of algebras. -/
theorem cellRoute_scalar_restriction (j : ℕ) (b : Bool) (A : Observable) :
    cellRouteFunctional j b (scalarEmbed A)=routeFunctional j b A := by
  rw [cellRouteFunctional_split,cell_background_exact]
  simp [scalarEmbed,cellLimitEval,Fin.sum_univ_two,Matrix.smul_apply,Matrix.one_apply,
    routeFunctional,fieldEval]

theorem cellRoute_one (j : ℕ) (b : Bool) : cellRouteFunctional j b cellOne=1 := by
  rw [cellRouteFunctional_split,cell_background_exact]
  norm_num [cellOne,cellLimitEval,Fin.sum_univ_two,routeFunctional,fieldEval]

theorem cellRoute_pauli_X (j : ℕ) (b : Bool) :
    cellRouteFunctional j b cellPauliX =
      ((((cellCount (resolutionDepth j) : ℝ)-(delta (resolutionDepth j))^2)/
        ((cellCount (resolutionDepth j) : ℝ)+(delta (resolutionDepth j))^2) : ℝ) : ℂ) := by
  have hD : (((cellCount (resolutionDepth j) : ℝ)+
      (delta (resolutionDepth j))^2 : ℝ) : ℂ)≠0 := by
    have hk : (0 : ℝ)<cellCount (resolutionDepth j) := by
      exact_mod_cast cellCount_pos (resolutionDepth j)
    exact_mod_cast ne_of_gt (show (0 : ℝ)<(cellCount (resolutionDepth j) : ℝ)+
      (delta (resolutionDepth j))^2 by positivity)
  rw [cellRouteFunctional_split,cell_background_exact]
  norm_num [cellPauliX,cellLimitEval,Fin.sum_univ_two,routeFunctional,fieldEval]
  push_cast at hD ⊢
  field_simp [hD]
  <;> ring

theorem cellRoute_pauli_Y (j : ℕ) (b : Bool) : cellRouteFunctional j b cellPauliY=0 := by
  rw [cellRouteFunctional_split,cell_background_exact]
  norm_num [cellPauliY,cellLimitEval,Fin.sum_univ_two,routeFunctional,fieldEval]

theorem cellRoute_pauli_Z (j : ℕ) (b : Bool) :
    cellRouteFunctional j b cellPauliZ =
      (((2*analyticSign b*delta (resolutionDepth j))/
        ((cellCount (resolutionDepth j) : ℝ)+(delta (resolutionDepth j))^2) : ℝ) : ℂ) := by
  rw [cellRouteFunctional_split,cell_background_exact]
  norm_num [cellPauliZ,cellLimitEval,Fin.sum_univ_two,routeFunctional,fieldEval]
  push_cast
  ring

theorem cellRoute_pauli_limits (b : Bool) :
    Tendsto (fun j => cellRouteFunctional j b cellOne) atTop (𝓝 1) ∧
    Tendsto (fun j => cellRouteFunctional j b cellPauliX) atTop (𝓝 1) ∧
    Tendsto (fun j => cellRouteFunctional j b cellPauliY) atTop (𝓝 0) ∧
    Tendsto (fun j => cellRouteFunctional j b cellPauliZ) atTop (𝓝 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [cellLimitEval_one]
      using cellRouteFunctional_limit b cellOne
  · simpa only [cellLimitEval_X]
      using cellRouteFunctional_limit b cellPauliX
  · simpa only [cellLimitEval_Y]
      using cellRouteFunctional_limit b cellPauliY
  · simpa only [cellLimitEval_Z]
      using cellRouteFunctional_limit b cellPauliZ

abbrev CellCapacityData := (CellObservable → ℂ) × (ℝ × ℝ)

def cellObservedStage (b : Bool) (j : ℕ) : CellCapacityData :=
  (cellRouteFunctional j b,(routeCapacity j b,routeProbe j b))

def cellObservedLimit (b : Bool) : CellCapacityData := (cellLimitEval,(0,analyticSign b))

theorem cellObservedStage_limit (b : Bool) :
    Tendsto (cellObservedStage b) atTop (𝓝 (cellObservedLimit b)) := by
  have hq : Tendsto (fun j => cellRouteFunctional j b) atTop (𝓝 cellLimitEval) :=
    tendsto_pi_nhds.2 (fun A => cellRouteFunctional_limit b A)
  simpa only [cellObservedStage,cellObservedLimit] using
    hq.prodMk_nhds ((routeCapacity_limit b).prodMk_nhds (routeProbe_limit b))

def cellCapacityAccepted (_w : Bool) : Prop := ValidCellQuantumState cellLimitEval

theorem cellCapacityAccepted_all (w : Bool) : cellCapacityAccepted w := cellLimitEval_valid

def cellCapacityPayload (A : CellObservable) (w : Bool) : CompactWitness.FullPayload ℂ ℝ ℝ :=
  (cellLimitEval A,(0,analyticSign w))

def cellCapacityTarget (A : CellObservable) (x : CellCapacityData) :
    CompactWitness.FullPayload ℂ ℝ ℝ := (x.1 A,(x.2.1,x.2.2))

theorem cellCapacityAccepted_closed : IsClosed {w | cellCapacityAccepted w} := by
  have he : {w : Bool | cellCapacityAccepted w}=Set.univ := by
    ext w
    simp [cellCapacityAccepted,cellLimitEval_valid]
  rw [he]
  exact isClosed_univ

theorem cellCapacityPayload_continuous (A : CellObservable) :
    Continuous (cellCapacityPayload A) := continuous_of_discreteTopology

theorem cellCapacityTarget_continuous (A : CellObservable) :
    Continuous (cellCapacityTarget A) :=
  ((continuous_apply A).comp continuous_fst).prodMk
    (continuous_snd.fst.prodMk continuous_snd.snd)

def cellCapacityInterface : GenericCompactWitness.PayloadInterface
    CellCapacityData Bool CellObservable ℂ ℝ ℝ where
  accepted := cellCapacityAccepted
  payload := cellCapacityPayload
  target := cellCapacityTarget
  accepted_closed := cellCapacityAccepted_closed
  payload_continuous := cellCapacityPayload_continuous
  target_continuous := cellCapacityTarget_continuous

theorem cell_capacity_finite_coverage (b : Bool) (tests : Finset CellObservable) :
    ∀ᶠ j in atTop, ∃ w ∈ capacityPool,
      CompactWitness.Valid cellCapacityAccepted cellCapacityPayload cellCapacityTarget tests
        (cellObservedStage b j,witnessError j) w := by
  classical
  have hq : ∀ᶠ j in atTop, ∀ A∈tests,
      cellTestConstant A*delta (resolutionDepth j)≤witnessError j := by
    induction tests using Finset.induction_on with
    | empty => exact Eventually.of_forall (by simp)
    | @insert A tests hA ih =>
      filter_upwards [eventual_scaled_delta (cellTestConstant A),ih] with j hj hrest
      intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hB
      · exact hj
      · exact hrest B hB
  filter_upwards [hq,eventual_scaled_delta 4] with j hj hcap
  refine ⟨b,by simp [capacityPool],cellCapacityAccepted_all b,witnessError_nonneg j,?_⟩
  intro A hA
  change dist (cellLimitEval A) (cellRouteFunctional j b A)≤witnessError j ∧
    dist (0 : ℝ) (routeCapacity j b)≤witnessError j ∧
    dist (analyticSign b) (routeProbe j b)≤witnessError j
  refine ⟨?_,?_,?_⟩
  · rw [dist_comm,dist_eq_norm]
    exact (cellRouteFunctional_rate j b A).trans (hj A hA)
  · rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (routeCapacity_nonneg j b)]
    exact (routeCapacity_bound j b).trans hcap
  · rw [routeProbe_return]
    simpa using witnessError_nonneg j

/-- One fixed-pool witness across ALL enlarged original cell protocols,
per branch, with the unchanged actual capacity and analytic target. -/
theorem cell_full_capacity_payload_return (b : Bool) :
    ∃ w ∈ capacityPool, cellCapacityAccepted w ∧
      ∀ A,cellCapacityPayload A w=cellCapacityTarget A (cellObservedLimit b) := by
  have hcoverage : ∀ tests : Finset CellObservable,
      ∀ᶠ j in atTop, ∃ w,
        CompactWitness.Valid cellCapacityInterface.accepted cellCapacityInterface.payload
          cellCapacityInterface.target tests (cellObservedStage b j,witnessError j) w := by
    intro tests
    filter_upwards [cell_capacity_finite_coverage b tests] with j hj
    obtain ⟨w,_,hw⟩ := hj
    exact ⟨w,hw⟩
  obtain ⟨w,ha,hw⟩ := CompactWitness.compact_all_test_return
    cellCapacityInterface.accepted cellCapacityInterface.payload cellCapacityInterface.target
    cellCapacityInterface.accepted_closed cellCapacityInterface.payload_continuous
    cellCapacityInterface.target_continuous atTop (cellObservedStage b) (cellObservedLimit b)
    (cellObservedStage_limit b) witnessError witnessError_limit hcoverage
  exact ⟨w,by simp [capacityPool],ha,hw⟩

theorem cell_returned_witness_is_branch (b w : Bool)
    (h : ∀ A,cellCapacityPayload A w=cellCapacityTarget A (cellObservedLimit b)) : w=b := by
  have hs := congrArg (fun p : CompactWitness.FullPayload ℂ ℝ ℝ => p.2.2) (h (0,0))
  change analyticSign w=analyticSign b at hs
  cases b <;> cases w <;> norm_num [analyticSign] at hs
  all_goals rfl

theorem cell_no_parent_only_sign_return :
    ¬∃ f : ((CellObservable→ℂ) × ℝ) → ℝ,
      ∀ b : Bool,f ((cellObservedLimit b).1,(cellObservedLimit b).2.1)=analyticSign b := by
  rintro ⟨f,h⟩
  have hp := h true
  have hm := h false
  norm_num [cellObservedLimit,analyticSign] at hp hm
  linarith

#print axioms routeBitSign
#print axioms raw_route_internal_sum
#print axioms normalized_route_internal_sum
#print axioms routeInternalDensity
#print axioms routeInternalDensity_entry
#print axioms padded_route_cell_coordinate
#print axioms cell_background_density_trace
#print axioms cell_background_exact
#print axioms cellRouteFunctional
#print axioms cellRouteFunctional_valid
#print axioms cellRouteFunctional_split
#print axioms cellBackgroundConstant
#print axioms cellBackground_rate
#print axioms cellTestConstant
#print axioms cellRouteFunctional_rate
#print axioms cellRouteFunctional_limit
#print axioms cellRoute_scalar_restriction
#print axioms cellRoute_one
#print axioms cellRoute_pauli_X
#print axioms cellRoute_pauli_Y
#print axioms cellRoute_pauli_Z
#print axioms cellRoute_pauli_limits
#print axioms CellCapacityData
#print axioms cellObservedStage
#print axioms cellObservedLimit
#print axioms cellObservedStage_limit
#print axioms cellCapacityAccepted
#print axioms cellCapacityAccepted_all
#print axioms cellCapacityPayload
#print axioms cellCapacityTarget
#print axioms cellCapacityAccepted_closed
#print axioms cellCapacityPayload_continuous
#print axioms cellCapacityTarget_continuous
#print axioms cellCapacityInterface
#print axioms cell_capacity_finite_coverage
#print axioms cell_full_capacity_payload_return
#print axioms cell_returned_witness_is_branch
#print axioms cell_no_parent_only_sign_return
end SixBirdsBH.Limits.WitnessReturn
