import SixBirdsBH.Prediction.EntropyConditional.Island
import SixBirdsBH.Limits.UniformPurity.Geometric

/-! UNCHECKED. Actual retained original source × independent uniform EMITTING
clock. The same schedule is used for current and next entropy readouts. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Limits.AveragedIsland
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Limits.UniformPurity SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Prediction.EntropyConditional

variable {X : Type*} [Fintype X]

def clockUniform (N : ℕ) (hN:0<N) : FiniteLaw (Fin N) := by
  letI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  exact FiniteLaw.uniform _

def clockProduct (μ : FiniteLaw X) (N : ℕ) (hN:0<N) : FiniteLaw (X×Fin N) where
  mass h := μ.mass h.1/N
  nonneg h := div_nonneg (μ.nonneg _) (Nat.cast_nonneg _)
  total := by
    have hn:(N : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hN
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have he (x : X) : (N : ℝ)*(μ.mass x/N)=μ.mass x := by field_simp
    simp_rw [he]
    exact μ.total

theorem clock_product_independent (μ : FiniteLaw X) (N : ℕ) (hN:0<N) (x : X) (t : Fin N) :
    (clockProduct μ N hN).mass (x,t)=μ.mass x*(clockUniform N hN).mass t := by
  simp only [clockProduct,clockUniform,FiniteLaw.uniform,Fintype.card_fin,div_eq_mul_inv]

theorem clock_product_source_marginal (μ : FiniteLaw X) (N : ℕ) (hN:0<N) [DecidableEq X] :
    (clockProduct μ N hN).push Prod.fst=μ := by
  apply FiniteLaw.ext
  intro x
  have hn:(N : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hN
  change (∑h : X×Fin N,if h.1=x then μ.mass h.1/N else 0)=μ.mass x
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem clock_product_clock_marginal (μ : FiniteLaw X) (N : ℕ) (hN:0<N) :
    (clockProduct μ N hN).push Prod.snd=clockUniform N hN := by
  apply FiniteLaw.ext
  intro t
  change (∑h : X×Fin N,if h.2=t then μ.mass h.1/N else 0)=(Fintype.card (Fin N) : ℝ)⁻¹
  rw [Fintype.card_fin,Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [←Finset.sum_div,μ.total]
  exact one_div _

theorem clock_product_fubini (μ : FiniteLaw X) (N : ℕ) (hN:0<N) (g : X×Fin N→ℝ) :
    (∑h,(clockProduct μ N hN).mass h*g h)=
      (1/(N : ℝ))*(∑t : Fin N,∑x : X,μ.mass x*g (x,t)) := by
  change (∑h : X×Fin N,(μ.mass h.1/N)*g h)=_
  rw [Fintype.sum_prod_type,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem clock_product_event (μ : FiniteLaw X) (N : ℕ) (hN:0<N) (E : X×Fin N→Prop) :
    eventMass (clockProduct μ N hN) E=
      (1/(N : ℝ))*(∑t : Fin N,eventMass μ (fun x=>E (x,t))) := by
  have h:=clock_product_fubini μ N hN (fun h=>if E h then 1 else 0)
  simpa only [eventMass,mul_ite,mul_one,mul_zero] using h

def emittingClock {N : ℕ} (t : Fin N) : EvaporationClock N := ⟨t.val,by have := t.isLt;omega⟩

theorem emitting_clock_active {N : ℕ} (t : Fin N) : (emittingClock t).val<N := t.isLt

theorem emitting_next_sum (N q : ℕ) :
    (∑t : Fin N,errorLevel N q (nextClock (emittingClock t)))≤5/3 := by
  have hnext (t : Fin N) : (nextClock (emittingClock t)).val=t.val+1 := nextClock_emission _ t.isLt
  simp only [errorLevel,hnext]
  have hfin : (∑t : Fin N,(1/2 : ℝ)^Nat.dist (2*(t.val+1)) (N+q))=
      ∑u∈Finset.range N,(1/2 : ℝ)^Nat.dist (2*(u+1)) (N+q) := by
    apply Finset.sum_bij (fun t _=>t.val)
    · intro t _;exact Finset.mem_range.mpr t.isLt
    · intro t _ s _ he;exact Fin.ext he
    · intro u hu;exact ⟨⟨u,Finset.mem_range.mp hu⟩,Finset.mem_univ _,rfl⟩
    · intro t _;rfl
  rw [hfin]
  have h:=dyadic_window_le_five_thirds (N+q) (N+1)
  unfold dyadicWindow at h
  rw [Finset.sum_range_succ'] at h
  have h0:0≤(1/2 : ℝ)^Nat.dist (2*0) (N+q) := by positivity
  linarith

variable {P E : Type*} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  {n : ℕ} {order : P≃Fin (n+1)}

abbrev OriginalHost (order : P≃Fin (n+1)) :=
  (PhysicalNormalizerChannel P×SuffixChannels order)×Fin (n+1)

def averagedLaw : FiniteLaw (OriginalHost order) := clockProduct (scheduleLaw (order:=order)) (n+1) (by omega)

def averagedCurrent (ρ : Density (Basis P×Basis E)) (h : OriginalHost order) : GridState (n+1) :=
  (emittingClock h.2,originalReadout ρ (emittingClock h.2) h.1)

def averagedNextValue (ρ : Density (Basis P×Basis E)) (h : OriginalHost order) : GridState (n+1) :=
  (nextClock (emittingClock h.2),originalReadout ρ (nextClock (emittingClock h.2)) h.1)

def averagedFuture (ρ : Density (Basis P×Basis E)) (h : OriginalHost order) : FiniteLaw (GridState (n+1)) :=
  FiniteLaw.point (averagedNextValue ρ h)

def averagedMismatch (ρ : Density (Basis P×Basis E)) (refSize : ℕ) : ℝ :=
  eventMass (averagedLaw (order:=order)) (fun h=>
    (averagedNextValue ρ h).2≠tropicalIndex (n+1) refSize (nextClock (emittingClock h.2)))

theorem averaged_current_active (ρ : Density (Basis P×Basis E)) (h : OriginalHost order) :
    (averagedCurrent ρ h).1≠terminalClock (n+1) := by
  intro he
  have hh:=congrArg Fin.val he
  change h.2.val=n+1 at hh
  have := h.2.isLt
  omega

theorem averaged_future_clock (ρ : Density (Basis P×Basis E)) (h : OriginalHost order)
    (z : GridState (n+1)) (hz:(averagedFuture ρ h).mass z≠0) :
    z.1=nextClock (averagedCurrent ρ h).1 := by
  have he:z=averagedNextValue ρ h := by
    by_contra hn
    exact hz (by simp [averagedFuture,FiniteLaw.point,hn])
  rw [he]
  rfl

theorem averaged_source_mismatch (ρ : Density (Basis P×Basis E)) (hρ:HasPureKet ρ)
    (hprep:HasCliffordPreparation (ρ.reindex (sumBasisEquiv P E).symm))
    (hq:Fintype.card E≤n+1) (hp:purity ρ.marginalRight=((2 : ℝ)^Fintype.card E)⁻¹) :
    averagedMismatch (order:=order) ρ (Fintype.card E)≤5/(3*(n+1 : ℕ)) := by
  unfold averagedMismatch averagedLaw
  rw [clock_product_event]
  have hpoint (t : Fin (n+1)) : eventMass (scheduleLaw (order:=order)) (fun x=>
      (averagedNextValue ρ (x,t)).2≠tropicalIndex (n+1) (Fintype.card E) (nextClock (emittingClock t)))≤
      errorLevel (n+1) (Fintype.card E) (nextClock (emittingClock t)) :=
    by
      simpa only [averagedNextValue,originalReadout,errorLevel] using
        (original_mismatch_probability (order1:=order) ρ hρ hprep hq hp (nextClock (emittingClock t)))
  have hle := Finset.sum_le_sum (s:=Finset.univ) (fun (t : Fin (n+1)) _=>hpoint t)
  have hscaled := mul_le_mul_of_nonneg_left (hle.trans (emitting_next_sum (n+1) (Fintype.card E)))
    (show (0 : ℝ)≤1/(n+1 : ℕ) by positivity)
  convert hscaled using 1 <;> push_cast <;> field_simp <;> ring

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {physicalOrder : ClassicalWires D F Z≃Fin (n+1)}

theorem averaged_classical_mismatch (d : D→Bool) (f : F→Bool) :
    averagedMismatch (order:=physicalOrder) (classicalScheduleInitial (Z:=Z) d f) 0≤5/(3*(n+1 : ℕ)) := by
  have h:=averaged_source_mismatch (order:=physicalOrder)
    (classicalScheduleInitial (Z:=Z) d f) (classicalScheduleInitial_pure d f)
    (classical_initial_prepared d f) (by simp)
    (by simpa using classical_original_physical_purity (Z:=Z) d f)
  simpa only [Fintype.card_fin] using h

theorem averaged_quantum_mismatch (f : F→Bool) :
    averagedMismatch (order:=physicalOrder) (quantumScheduleInitial (D:=D) (Z:=Z) f) (Fintype.card D)≤5/(3*(n+1 : ℕ)) := by
  have hcard:Fintype.card D≤n+1 := by
    have h:Fintype.card (ClassicalWires D F Z)=n+1 := by simpa using Fintype.card_congr physicalOrder
    simp only [ClassicalWires,Fintype.card_sum] at h
    omega
  exact averaged_source_mismatch (order:=physicalOrder)
    (quantumScheduleInitial (D:=D) (Z:=Z) f) (quantumScheduleInitial_pure f)
    (quantum_initial_prepared f) hcard
    (by simpa using quantum_original_physical_purity (D:=D) (Z:=Z) f)

#print axioms clock_product_independent
#print axioms clock_product_source_marginal
#print axioms clock_product_clock_marginal
#print axioms clock_product_fubini
#print axioms clock_product_event
#print axioms emitting_next_sum
#print axioms averaged_current_active
#print axioms averaged_future_clock
#print axioms averaged_source_mismatch
#print axioms averaged_classical_mismatch
#print axioms averaged_quantum_mismatch
end SixBirdsBH.Limits.AveragedIsland
