import SixBirdsBH.Closure.Approximate.NativeLaw
import SixBirdsBH.Foundation.ClockLaw

/-! The actual sampled-once native source × catalog × clock law. The sharp
return uses an UNCAPPED sum of raw per-cut deficit probabilities, not a TV
hypothesis and not just the probability of a simultaneous bad-source event. -/
noncomputable section
open scoped BigOperators

namespace SixBirdsBH.Closure.Approximate.NativeSourceReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
  SixBirdsBH.Prediction.EntropyConditional SixBirdsBH.Limits.EarlyClassical
  SixBirdsBH.Limits.Hiddenness SixBirdsBH.Limits.NativeWordSource
  SixBirdsBH.Limits.NativeSaturationTime SixBirdsBH.Limits.NativeRoundedSaturation
open SixBirdsBH.Closure.Approximate.NativeLaw
open SixBirdsBH.Limits.Hiddenness.NativeBinReturn
open SixBirdsBH.Singularity.Crowding (TV)
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2400000

private def product {X Y : Type*} [Fintype X] [Fintype Y]
    (mu : FiniteLaw X) (nu : FiniteLaw Y) : FiniteLaw (X × Y) where
  mass h := mu.mass h.1 * nu.mass h.2
  nonneg h := mul_nonneg (mu.nonneg _) (nu.nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum,nu.total,mul_one]
    exact mu.total

private theorem product_event {X Y : Type*} [Fintype X] [Fintype Y]
    (mu : FiniteLaw X) (nu : FiniteLaw Y) (P : X × Y → Prop) :
    eventMass (product mu nu) P =
      ∑ x,mu.mass x * eventMass nu (fun y=>P (x,y)) := by
  unfold eventMass
  simp only [product,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> simp

private theorem product_first {X Y : Type*} [Fintype X] [Fintype Y]
    (mu : FiniteLaw X) (nu : FiniteLaw Y) (P : X→Prop) :
    eventMass (product mu nu) (fun h=>P h.1)=eventMass mu P := by
  rw [product_event]
  unfold eventMass
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : P x <;> simp [hx,nu.total]

private theorem product_second {X Y : Type*} [Fintype X] [Fintype Y]
    (mu : FiniteLaw X) (nu : FiniteLaw Y) (P : Y→Prop) :
    eventMass (product mu nu) (fun h=>P h.2)=eventMass nu P := by
  rw [product_event]
  change (∑ x,mu.mass x * eventMass nu P) = eventMass nu P
  rw [← Finset.sum_mul,mu.total,one_mul]

private theorem product_catalog_le {X C : Type*} [Fintype X] [Fintype C]
    (nu : FiniteLaw X) (kappa : FiniteLaw C) (P : X×C→Prop) :
    eventMass (product nu kappa) P ≤ ∑ l,eventMass nu (fun x=>P (x,l)) := by
  rw [product_event]
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  by_cases hp : P (x,l)
  · simp only [if_pos hp]
    nlinarith [nu.nonneg x,kappa.mass_le_one l]
  · simp [hp]

private theorem event_or_le {X : Type*} [Fintype X] (mu : FiniteLaw X)
    (P Q : X→Prop) :
    eventMass mu (fun x=>P x ∨ Q x) ≤ eventMass mu P+eventMass mu Q := by
  unfold eventMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  by_cases hp : P x <;> by_cases hq : Q x <;> simp [hp,hq,mu.nonneg x]

private theorem active_next_injective {K : ℕ} {c d : EvaporationClock K}
    (hc : c≠terminalClock K) (hd : d≠terminalClock K)
    (he : nextClock c=nextClock d) : c=d := by
  have hcv : c.val<K := by
    have hb:=c.isLt
    have hn : c.val≠K := fun h=>hc (Fin.ext h)
    omega
  have hdv : d.val<K := by
    have hb:=d.isLt
    have hn : d.val≠K := fun h=>hd (Fin.ext h)
    omega
  have hv:=congrArg Fin.val he
  rw [nextClock_emission c hcv,nextClock_emission d hdv] at hv
  apply Fin.ext
  omega

private theorem active_sum_le {K : ℕ} (F : EvaporationClock K→ℝ)
    (hF : ∀ c,0≤F c) :
    (∑ c,if c=terminalClock K then 0 else F (nextClock c))≤∑ u,F u := by
  let s : Finset (EvaporationClock K) := Finset.univ.filter (fun c=>c≠terminalClock K)
  have hi : Set.InjOn nextClock (s : Set (EvaporationClock K)) := by
    intro c hc d hd he
    change c∈s at hc
    change d∈s at hd
    dsimp [s] at hc hd
    exact active_next_injective (Finset.mem_filter.mp hc).2
      (Finset.mem_filter.mp hd).2 he
  calc
    _=∑ c∈s,F (nextClock c) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro c _
      by_cases hc : c=terminalClock K <;> simp [hc]
    _=∑ u∈s.image nextClock,F u := (Finset.sum_image hi).symm
    _≤∑ u,F u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun u _ _=>hF u)

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {n L : ℕ}
local instance : Nonempty (Physical Z) := ⟨.inl 0⟩
variable (order : Physical Z ≃ Fin (n+1))

/-- Actual independent catalog and clock sampling; the native word is sampled
ONCE. Its source law can be the nonuniform finite MM/native pushforward. -/
def classicalLaw (nu : FiniteLaw (History order L)) (kappa : FiniteLaw CCatalog)
    (lambda : FiniteLaw (EvaporationClock (n+1))) : FiniteLaw (ClassicalHost order L) :=
  product lambda (product nu kappa)
def quantumLaw (nu : FiniteLaw (History order L)) (kappa : FiniteLaw QCatalog)
    (lambda : FiniteLaw (EvaporationClock (n+1))) : FiniteLaw (QuantumHost order L) :=
  product lambda (product nu kappa)

theorem classical_mass (nu : FiniteLaw (History order L)) (kappa : FiniteLaw CCatalog)
    (lambda : FiniteLaw (EvaporationClock (n+1))) (h : ClassicalHost order L) :
    (classicalLaw order nu kappa lambda).mass h=
      lambda.mass h.1 * (nu.mass h.2.1*kappa.mass h.2.2) := rfl
theorem quantum_mass (nu : FiniteLaw (History order L)) (kappa : FiniteLaw QCatalog)
    (lambda : FiniteLaw (EvaporationClock (n+1))) (h : QuantumHost order L) :
    (quantumLaw order nu kappa lambda).mass h=
      lambda.mass h.1 * (nu.mass h.2.1*kappa.mass h.2.2) := rfl

theorem classical_clock_event (nu : FiniteLaw (History order L))
    (kappa : FiniteLaw CCatalog) (lambda : FiniteLaw (EvaporationClock (n+1)))
    (P : EvaporationClock (n+1)→Prop) :
    eventMass (classicalLaw order nu kappa lambda) (fun h=>P h.1)=eventMass lambda P :=
  product_first _ _ _
theorem quantum_clock_event (nu : FiniteLaw (History order L))
    (kappa : FiniteLaw QCatalog) (lambda : FiniteLaw (EvaporationClock (n+1)))
    (P : EvaporationClock (n+1)→Prop) :
    eventMass (quantumLaw order nu kappa lambda) (fun h=>P h.1)=eventMass lambda P :=
  product_first _ _ _

theorem classical_source_event (nu : FiniteLaw (History order L))
    (kappa : FiniteLaw CCatalog) (lambda : FiniteLaw (EvaporationClock (n+1)))
    (P : History order L→Prop) :
    eventMass (classicalLaw order nu kappa lambda) (fun h=>P h.2.1)=eventMass nu P := by
  change eventMass (product lambda (product nu kappa)) _=_
  rw [product_second lambda (product nu kappa) (fun h=>P h.1),product_first]
theorem quantum_source_event (nu : FiniteLaw (History order L))
    (kappa : FiniteLaw QCatalog) (lambda : FiniteLaw (EvaporationClock (n+1)))
    (P : History order L→Prop) :
    eventMass (quantumLaw order nu kappa lambda) (fun h=>P h.2.1)=eventMass nu P := by
  change eventMass (product lambda (product nu kappa)) _=_
  rw [product_second lambda (product nu kappa) (fun h=>P h.1),product_first]

/-- The weaker simultaneous-event estimate; this does NOT earn a further
clock-cardinality factor on the bad-source probability. -/
theorem classical_simultaneous_return (nu : FiniteLaw (History order L))
    (kappa : FiniteLaw CCatalog) (lambda : FiniteLaw (EvaporationClock (n+1)))
    (W : Finset (EvaporationClock (n+1))) :
    TV (classicalJoint order (classicalLaw order nu kappa lambda))
      (classicalCandidate order (classicalLaw order nu kappa lambda))≤
      eventMass lambda (fun c=>c∈shifted W)+
      eventMass nu (fun x=>¬ClassicalGood order W x) := by
  exact (classical_TV_window_return order (classicalLaw order nu kappa lambda) W).trans_eq
    (congrArg₂ (·+·)
      (classical_clock_event order nu kappa lambda (fun c=>c∈shifted W))
      (classical_source_event order nu kappa lambda (fun x=>¬ClassicalGood order W x)))
theorem quantum_simultaneous_return (nu : FiniteLaw (History order L))
    (kappa : FiniteLaw QCatalog) (lambda : FiniteLaw (EvaporationClock (n+1)))
    (W : Finset (EvaporationClock (n+1))) :
    TV (quantumJoint order (quantumLaw order nu kappa lambda))
      (quantumCandidate order (quantumLaw order nu kappa lambda))≤
      eventMass lambda (fun c=>c∈shifted W)+
      eventMass nu (fun x=>¬QuantumGood order W x) := by
  exact (quantum_TV_window_return order (quantumLaw order nu kappa lambda) W).trans_eq
    (congrArg₂ (·+·)
      (quantum_clock_event order nu kappa lambda (fun c=>c∈shifted W))
      (quantum_source_event order nu kappa lambda (fun x=>¬QuantumGood order W x)))

/-- Literal raw source deficits, retaining the classical/quantum distinction. -/
def ClassicalBad (x : History order L) (u : EvaporationClock (n+1)) (l : CCatalog) : Prop :=
  ¬ ((tropicalCeiling (n+1) 0 u.val : ℝ)-
    nativeEntropy order x (classicalScheduleInitial (Z:=Z) l.1 l.2).marginalRight u.val<1/4)
def QuantumBad (x : History order L) (u : EvaporationClock (n+1)) (f : QCatalog) : Prop :=
  ¬ ((tropicalCeiling (n+1) 1 u.val : ℝ)-
    nativeEntropy order x (quantumScheduleInitial (D:=Fin 1) (Z:=Z) f).marginalRight u.val<1/4)

def classicalDeficitSum (nu : FiniteLaw (History order L))
    (W : Finset (EvaporationClock (n+1))) : ℝ :=
  ∑ u,if u∈W then 0 else ∑ l,eventMass nu (fun x=>ClassicalBad order x u l)
def quantumDeficitSum (nu : FiniteLaw (History order L))
    (W : Finset (EvaporationClock (n+1))) : ℝ :=
  ∑ u,if u∈W then 0 else ∑ f,eventMass nu (fun x=>QuantumBad order x u f)

private theorem local_classical_match (x : History order L)
    (c : EvaporationClock (n+1)) (l : CCatalog)
    (hg : ¬ClassicalBad order x (nextClock c) l) :
    classicalObservation order (scheduleMicroNext (c,x,l))=
      islandNext 0 (classicalObservation order (c,x,l)) := by
  by_cases hc : c=terminalClock (n+1)
  · subst c
    exact classical_terminal_match order (x,l)
  · have ht : c.val<n+1 := by
      have hb:=c.isLt
      have hn : c.val≠n+1 := fun he=>hc (Fin.ext he)
      omega
    change (nextClock c,classicalIndex order x (nextClock c) l)=
      islandNext 0 (c,classicalIndex order x c l)
    simp only [islandNext,if_neg hc,island_target_emission _ _ c ht]
    rw [classical_quarter_bin order x (nextClock c) l
      (not_not.mp (show ¬¬_ from hg))]
private theorem local_quantum_match (x : History order L)
    (c : EvaporationClock (n+1)) (f : QCatalog)
    (hg : ¬QuantumBad order x (nextClock c) f) :
    quantumObservation order (scheduleMicroNext (c,x,f))=
      islandNext 1 (quantumObservation order (c,x,f)) := by
  by_cases hc : c=terminalClock (n+1)
  · subst c
    exact quantum_terminal_match order (x,f)
  · have ht : c.val<n+1 := by
      have hb:=c.isLt
      have hn : c.val≠n+1 := fun he=>hc (Fin.ext he)
      omega
    change (nextClock c,quantumIndex order x (nextClock c) f)=
      islandNext 1 (c,quantumIndex order x c f)
    simp only [islandNext,if_neg hc,island_target_emission _ _ c ht]
    rw [quantum_quarter_bin order x (nextClock c) f
      (not_not.mp (show ¬¬_ from hg))]

/- This finite sum calculation is private. Its public instantiations below
use the actual NativeRows entropy, original sources, and actual mismatch. -/
private theorem raw_product_bound {X C : Type*} [Fintype X] [Fintype C] {K : ℕ}
    (nu : FiniteLaw X) (kappa : FiniteLaw C) (lambda : FiniteLaw (EvaporationClock K))
    (W : Finset (EvaporationClock K)) (bad : X→EvaporationClock K→C→Prop)
    (M : EvaporationClock K × (X×C)→Prop) (wmax : ℝ) (hw0 : 0≤wmax)
    (hweight : ∀ c,lambda.mass c≤wmax)
    (hincl : ∀ h,M h→nextClock h.1∈W ∨
      (h.1≠terminalClock K ∧ nextClock h.1∉W ∧ bad h.2.1 (nextClock h.1) h.2.2)) :
    eventMass (product lambda (product nu kappa)) M ≤
      eventMass lambda (fun c=>nextClock c∈W)+
      wmax*(∑ u,if u∈W then 0 else ∑ l,eventMass nu (fun x=>bad x u l)) := by
  let R : EvaporationClock K × (X×C)→Prop := fun h=>
    h.1≠terminalClock K ∧ nextClock h.1∉W ∧ bad h.2.1 (nextClock h.1) h.2.2
  let F : EvaporationClock K→ℝ := fun u=>
    if u∈W then 0 else ∑ l,eventMass nu (fun x=>bad x u l)
  have hF : ∀ u,0≤F u := by
    intro u
    dsimp [F]
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg (fun l _=>eventMass_nonneg _ _)
  have hR : eventMass (product lambda (product nu kappa)) R ≤
      wmax*∑ u,F u := by
    rw [product_event]
    calc
      _≤∑ c,lambda.mass c*(if c=terminalClock K then 0 else F (nextClock c)) := by
        apply Finset.sum_le_sum
        intro c _
        apply mul_le_mul_of_nonneg_left _ (lambda.nonneg c)
        by_cases hc : c=terminalClock K
        · simp [R,hc,eventMass]
        · by_cases hw : nextClock c∈W
          · simp [R,hc,hw,F,eventMass]
          · simpa [R,hc,hw,F] using
              product_catalog_le nu kappa (fun xl=>bad xl.1 (nextClock c) xl.2)
      _≤∑ c,wmax*(if c=terminalClock K then 0 else F (nextClock c)) := by
        apply Finset.sum_le_sum
        intro c _
        apply mul_le_mul_of_nonneg_right (hweight c)
        split_ifs
        · exact le_rfl
        · exact hF _
      _=wmax*∑ c,if c=terminalClock K then 0 else F (nextClock c) :=
        (Finset.mul_sum _ _ _).symm
      _≤wmax*∑ u,F u := mul_le_mul_of_nonneg_left (active_sum_le F hF) hw0
  calc
    _≤eventMass (product lambda (product nu kappa))
        (fun h=>nextClock h.1∈W ∨ R h) := eventMass_mono _ _ _ hincl
    _≤eventMass (product lambda (product nu kappa)) (fun h=>nextClock h.1∈W)+
        eventMass (product lambda (product nu kappa)) R := event_or_le _ _ _
    _≤_ := by
      rw [product_first lambda (product nu kappa) (fun c=>nextClock c∈W)]
      exact add_le_add (le_refl _) hR

/-- Sharp arbitrary-clock return: the factor wmax multiplies the UNCAPPED
per-cut/input sum, not the probability of the union of these failures. -/
theorem classical_raw_return (nu : FiniteLaw (History order L))
    (kappa : FiniteLaw CCatalog) (lambda : FiniteLaw (EvaporationClock (n+1)))
    (W : Finset (EvaporationClock (n+1))) (wmax : ℝ) (hw0 : 0≤wmax)
    (hweight : ∀ c,lambda.mass c≤wmax) :
    TV (classicalJoint order (classicalLaw order nu kappa lambda))
      (classicalCandidate order (classicalLaw order nu kappa lambda))≤
      eventMass lambda (fun c=>c∈shifted W)+wmax*classicalDeficitSum order nu W := by
  rw [← classical_weighted_eq_jointTV,classical_weighted_eq_mismatch]
  have hi : ∀ h : ClassicalHost order L,
      classicalObservation order (scheduleMicroNext h)≠islandNext 0 (classicalObservation order h)→
      nextClock h.1∈W ∨ (h.1≠terminalClock (n+1) ∧ nextClock h.1∉W ∧
        ClassicalBad order h.2.1 (nextClock h.1) h.2.2) := by
    rintro ⟨c,x,l⟩ hm
    by_cases hw : nextClock c∈W
    · exact Or.inl hw
    · refine Or.inr ⟨?_,hw,?_⟩
      · intro hc
        change c=terminalClock (n+1) at hc
        subst c
        exact hm (classical_terminal_match order (x,l))
      · by_contra hg
        exact hm (local_classical_match order x c l hg)
  simpa only [classicalLaw,classicalDeficitSum,shifted,Finset.mem_filter,Finset.mem_univ,
    true_and] using raw_product_bound nu kappa lambda W (ClassicalBad order) _ wmax hw0 hweight hi

theorem quantum_raw_return (nu : FiniteLaw (History order L))
    (kappa : FiniteLaw QCatalog) (lambda : FiniteLaw (EvaporationClock (n+1)))
    (W : Finset (EvaporationClock (n+1))) (wmax : ℝ) (hw0 : 0≤wmax)
    (hweight : ∀ c,lambda.mass c≤wmax) :
    TV (quantumJoint order (quantumLaw order nu kappa lambda))
      (quantumCandidate order (quantumLaw order nu kappa lambda))≤
      eventMass lambda (fun c=>c∈shifted W)+wmax*quantumDeficitSum order nu W := by
  rw [← quantum_weighted_eq_jointTV,quantum_weighted_eq_mismatch]
  have hi : ∀ h : QuantumHost order L,
      quantumObservation order (scheduleMicroNext h)≠islandNext 1 (quantumObservation order h)→
      nextClock h.1∈W ∨ (h.1≠terminalClock (n+1) ∧ nextClock h.1∉W ∧
        QuantumBad order h.2.1 (nextClock h.1) h.2.2) := by
    rintro ⟨c,x,f⟩ hm
    by_cases hw : nextClock c∈W
    · exact Or.inl hw
    · refine Or.inr ⟨?_,hw,?_⟩
      · intro hc
        change c=terminalClock (n+1) at hc
        subst c
        exact hm (quantum_terminal_match order (x,f))
      · by_contra hg
        exact hm (local_quantum_match order x c f hg)
  simpa only [quantumLaw,quantumDeficitSum,shifted,Finset.mem_filter,Finset.mem_univ,
    true_and] using raw_product_bound nu kappa lambda W (QuantumBad order) _ wmax hw0 hweight hi

/-- No stationarity, fresh history, or fresh source draw occurs during the
two-time comparison. These are the actual weighted conditional-TV bounds. -/
theorem classical_weighted_raw_return (nu : FiniteLaw (History order L))
    (kappa : FiniteLaw CCatalog) (lambda : FiniteLaw (EvaporationClock (n+1)))
    (W : Finset (EvaporationClock (n+1))) (wmax : ℝ) (hw0 : 0≤wmax)
    (hweight : ∀ c,lambda.mass c≤wmax) :
    classicalWeightedTV order (classicalLaw order nu kappa lambda)≤
      eventMass lambda (fun c=>c∈shifted W)+wmax*classicalDeficitSum order nu W := by
  rw [classical_weighted_eq_jointTV]
  exact classical_raw_return order nu kappa lambda W wmax hw0 hweight
theorem quantum_weighted_raw_return (nu : FiniteLaw (History order L))
    (kappa : FiniteLaw QCatalog) (lambda : FiniteLaw (EvaporationClock (n+1)))
    (W : Finset (EvaporationClock (n+1))) (wmax : ℝ) (hw0 : 0≤wmax)
    (hweight : ∀ c,lambda.mass c≤wmax) :
    quantumWeightedTV order (quantumLaw order nu kappa lambda)≤
      eventMass lambda (fun c=>c∈shifted W)+wmax*quantumDeficitSum order nu W := by
  rw [quantum_weighted_eq_jointTV]
  exact quantum_raw_return order nu kappa lambda W wmax hw0 hweight

theorem shifted_card_le (W : Finset (EvaporationClock (n+1)))
    (hterminal : terminalClock (n+1)∉W) : (shifted W).card≤W.card := by
  have hi : Set.InjOn nextClock ((shifted W : Finset _) : Set (EvaporationClock (n+1))) := by
    intro c hc d hd he
    change c∈shifted W at hc
    change d∈shifted W at hd
    apply active_next_injective _ _ he
    · intro ht
      apply hterminal
      have hw:nextClock c∈W := by simpa only [shifted,Finset.mem_filter,Finset.mem_univ,true_and] using hc
      simpa [ht,nextClock_terminal] using hw
    · intro ht
      apply hterminal
      have hw:nextClock d∈W := by simpa only [shifted,Finset.mem_filter,Finset.mem_univ,true_and] using hd
      simpa [ht,nextClock_terminal] using hw
  calc
    (shifted W).card=((shifted W).image nextClock).card := (Finset.card_image_iff.mpr hi).symm
    _≤W.card := Finset.card_le_card (by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨c,hc,rfl⟩
      simpa only [shifted,Finset.mem_filter,Finset.mem_univ,true_and] using hc)

theorem uniform_clock_event (S : Finset (EvaporationClock (n+1))) :
    eventMass (FiniteLaw.uniform (EvaporationClock (n+1))) (fun c=>c∈S)=
      (S.card : ℝ)/(n+2) := by
  unfold eventMass
  simp only [FiniteLaw.uniform,EvaporationClock,Fintype.card_fin]
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv,show n+1+1=n+2 by omega,Nat.cast_add]

theorem classical_uniform_return (nu : FiniteLaw (History order L))
    (kappa : FiniteLaw CCatalog) (W : Finset (EvaporationClock (n+1)))
    (hterminal : terminalClock (n+1)∉W) :
    TV (classicalJoint order (classicalLaw order nu kappa (FiniteLaw.uniform _)))
      (classicalCandidate order (classicalLaw order nu kappa (FiniteLaw.uniform _)))≤
      ((W.card : ℝ)+classicalDeficitSum order nu W)/(n+2) := by
  have hp : 0<(n+2 : ℝ) := by positivity
  have h:=classical_raw_return order nu kappa (FiniteLaw.uniform _) W ((n+2 : ℝ)⁻¹)
    (le_of_lt (inv_pos.mpr hp))
    (fun c=>by simp [FiniteLaw.uniform,EvaporationClock,show n+1+1=n+2 by omega,Nat.cast_add])
  rw [uniform_clock_event] at h
  calc
    _≤((shifted W).card : ℝ)/(n+2)+(n+2 : ℝ)⁻¹*classicalDeficitSum order nu W := h
    _≤((W.card : ℝ)+classicalDeficitSum order nu W)/(n+2) := by
      rw [add_div]
      apply add_le_add
      · exact div_le_div_of_nonneg_right (by exact_mod_cast shifted_card_le W hterminal) hp.le
      · exact le_of_eq (by ring)

theorem quantum_uniform_return (nu : FiniteLaw (History order L))
    (kappa : FiniteLaw QCatalog) (W : Finset (EvaporationClock (n+1)))
    (hterminal : terminalClock (n+1)∉W) :
    TV (quantumJoint order (quantumLaw order nu kappa (FiniteLaw.uniform _)))
      (quantumCandidate order (quantumLaw order nu kappa (FiniteLaw.uniform _)))≤
      ((W.card : ℝ)+quantumDeficitSum order nu W)/(n+2) := by
  have hp : 0<(n+2 : ℝ) := by positivity
  have h:=quantum_raw_return order nu kappa (FiniteLaw.uniform _) W ((n+2 : ℝ)⁻¹)
    (le_of_lt (inv_pos.mpr hp))
    (fun c=>by simp [FiniteLaw.uniform,EvaporationClock,show n+1+1=n+2 by omega,Nat.cast_add])
  rw [uniform_clock_event] at h
  calc
    _≤((shifted W).card : ℝ)/(n+2)+(n+2 : ℝ)⁻¹*quantumDeficitSum order nu W := h
    _≤((W.card : ℝ)+quantumDeficitSum order nu W)/(n+2) := by
      rw [add_div]
      apply add_le_add
      · exact div_le_div_of_nonneg_right (by exact_mod_cast shifted_card_le W hterminal) hp.le
      · exact le_of_eq (by ring)

#print axioms classical_mass
#print axioms quantum_mass
#print axioms classical_clock_event
#print axioms quantum_clock_event
#print axioms classical_source_event
#print axioms quantum_source_event
#print axioms classical_simultaneous_return
#print axioms quantum_simultaneous_return
#print axioms classical_raw_return
#print axioms quantum_raw_return
#print axioms classical_weighted_raw_return
#print axioms quantum_weighted_raw_return
#print axioms shifted_card_le
#print axioms uniform_clock_event
#print axioms classical_uniform_return
#print axioms quantum_uniform_return

end SixBirdsBH.Closure.Approximate.NativeSourceReturn
