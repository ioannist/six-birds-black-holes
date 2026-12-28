import SixBirdsBH.Closure.Translation.EntropyLaw

/-! Exact supported-law endpoint for the ORIGINAL schedule observation.
Gamma below is a declared exact statistical source premise. Neither an
approximate design bound nor a gravitational entanglement-wedge claim is
silently promoted to it. Uniqueness concerns predictive rows on positive
current support, not null rows, source states, or microscopic unitaries. -/
noncomputable section
open scoped BigOperators ENNReal

namespace SixBirdsBH.Closure.Exact.Law
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
  SixBirdsBH.Information SixBirdsBH.Closure.Translation
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1600000

variable {P E H : Type} [Fintype P] [DecidableEq P] [Fintype E] [DecidableEq E]
  [Fintype H] [DecidableEq H] {n : ℕ} {order : P ≃ Fin n}
  (S : LegalSchedule order) (rho : H → Density (Basis P × Basis E))

/-- The named exact statistical source premise, on the actual current
support. It is the statistical content being requested from Gamma_wedge,
not a proof of gravitational WCE or a consequence of approximate Gamma_2. -/
def Gamma (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ) : Prop :=
  ∀ y,0<(mu.push (EntropyLaw.observation S rho)).mass y →
    EntropyLaw.trueRows S rho mu y=islandKernel m y

/-- Actual predictive KL for the original observation and SAME microscopic
history at its next clock. No fitted target trajectory defines this loss. -/
def loss (mu : FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → FiniteLaw (GridState n)) : ℝ≥0∞ :=
  predictiveLoss mu (EntropyLaw.observation S rho)
    (fun h=>FiniteLaw.point (EntropyLaw.observation S rho (scheduleMicroNext h))) candidate

theorem gamma_iff_lawError_zero (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ) :
    Gamma S rho mu m ↔ EntropyLaw.lawError S rho mu (islandKernel m)=0 :=
  (EntropyLaw.law_zero_iff S rho mu (islandKernel m)).symm

/-- A supported deterministic macro row forces EACH positive-mass original
microhistory to follow it, not merely an ensemble-averaged successor. -/
theorem gamma_iff_supported_successor (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ) :
    Gamma S rho mu m ↔ ∀ h,0 < mu.mass h →
      EntropyLaw.observation S rho (scheduleMicroNext h)=
        islandNext m (EntropyLaw.observation S rho h) := by
  rw [gamma_iff_lawError_zero]
  exact EntropyLaw.island_zero_iff S rho mu m

theorem supported_successor (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ)
    (hGamma : Gamma S rho mu m) (h : EvaporationClock n × H) (hh : 0 < mu.mass h) :
    EntropyLaw.observation S rho (scheduleMicroNext h)=
      islandNext m (EntropyLaw.observation S rho h) :=
  (gamma_iff_supported_successor S rho mu m).mp hGamma h hh

theorem hiddenness_zero (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ)
    (hGamma : Gamma S rho mu m) : EntropyLaw.hiddenness S rho mu=0 := by
  apply (EntropyLaw.hiddenness_zero_iff S rho mu).mpr
  intro h j hh hj he
  calc
    EntropyLaw.observation S rho (scheduleMicroNext h)=
        islandNext m (EntropyLaw.observation S rho h) := supported_successor S rho mu m hGamma h hh
    _=islandNext m (EntropyLaw.observation S rho j) := congrArg (islandNext m) he
    _=EntropyLaw.observation S rho (scheduleMicroNext j) :=
      (supported_successor S rho mu m hGamma j hj).symm

theorem lawError_zero (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ)
    (hGamma : Gamma S rho mu m) :
    EntropyLaw.lawError S rho mu (islandKernel m)=0 :=
  (gamma_iff_lawError_zero S rho mu m).mp hGamma

theorem loss_decomposition (mu : FiniteLaw (EvaporationClock n × H))
    (candidate : GridState n → FiniteLaw (GridState n)) :
    loss S rho mu candidate=EntropyLaw.hiddenness S rho mu+
      EntropyLaw.lawError S rho mu candidate :=
  markov_kl_decomposition mu (EntropyLaw.observation S rho)
    (fun h=>FiniteLaw.point (EntropyLaw.observation S rho (scheduleMicroNext h))) candidate

/-- In this exact regime predictive and conditional/misspecification losses
coincide; the intrinsic hiddenness term has been derived to vanish. -/
theorem loss_eq_lawError (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ)
    (hGamma : Gamma S rho mu m) (candidate : GridState n → FiniteLaw (GridState n)) :
    loss S rho mu candidate=EntropyLaw.lawError S rho mu candidate := by
  rw [loss_decomposition,hiddenness_zero S rho mu m hGamma,zero_add]

theorem island_loss_zero (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ)
    (hGamma : Gamma S rho mu m) : loss S rho mu (islandKernel m)=0 := by
  rw [loss_eq_lawError S rho mu m hGamma,lawError_zero S rho mu m hGamma]

/-- Conditional-law equality is necessary and sufficient only on positive
current support. The direction of equality is candidate = island. -/
theorem lawError_zero_iff_supported (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ)
    (hGamma : Gamma S rho mu m) (candidate : GridState n → FiniteLaw (GridState n)) :
    EntropyLaw.lawError S rho mu candidate=0 ↔
      ∀ y,0<(mu.push (EntropyLaw.observation S rho)).mass y →
        candidate y=islandKernel m y := by
  rw [EntropyLaw.law_zero_iff]
  constructor
  · intro hc y hy
    exact (hc y hy).symm.trans (hGamma y hy)
  · intro hc y hy
    exact (hGamma y hy).trans (hc y hy).symm

theorem loss_zero_iff_supported (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ)
    (hGamma : Gamma S rho mu m) (candidate : GridState n → FiniteLaw (GridState n)) :
    loss S rho mu candidate=0 ↔
      ∀ y,0<(mu.push (EntropyLaw.observation S rho)).mass y →
        candidate y=islandKernel m y := by
  rw [loss_eq_lawError S rho mu m hGamma]
  exact lawError_zero_iff_supported S rho mu m hGamma candidate

/-- An actual finite minimizer: the constructed original true Bayes kernel.
The minimum is attained and finite (indeed zero), including all null rows. -/
theorem true_finite_minimizer (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ)
    (hGamma : Gamma S rho mu m) :
    loss S rho mu (EntropyLaw.trueRows S rho mu)≠∞ ∧
    loss S rho mu (EntropyLaw.trueRows S rho mu)=0 ∧
    ∀ candidate,loss S rho mu (EntropyLaw.trueRows S rho mu)≤loss S rho mu candidate := by
  have hz : loss S rho mu (EntropyLaw.trueRows S rho mu)=0 := by
    change EntropyLaw.hiddenness S rho mu=0
    exact hiddenness_zero S rho mu m hGamma
  refine ⟨?_,hz,?_⟩
  · rw [hz]
    exact ENNReal.zero_ne_top
  · intro candidate
    rw [hz]
    exact zero_le _

theorem predictive_minimum_iff (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ)
    (hGamma : Gamma S rho mu m) (candidate : GridState n → FiniteLaw (GridState n)) :
    (∀ other,loss S rho mu candidate≤loss S rho mu other) ↔
      ∀ y,0<(mu.push (EntropyLaw.observation S rho)).mass y →
        candidate y=islandKernel m y := by
  rw [← loss_zero_iff_supported S rho mu m hGamma candidate]
  constructor
  · intro hmin
    apply le_antisymm _ (zero_le _)
    simpa only [island_loss_zero S rho mu m hGamma] using hmin (islandKernel m)
  · intro hz other
    rw [hz]
    exact zero_le _

theorem conditional_minimum_iff (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ)
    (hGamma : Gamma S rho mu m) (candidate : GridState n → FiniteLaw (GridState n)) :
    (∀ other,EntropyLaw.lawError S rho mu candidate≤EntropyLaw.lawError S rho mu other) ↔
      ∀ y,0<(mu.push (EntropyLaw.observation S rho)).mass y →
        candidate y=islandKernel m y := by
  rw [← lawError_zero_iff_supported S rho mu m hGamma candidate]
  constructor
  · intro hmin
    apply le_antisymm _ (zero_le _)
    simpa only [lawError_zero S rho mu m hGamma] using hmin (islandKernel m)
  · intro hz other
    rw [hz]
    exact zero_le _

/-- Uniqueness MODULO support, rather than uniqueness as total kernels. -/
theorem minimizers_agree_supported (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ)
    (hGamma : Gamma S rho mu m) (K J : GridState n → FiniteLaw (GridState n))
    (hK : ∀ other,loss S rho mu K≤loss S rho mu other)
    (hJ : ∀ other,loss S rho mu J≤loss S rho mu other) :
    ∀ y,0<(mu.push (EntropyLaw.observation S rho)).mass y → K y=J y := by
  intro y hy
  exact ((predictive_minimum_iff S rho mu m hGamma K).mp hK y hy).trans
    ((predictive_minimum_iff S rho mu m hGamma J).mp hJ y hy).symm

/-- A null row may be changed to ANY actual finite law without changing the
minimum. This explicitly prevents an unsupported global-uniqueness claim. -/
theorem arbitrary_null_row (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ)
    (hGamma : Gamma S rho mu m) (y : GridState n)
    (hy : (mu.push (EntropyLaw.observation S rho)).mass y=0)
    (R : FiniteLaw (GridState n)) :
    loss S rho mu (fun z=>if z=y then R else islandKernel m z)=0 ∧
    EntropyLaw.lawError S rho mu (fun z=>if z=y then R else islandKernel m z)=0 := by
  have hs : ∀ z,0<(mu.push (EntropyLaw.observation S rho)).mass z →
      (if z=y then R else islandKernel m z)=islandKernel m z := by
    intro z hz
    have hn : z≠y := by
      intro he
      rw [he,hy] at hz
      exact (lt_irrefl 0) hz
    exact if_neg hn
  exact ⟨(loss_zero_iff_supported S rho mu m hGamma _).mpr hs,
    (lawError_zero_iff_supported S rho mu m hGamma _).mpr hs⟩

/-- The original-prior fallback remains the ACTUAL null row; Gamma does not
overwrite it by an absorbing/island extension. -/
theorem actual_null_row (mu : FiniteLaw (EvaporationClock n × H)) (y : GridState n)
    (hy : (mu.push (EntropyLaw.observation S rho)).mass y=0) :
    EntropyLaw.trueRows S rho mu y=
      mu.push (fun h=>EntropyLaw.observation S rho (scheduleMicroNext h)) :=
  EntropyLaw.null_row S rho mu y hy

/-- Terminal absorption is an actual supported-row fact, independent of
Gamma. Null terminal rows retain actual_null_row instead. -/
theorem actual_terminal_row (mu : FiniteLaw (EvaporationClock n × H)) (y : GridState n)
    (hy : 0<(mu.push (EntropyLaw.observation S rho)).mass y) (ht : y.1=terminalClock n) :
    EntropyLaw.trueRows S rho mu y=FiniteLaw.point y :=
  EntropyLaw.terminal_row S rho mu y hy ht

/-- Independent sufficient INPUT: the actual next-cut entropy, calculated
from S and rho, is the integer tropical value on positive microscopic
support. The initial/current bins are not assumed to be the ideal path. -/
theorem gamma_of_supported_successor_entropy
    (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ)
    (hpath : ∀ h : EvaporationClock n × H,0 < mu.mass h → h.1.val<n →
      S.entropy (rho h.2) (nextClock h.1).val=
        (min (nextClock h.1).val (n-(nextClock h.1).val+m) : ℕ)) :
    Gamma S rho mu m := by
  apply (gamma_iff_supported_successor S rho mu m).mpr
  rintro ⟨c,a⟩ hh
  by_cases hc : c=terminalClock n
  · subst c
    rw [scheduleMicroNext_terminal]
    simp [EntropyLaw.observation,islandNext]
  · have ht : c.val<n := by
      have hb:=c.isLt
      have hn : c.val≠n := fun he=>hc (Fin.ext he)
      omega
    have hk : min (nextClock c).val (n-(nextClock c).val+m)≤n := by
      have hb: (nextClock c).val<n+1 := (nextClock c).isLt
      have hm:=Nat.min_le_left (nextClock c).val (n-(nextClock c).val+m)
      omega
    have hi : entropyIndex n (S.entropy (rho a) (nextClock c).val)=islandEntropy n m c := by
      apply Fin.ext
      rw [hpath (c,a) hh ht,entropyIndex_nat n _ hk,island_emission_value c ht,
        nextClock_emission c ht]
    change (nextClock c,entropyIndex n (S.entropy (rho a) (nextClock c).val))=
      islandNext m (c,entropyIndex n (S.entropy (rho a) c.val))
    simp only [islandNext,if_neg hc,hi]

/-- Convenient whole actual-path input. It consumes independently derived
schedule entropy equalities; it does not insert them into an A/target field. -/
theorem gamma_of_entropy_path (mu : FiniteLaw (EvaporationClock n × H)) (m : ℕ)
    (hpath : ∀ a (t : EvaporationClock n),
      S.entropy (rho a) t.val=(min t.val (n-t.val+m) : ℕ)) :
    Gamma S rho mu m :=
  gamma_of_supported_successor_entropy S rho mu m (fun h _ _=>hpath h.2 (nextClock h.1))

#print axioms gamma_iff_lawError_zero
#print axioms gamma_iff_supported_successor
#print axioms supported_successor
#print axioms hiddenness_zero
#print axioms lawError_zero
#print axioms loss_decomposition
#print axioms loss_eq_lawError
#print axioms island_loss_zero
#print axioms lawError_zero_iff_supported
#print axioms loss_zero_iff_supported
#print axioms true_finite_minimizer
#print axioms predictive_minimum_iff
#print axioms conditional_minimum_iff
#print axioms minimizers_agree_supported
#print axioms arbitrary_null_row
#print axioms actual_null_row
#print axioms actual_terminal_row
#print axioms gamma_of_supported_successor_entropy
#print axioms gamma_of_entropy_path

end SixBirdsBH.Closure.Exact.Law
