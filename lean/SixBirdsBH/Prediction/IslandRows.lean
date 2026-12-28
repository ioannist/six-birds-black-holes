import SixBirdsBH.Prediction.GridEnsemble
import SixBirdsBH.Information.PointKernel

noncomputable section
namespace SixBirdsBH.Prediction
open SixBirdsBH.Information SixBirdsBH.Evaporation
variable {L : Type*} [Fintype L] [DecidableEq L] {n : ℕ}

def pathObservation (s : L → EvaporationClock n → EntropyGrid n)
    (h : EvaporationClock n × L) : GridState n := (h.1,s h.2 h.1)

theorem path_island_zero_iff (μ : FiniteLaw L) (s : L → EvaporationClock n → EntropyGrid n)
    (m : ℕ) (c : EvaporationClock n) (hc : c.val<n) :
    misspecification (μ.atClock c) (pathObservation s)
      (fun h => FiniteLaw.point (pathObservation s (scheduleMicroNext h))) (islandKernel m)=0 ↔
      ∀ l,0 < μ.mass l → s l (nextClock c)=islandEntropy n m c := by
  have hct : c≠terminalClock n := by intro h; have := congrArg Fin.val h; dsimp [terminalClock] at this; omega
  unfold islandKernel
  rw [misspecification_point_zero_iff]
  constructor
  · intro h l hl
    have hx : 0 < (μ.atClock c).mass (c,l) := by simpa [FiniteLaw.atClock_mass] using hl
    have he := h (c,l) hx
    simpa [pathObservation,scheduleMicroNext,islandNext,hct] using congrArg Prod.snd he
  · intro h x hx
    have he := μ.atClock_support c x hx
    rcases x with ⟨d,l⟩
    dsimp only at he
    subst d
    have hl : 0 < μ.mass l := by simpa [FiniteLaw.atClock_mass] using hx
    simp [pathObservation,scheduleMicroNext,islandNext,hct,h l hl]

/-- The all-time island identity is equivalent to tropical trajectories on
the supported labels. No averaged entropy or lumpability hypothesis is used. -/
theorem path_island_all_zero_iff (μ : FiniteLaw L)
    (s : L → EvaporationClock n → EntropyGrid n) (m : ℕ)
    (hzero : ∀ l,0 < μ.mass l → s l ⟨0,by omega⟩=⟨0,by omega⟩) :
    (∀ c : EvaporationClock n,c.val<n →
      misspecification (μ.atClock c) (pathObservation s)
        (fun h => FiniteLaw.point (pathObservation s (scheduleMicroNext h))) (islandKernel m)=0) ↔
      ∀ l,0 < μ.mass l → ∀ c : EvaporationClock n,
        (s l c).val=min c.val (n-c.val+m) := by
  constructor
  · intro h l hl c
    by_cases hz : c.val=0
    · have he : c=⟨0,by omega⟩ := Fin.ext hz
      rw [he,hzero l hl]
      simp
    · let p : EvaporationClock n := ⟨c.val-1,by have := c.isLt; omega⟩
      have hp : p.val<n := by dsimp [p]; have := c.isLt; omega
      have hv : p.val+1=c.val := by dsimp [p]; omega
      have hn : nextClock p=c := by apply Fin.ext; rw [nextClock_emission p hp,hv]
      have hr := congrArg Fin.val ((path_island_zero_iff μ s m p hp).mp (h p hp) l hl)
      rw [hn,island_emission_value p hp,hv] at hr
      exact hr
  · intro h c hc
    apply (path_island_zero_iff μ s m c hc).mpr
    intro l hl
    apply Fin.ext
    rw [h l hl,island_emission_value c hc,nextClock_emission c hc]

variable {D F Z : Type*} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires D F Z ≃ Fin n}

theorem classical_island_all_zero_iff (S : LegalSchedule order)
    (μ : FiniteLaw ((D → Bool) × (F → Bool))) :
    (∀ c : EvaporationClock n,c.val<n →
      misspecification (μ.atClock c) (classicalGridObservation S)
        (fun h => FiniteLaw.point (classicalGridObservation S (scheduleMicroNext h))) (islandKernel 0)=0) ↔
      ∀ l,0 < μ.mass l → ∀ c : EvaporationClock n,
        S.entropy (classicalScheduleInitial l.1 l.2) c.val=(min c.val (n-c.val) : ℕ) := by
  let s := fun (l : (D → Bool) × (F → Bool)) (c : EvaporationClock n) =>
    entropyIndex n (S.entropy (classicalScheduleInitial l.1 l.2) c.val)
  have hz : ∀ l,0 < μ.mass l → s l ⟨0,by omega⟩=⟨0,by omega⟩ := by
    intro l _
    apply Fin.ext
    simp [s,S.entropy_initial_zero,entropyIndex]
  have hg := path_island_all_zero_iff μ s 0 hz
  change (∀ c,c.val<n → misspecification (μ.atClock c) (pathObservation s)
    (fun h => FiniteLaw.point (pathObservation s (scheduleMicroNext h))) (islandKernel 0)=0) ↔ _
  rw [hg]
  constructor
  · intro h l hl c
    rw [← classical_grid_exact S l.1 l.2 c.val]
    exact_mod_cast (by simpa [s] using h l hl c :
      (entropyIndex n (S.entropy (classicalScheduleInitial l.1 l.2) c.val)).val=min c.val (n-c.val))
  · intro h l hl c
    have he := (classical_grid_exact S l.1 l.2 c.val).trans (h l hl c)
    dsimp only [s]
    simpa only [Nat.add_zero] using (Nat.cast_injective he)

theorem quantum_island_all_zero_iff (S : LegalSchedule order) (μ : FiniteLaw (F → Bool)) :
    (∀ c : EvaporationClock n,c.val<n →
      misspecification (μ.atClock c) (quantumGridObservation S)
        (fun h => FiniteLaw.point (quantumGridObservation S (scheduleMicroNext h)))
          (islandKernel (Fintype.card D))=0) ↔
      ∀ f,0 < μ.mass f → ∀ c : EvaporationClock n,
        S.entropy (quantumScheduleInitial f) c.val=(min c.val (n-c.val+Fintype.card D) : ℕ) := by
  let s := fun (f : F → Bool) (c : EvaporationClock n) =>
    entropyIndex n (S.entropy (quantumScheduleInitial (D:=D) (Z:=Z) f) c.val)
  have hz : ∀ f,0 < μ.mass f → s f ⟨0,by omega⟩=⟨0,by omega⟩ := by
    intro f _
    apply Fin.ext
    simp [s,S.entropy_initial_zero,entropyIndex]
  have hg := path_island_all_zero_iff μ s (Fintype.card D) hz
  change (∀ c,c.val<n → misspecification (μ.atClock c) (pathObservation s)
    (fun h => FiniteLaw.point (pathObservation s (scheduleMicroNext h)))
      (islandKernel (Fintype.card D))=0) ↔ _
  rw [hg]
  constructor
  · intro h f hf c
    rw [← quantum_grid_exact S f c.val]
    exact_mod_cast h f hf c
  · intro h f hf c
    have he := (quantum_grid_exact S f c.val).trans (h f hf c)
    dsimp only [s]
    exact_mod_cast he

end SixBirdsBH.Prediction
