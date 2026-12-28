import SixBirdsBH.Thermodynamics.GibbsCore
import SixBirdsBH.Information.FiniteKL
import SixBirdsBH.Foundation.ClockLaw

/-!
Endpoint regimes on actual FiniteLaw probabilities. Uses GibbsCore's actual
meanCost, computed groundEnergy and minimizers. Uniform support laws are
constructed; supported KL supplies entropy bounds and equality rigidity.
No owned source, PMF replacement, fitted physical clock or temperature claim.
-/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Thermodynamics.GibbsEndpoints
open SixBirdsBH.Information SixBirdsBH.Thermodynamics.GibbsCore
variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]

/-- Uniform probability on a concrete nonempty support, zero elsewhere. -/
def uniformOn (A : Finset K) (hA : A.Nonempty) : FiniteLaw K where
  mass i := if i∈A then (A.card : ℝ)⁻¹ else 0
  nonneg i := by split_ifs <;> positivity
  total := by
    have hn : (A.card : ℝ)≠0 := by exact_mod_cast (ne_of_gt (Finset.card_pos.mpr hA))
    simp [hn]

theorem uniformOn_positive (A : Finset K) (hA : A.Nonempty) (i : K) (hi : i∈A) :
    0<(uniformOn A hA).mass i := by
  simp only [uniformOn,if_pos hi]
  exact inv_pos.mpr (by exact_mod_cast Finset.card_pos.mpr hA)

theorem supported_uniformOn_iff (p : FiniteLaw K) (A : Finset K) (hA : A.Nonempty) :
    SupportedBy p (uniformOn A hA) ↔ ∀ i,i∉A → p.mass i=0 := by
  constructor
  · intro hs i hi
    exact hs i (by simp [uniformOn,hi])
  · intro hs i hq
    by_cases hi : i∈A
    · exact False.elim ((ne_of_gt (uniformOn_positive A hA i hi)) hq)
    · exact hs i hi

theorem logSum_uniformOn (p : FiniteLaw K) (A : Finset K) (hA : A.Nonempty)
    (hs : SupportedBy p (uniformOn A hA)) :
    logSum p (uniformOn A hA)=Real.log (A.card : ℝ)-p.entropy := by
  have hn : (A.card : ℝ)≠0 := by exact_mod_cast (ne_of_gt (Finset.card_pos.mpr hA))
  have ht (i : K) :
      p.mass i*Real.log (p.mass i/(uniformOn A hA).mass i)=
        p.mass i*Real.log (p.mass i)+p.mass i*Real.log (A.card : ℝ) := by
    by_cases hi : i∈A
    · by_cases hp : p.mass i=0
      · simp [hp]
      · simp only [uniformOn,if_pos hi]
        rw [Real.log_div hp (inv_ne_zero hn),Real.log_inv]
        ring
    · have hp := (supported_uniformOn_iff p A hA).mp hs i hi
      simp [hp]
  unfold logSum FiniteLaw.entropy
  simp_rw [ht]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,p.total,one_mul]
  ring

theorem entropy_le_log_support (p : FiniteLaw K) (A : Finset K) (hA : A.Nonempty)
    (hs : SupportedBy p (uniformOn A hA)) : p.entropy≤Real.log (A.card : ℝ) := by
  have h := logSum_nonneg_of_supported p (uniformOn A hA) hs
  rw [logSum_uniformOn p A hA hs] at h
  linarith

theorem entropy_uniformOn (A : Finset K) (hA : A.Nonempty) :
    (uniformOn A hA).entropy=Real.log (A.card : ℝ) := by
  have hs : SupportedBy (uniformOn A hA) (uniformOn A hA) := fun _ h => h
  have he := logSum_uniformOn (uniformOn A hA) A hA hs
  have hz : logSum (uniformOn A hA) (uniformOn A hA)=0 := by
    unfold logSum
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : (uniformOn A hA).mass i=0
    · simp [hi]
    · rw [div_self hi,Real.log_one,mul_zero]
  rw [hz] at he
  linarith

theorem entropy_eq_log_support_iff (p : FiniteLaw K) (A : Finset K) (hA : A.Nonempty)
    (hs : SupportedBy p (uniformOn A hA)) :
    p.entropy=Real.log (A.card : ℝ) ↔ p=uniformOn A hA := by
  constructor
  · intro he
    apply (kl_eq_zero_iff p (uniformOn A hA)).mp
    rw [kl_eq_ofReal_logSum p (uniformOn A hA) hs,logSum_uniformOn p A hA hs,he]
    simp
  · rintro rfl
    exact entropy_uniformOn A hA

theorem mean_gap (p : FiniteLaw K) (u : K → ℝ) (m : ℝ) :
    meanCost p u-m=∑ i,p.mass i*(u i-m) := by
  simp only [meanCost,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,p.total,one_mul]

theorem mean_ge_min (p : FiniteLaw K) (u : K → ℝ) (m : ℝ) (hm : ∀ i,m≤u i) :
    m ≤ meanCost p u := by
  have hz : 0≤ meanCost p u-m := by
    rw [mean_gap]
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (p.nonneg i) (sub_nonneg.mpr (hm i)))
  linarith

theorem mean_eq_min_iff_ground_support (p : FiniteLaw K) (u : K → ℝ) (m : ℝ)
    (hm : ∀ i,m≤u i) :
    meanCost p u=m ↔ ∀ i,u i≠m → p.mass i=0 := by
  have hnonneg (i : K) : 0≤p.mass i*(u i-m) :=
    mul_nonneg (p.nonneg i) (sub_nonneg.mpr (hm i))
  constructor
  · intro he i hi
    have hs : (∑ j,p.mass j*(u j-m))=0 := by rw [← mean_gap,he]; ring
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hs i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hz with hp | hu
    · exact hp
    · exact False.elim (hi (sub_eq_zero.mp hu))
  · intro hs
    apply sub_eq_zero.mp
    rw [mean_gap]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : u i=m
    · simp [hi]
    · rw [hs i hi,zero_mul]

theorem minimizers_nonempty (u : K → ℝ) : (minimizers u (groundEnergy u)).Nonempty := by
  obtain ⟨i,hi⟩ := ground_energy_attained u
  exact ⟨i,by simp [minimizers,hi]⟩

def groundLaw (u : K → ℝ) : FiniteLaw K :=
  uniformOn (minimizers u (groundEnergy u)) (minimizers_nonempty u)

theorem groundLaw_mass (u : K → ℝ) (i : K) :
    (groundLaw u).mass i = if u i=groundEnergy u then
      (groundCount u (groundEnergy u) : ℝ)⁻¹ else 0 := by
  simp [groundLaw,uniformOn,minimizers,groundCount]

theorem ground_support_iff (p : FiniteLaw K) (u : K → ℝ) :
    SupportedBy p (groundLaw u) ↔ ∀ i,u i≠groundEnergy u → p.mass i=0 := by
  rw [groundLaw,supported_uniformOn_iff]
  simp only [minimizers,Finset.mem_filter,Finset.mem_univ,true_and]

theorem mean_eq_ground_iff (p : FiniteLaw K) (u : K → ℝ) :
    meanCost p u=groundEnergy u ↔ SupportedBy p (groundLaw u) := by
  rw [ground_support_iff]
  exact mean_eq_min_iff_ground_support p u _ (ground_energy_le u)

theorem feasible_ground_iff (p : FiniteLaw K) (u : K → ℝ) :
    meanCost p u≤groundEnergy u ↔ SupportedBy p (groundLaw u) := by
  rw [← mean_eq_ground_iff]
  exact ⟨fun h => le_antisymm h (mean_ge_min p u _ (ground_energy_le u)),fun h => h.le⟩

theorem infeasible_below_ground (u : K → ℝ) (b : ℝ) (hb : b<groundEnergy u) :
    ¬ ∃ p : FiniteLaw K,meanCost p u≤b := by
  rintro ⟨p,hp⟩
  have h := mean_ge_min p u _ (ground_energy_le u)
  linarith

theorem groundLaw_mean (u : K → ℝ) : meanCost (groundLaw u) u=groundEnergy u :=
  (mean_eq_ground_iff (groundLaw u) u).mpr (fun _ h => h)

theorem groundLaw_entropy (u : K → ℝ) :
    (groundLaw u).entropy=Real.log (groundCount u (groundEnergy u) : ℝ) :=
  entropy_uniformOn _ _

/-- Exact bottom endpoint: feasibility is actual ground support, and the
constructed uniform ground law is the unique entropy maximizer. -/
theorem ground_endpoint (u : K → ℝ) (p : FiniteLaw K) (hp : meanCost p u≤groundEnergy u) :
    p.entropy≤Real.log (groundCount u (groundEnergy u) : ℝ) ∧
      (p.entropy=Real.log (groundCount u (groundEnergy u) : ℝ) ↔ p=groundLaw u) := by
  have hs := (feasible_ground_iff p u).mp hp
  exact ⟨entropy_le_log_support p _ _ hs,entropy_eq_log_support_iff p _ _ hs⟩

theorem uniformOn_univ : uniformOn (Finset.univ : Finset K) Finset.univ_nonempty=FiniteLaw.uniform K := by
  apply FiniteLaw.ext
  intro i
  simp [uniformOn,FiniteLaw.uniform]

theorem entropy_le_uniform (p : FiniteLaw K) : p.entropy≤(FiniteLaw.uniform K).entropy := by
  have hs : SupportedBy p (uniformOn (Finset.univ : Finset K) Finset.univ_nonempty) :=
    (supported_uniformOn_iff p _ _).mpr (by simp)
  rw [← uniformOn_univ]
  rw [entropy_uniformOn]
  exact entropy_le_log_support p _ _ hs

theorem entropy_eq_uniform_iff (p : FiniteLaw K) :
    p.entropy=(FiniteLaw.uniform K).entropy ↔ p=FiniteLaw.uniform K := by
  have hs : SupportedBy p (uniformOn (Finset.univ : Finset K) Finset.univ_nonempty) :=
    (supported_uniformOn_iff p _ _).mpr (by simp)
  rw [← uniformOn_univ,entropy_uniformOn]
  exact entropy_eq_log_support_iff p _ _ hs

theorem gibbs_zero_uniform (u : K → ℝ) : gibbs u 0=FiniteLaw.uniform K := by
  apply FiniteLaw.ext
  intro i
  simp [gibbs,partition,FiniteLaw.uniform,one_div]

/-- Both the b=c0 and b>c0 regimes: uniform is feasible and uniquely maximizes
entropy among all feasible FiniteLaw probabilities. -/
theorem upper_budget_endpoint (u : K → ℝ) (b : ℝ)
    (hb : meanCost (FiniteLaw.uniform K) u≤b) :
    meanCost (FiniteLaw.uniform K) u≤b ∧
      ∀ p : FiniteLaw K,meanCost p u≤b →
        p.entropy≤(FiniteLaw.uniform K).entropy ∧
          (p.entropy=(FiniteLaw.uniform K).entropy ↔ p=FiniteLaw.uniform K) := by
  exact ⟨hb,fun p _ => ⟨entropy_le_uniform p,entropy_eq_uniform_iff p⟩⟩

end SixBirdsBH.Thermodynamics.GibbsEndpoints
