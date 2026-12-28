import SixBirdsBH.Recovery.Measurements
import SixBirdsBH.Recovery.FlatCatalog

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {I A D : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype D] [DecidableEq D]

def reachedStates (ρ : A → Density I) : Finset (Density I) := by
  classical
  exact Finset.univ.image ρ

abbrev ReachedState (ρ : A → Density I) := {σ : Density I // σ∈reachedStates ρ}

local instance instReachedStateFintype (ρ : A → Density I) : Fintype (ReachedState ρ) := Fintype.ofFinite _

theorem reached_preimage (ρ : A → Density I) (σ : ReachedState ρ) : ∃ a,ρ a=σ.val := by
  classical
  obtain ⟨a,_,ha⟩ := Finset.mem_image.mp σ.property
  exact ⟨a,ha⟩

def representative (ρ : A → Density I) (σ : ReachedState ρ) : A :=
  Classical.choose (reached_preimage ρ σ)

theorem representative_spec (ρ : A → Density I) (σ : ReachedState ρ) :
    ρ (representative ρ σ)=σ.val := Classical.choose_spec (reached_preimage ρ σ)

/-- Construct a complete positive measurement from the actual finite image
of a common-flat equal-or-orthogonal catalog. Duplicate states are quotiented
before summing projectors; no factor map is substituted for a measurement. -/
theorem flat_catalog_descent_gives_projective (ρ : A → Density I) (read : A → D)
    (α : ℝ) (hα : 0<α)
    (hflat : ∀ a,(ρ a).matrix*(ρ a).matrix=α • (ρ a).matrix)
    (hpair : ∀ a b,ρ a=ρ b ∨ (ρ a).matrix*(ρ b).matrix=0)
    (hread : DescriptiveRecovery ρ read) :
    ∃ M : FinitePOVM I (Option D),(∀ d,M.effect d*M.effect d=M.effect d) ∧
      ∀ a d,outcomeProbability M (some d) (ρ a)=if read a=d then 1 else 0 := by
  classical
  let states : ReachedState ρ → Density I := Subtype.val
  let label : ReachedState ρ → D := fun σ => read (representative ρ σ)
  have hs : ∀ σ,(states σ).matrix*(states σ).matrix=α • (states σ).matrix := by
    intro σ
    simpa only [representative_spec,states] using hflat (representative ρ σ)
  have ho : ∀ σ τ : ReachedState ρ,σ≠τ → (states σ).matrix*(states τ).matrix=0 := by
    intro σ τ hn
    have hp := hpair (representative ρ σ) (representative ρ τ)
    rw [representative_spec ρ σ,representative_spec ρ τ] at hp
    exact hp.resolve_left (fun he => hn (Subtype.ext he))
  let M := orthogonalPOVM states α hα hs ho label
  refine ⟨M,orthogonalPOVM_projective states α hα hs ho label,?_⟩
  intro a d
  let σ : ReachedState ρ := ⟨ρ a,by simp [reachedStates]⟩
  have hl : label σ=read a := hread _ a (representative_spec ρ σ)
  have h := orthogonalPOVM_returns states α hα hs ho label σ d
  simpa only [states,σ,hl] using h

theorem flat_catalog_descent_gives_measurement (ρ : A → Density I) (read : A → D)
    (α : ℝ) (hα : 0<α)
    (hflat : ∀ a,(ρ a).matrix*(ρ a).matrix=α • (ρ a).matrix)
    (hpair : ∀ a b,ρ a=ρ b ∨ (ρ a).matrix*(ρ b).matrix=0)
    (hread : DescriptiveRecovery ρ read) : OperationalClassicalRecovery ρ read := by
  obtain ⟨M,_,hM⟩ := flat_catalog_descent_gives_projective ρ read α hα hflat hpair hread
  exact ⟨M,hM⟩

variable {Di F Z : Type*} {n : ℕ} [Fintype Di] [DecidableEq Di] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires Di F Z ≃ Fin n}

/-- B.1 on the original source: descriptive diary recovery on an actual
radiation-plus-interior cut is equivalent to one physical measurement uniform
over all diary and unknown formation inputs. -/
theorem classical_descriptive_iff_operational (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires Di F Z)) :
    DescriptiveRecovery (fun l : (Di → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst ↔
      OperationalClassicalRecovery
        (fun l : (Di → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst := by
  constructor
  · intro h
    obtain ⟨α,hα,hflat⟩ := classical_access_common_flat S c J
    exact flat_catalog_descent_gives_measurement _ _ α hα
      (fun l => hflat l.1 l.2)
      (fun l l' => classical_access_equal_or_orthogonal S c J l.1 l'.1 l.2 l'.2) h
  · exact operational_implies_descriptive _ _

theorem classical_recovery_kraus_witness (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires Di F Z))
    (h : DescriptiveRecovery (fun l : (Di → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst) :
    ∃ M : FinitePOVM (Basis (Selected (accessSet (order:=order) c J))) (Option (Di → Bool)),
      (∑ a,(M.effect a)ᴴ*M.effect a=1) ∧
      ∀ (d : Di → Bool) (f : F → Bool) (a : Di → Bool),
        outcomeProbability M (some a) (classicalAccessDensity S c J d f)=if d=a then 1 else 0 := by
  obtain ⟨α,hα,hflat⟩ := classical_access_common_flat S c J
  obtain ⟨M,hproj,hM⟩ := flat_catalog_descent_gives_projective
    (fun l : (Di → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst α hα
    (fun l => hflat l.1 l.2)
    (fun l l' => classical_access_equal_or_orthogonal S c J l.1 l'.1 l.2 l'.2) h
  refine ⟨M,projective_kraus_complete M hproj,?_⟩
  intro d f a
  exact hM (d,f) a

theorem classical_measurement_averaged_return (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires Di F Z))
    (M : FinitePOVM (Basis (Selected (accessSet (order:=order) c J))) (Option (Di → Bool)))
    (hM : ∀ (d : Di → Bool) (f : F → Bool) (a : Di → Bool),
      outcomeProbability M (some a) (classicalAccessDensity S c J d f)=if d=a then 1 else 0) :
    ∀ (d a : Di → Bool),outcomeProbability M (some a) (averagedClassicalAccessDensity S c J d)=
      if d=a then 1 else 0 := by
  intro d a
  rw [outcomeProbability_uniform_mixture M (some a) _ _ (classical_access_average_matrix S c J d)]
  simp_rw [hM d]
  have hn : (Fintype.card (F → Bool) : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

theorem classical_successful_budget_iff (S : LegalSchedule order) (c : EvaporationClock n) (b : ℕ) :
    (∃ J : Finset (ClassicalWires Di F Z),LegalInterior (order:=order) c J ∧ J.card=b ∧
      DescriptiveRecovery (fun l : (Di → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst) ↔
    (∃ J : Finset (ClassicalWires Di F Z),LegalInterior (order:=order) c J ∧ J.card=b ∧
      OperationalClassicalRecovery (fun l : (Di → Bool) × (F → Bool) => classicalAccessDensity S c J l.1 l.2) Prod.fst) := by
  constructor
  · rintro ⟨J,hJ,hb,h⟩
    exact ⟨J,hJ,hb,(classical_descriptive_iff_operational S c J).mp h⟩
  · rintro ⟨J,hJ,hb,h⟩
    exact ⟨J,hJ,hb,(classical_descriptive_iff_operational S c J).mpr h⟩

end SixBirdsBH.Recovery
