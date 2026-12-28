import SixBirdsBH.Recovery.DecouplingNecessary
import SixBirdsBH.Recovery.CoherentAveraging

noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Recovery
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R]

theorem density_bell_shape (ρ : Density (R × R)) (z : ℂ)
    (hs : ∀ r s o p,ρ.matrix (r,o) (s,p)=if r=o ∧ s=p then z else 0) : ρ=bellDensity R := by
  have ht : (Fintype.card R : ℂ)*z=1 := by
    have hh := ρ.trace_one
    simpa only [Matrix.trace,Matrix.diag,Fintype.sum_prod_type,hs,and_self,
      Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,if_true,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using hh
  have hn : (Fintype.card R : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hz : z=(Fintype.card R : ℂ)⁻¹ := by
    calc
      _ = (Fintype.card R : ℂ)⁻¹*((Fintype.card R : ℂ)*z) := by
        rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
      _ = _ := by rw [ht,mul_one]
  apply density_ext
  ext ⟨r,o⟩ ⟨s,p⟩
  rw [hs,hz,bell_density_entry]

/-- An exact Bell state cannot be a strictly positive uniform mixture of
different normalized positive states. This is a matrix theorem, not an
assumption of pointwise recovery. -/
theorem uniform_bell_extreme {F : Type*} [Fintype F] [Nonempty F]
    (ρ : F → Density (R × R))
    (havg : (bellDensity R).matrix=(Fintype.card F : ℂ)⁻¹ • ∑ f,(ρ f).matrix) :
    ∀ f,ρ f=bellDensity R := by
  classical
  have hfactor (f : F) : ∃ L : CMatrix (R × R) (R × R),(ρ f).matrix=L*Lᴴ := by
    obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (ρ f).positive
    exact ⟨Bᴴ,by simpa only [Matrix.conjTranspose_conjTranspose] using hB⟩
  choose L hL using hfactor
  let T : CMatrix (R × R) (F × (R × R)) := fun a fj => L fj.1 a fj.2
  have hn : (Fintype.card F : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : (∑ f,(ρ f).matrix)=(Fintype.card F : ℂ) • (bellDensity R).matrix := by
    rw [havg,smul_smul,mul_inv_cancel₀ hn,one_smul]
  have hg : T*Tᴴ=(Fintype.card F : ℂ) • (bellDensity R).matrix := by
    rw [← hsum]
    ext a b
    simp only [T,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro f _
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type] using
      (congrArg (fun U : CMatrix (R × R) _ => U a b) (hL f)).symm
  have hid := (show HasPureKet (bellDensity R) from ⟨_,rfl⟩).idempotent
  have hq : (1-(bellDensity R).matrix)*T=0 := by
    apply (Matrix.mul_self_mul_conjTranspose_eq_zero T (1-(bellDensity R).matrix)).mp
    rw [hg,Matrix.mul_smul,Matrix.sub_mul,Matrix.one_mul,hid,sub_self,smul_zero]
  have he : T=(bellDensity R).matrix*T := by
    rw [Matrix.sub_mul,Matrix.one_mul] at hq
    exact sub_eq_zero.mp hq
  let ξ : F → (R × R) → ℂ := fun f j => (Fintype.card R : ℂ)⁻¹*∑ s,L f (s,s) j
  have hrow (f : F) (r o : R) (j : R × R) : L f (r,o) j=if r=o then ξ f j else 0 := by
    have hh := congrArg (fun U : CMatrix (R × R) (F × (R × R)) => U (r,o) (f,j)) he
    dsimp only at hh
    rw [Matrix.mul_apply,Fintype.sum_prod_type] at hh
    simp_rw [bell_density_entry] at hh
    by_cases hr : r=o
    · simpa [T,ξ,hr,ite_and,ite_mul,← Finset.mul_sum] using hh
    · simpa [T,hr] using hh
  intro f
  apply density_bell_shape (ρ f) (∑ j,ξ f j*star (ξ f j))
  intro r s o p
  rw [hL f,Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply,hrow]
  by_cases hr : r=o <;> by_cases hs : s=p <;> simp [hr,hs]

variable {D F Z : Type*} {n : ℕ} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] {order : ClassicalWires D F Z ≃ Fin n}

theorem coherent_recovery_uniform_formation (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) {K : Type*} [Fintype K]
    (M : KrausFamily (Basis (Selected (accessSet (order:=order) c J))) (Basis D) K)
    (hM : (M.withReference (Basis D)).apply (referenceAccess (coherentScheduleState S c J))=bellDensity (Basis D)) :
    ∀ f : F → Bool,(M.withReference (Basis D)).apply (conditionedReferenceAccess S c J f)=bellDensity (Basis D) := by
  apply uniform_bell_extreme
  have hm := congrArg Density.matrix hM
  change krausMap (M.withReference (Basis D)).op _=(bellDensity (Basis D)).matrix at hm
  rw [coherent_referenceAccess_average,krausMap_smul,krausMap_sum] at hm
  exact hm.symm

def UniformCoherentRecovery (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) : Prop :=
  ∃ k : ℕ,∃ M : KrausFamily (Basis (Selected (accessSet (order:=order) c J))) (Basis D) (Fin k),
    ∀ f : F → Bool,(M.withReference (Basis D)).apply (conditionedReferenceAccess S c J f)=bellDensity (Basis D)

theorem coherent_schedule_uniform_iff (S : LegalSchedule order) (c : EvaporationClock n)
    (J : Finset (ClassicalWires D F Z)) :
    Decoupled (coherentScheduleState S c J) ↔ UniformCoherentRecovery S c J := by
  classical
  constructor
  · intro hd
    obtain ⟨k,M,hM⟩ := (coherent_schedule_decoupled_iff_recovery S c J).mp hd
    exact ⟨k,M,coherent_recovery_uniform_formation S c J M hM⟩
  · rintro ⟨k,M,hM⟩
    apply (coherent_schedule_decoupled_iff_recovery S c J).mpr
    refine ⟨k,M,?_⟩
    apply density_ext
    change krausMap (M.withReference (Basis D)).op _=(bellDensity (Basis D)).matrix
    rw [coherent_referenceAccess_average,krausMap_smul,krausMap_sum]
    have hm (f : F → Bool) : krausMap (M.withReference (Basis D)).op
        (conditionedReferenceAccess S c J f).matrix=(bellDensity (Basis D)).matrix :=
      congrArg Density.matrix (hM f)
    simp_rw [hm]
    have hn : (Fintype.card (F → Bool) : ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
      inv_mul_cancel₀ hn,one_smul]

end SixBirdsBH.Recovery
