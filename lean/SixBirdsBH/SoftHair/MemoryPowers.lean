import MemoryMonoid.Classification
/-! The monogenic converse in the original Verified-II T3 statement. The
selected source already constructs the canonical ambient cyclic power group.
This short adapter additionally quantifies over ANY nontrivial local subgroup
of the monoid of powers, rather than just the constructed canonical group. -/
noncomputable section
namespace SixBirdsBH.SoftHair.MemoryPowers
open MemoryMonoid
variable {K : Type*} [Fintype K] [DecidableEq K]

def powerMonoid (L : Transformation K) : TransformationMonoid K where
  Mem f := ∃ n,f=Transformation.iterate L n
  identity_mem := ⟨0,rfl⟩
  comp_mem := by
    rintro before after ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,(Transformation.iterate_add L a b).symm⟩

theorem generator_mem (L : Transformation K) : (powerMonoid L).Mem L := by
  refine ⟨1,?_⟩
  funext x
  rfl

theorem iterate_iterate (L : Transformation K) (n k : ℕ) :
    Transformation.iterate (Transformation.iterate L n) k=Transformation.iterate L (k*n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Transformation.iterate_succ,ih]
    rw [← Transformation.iterate_add,Nat.succ_mul,Nat.add_comm]

/-- A period-one generator has no periodic power. The proof uses the
source's arbitrary-height recurrence divisibility theorem, rather than
confusing the existence of a recurrence with least-period identification. -/
theorem powerMonoid_aperiodic_of_period_one (L : Transformation K)
    (C : HeightPeriodCertificate L) (hp : C.period=1) : Aperiodic (powerMonoid L) := by
  rintro f ⟨n,rfl⟩ D
  cases n with
  | zero =>
    have hr : RecursAt (Transformation.identity : Transformation K) 0 1 := rfl
    exact Nat.dvd_one.mp (certificate_period_dvd_of_recursAt D hr)
  | succ n =>
    have hn : 1≤n+1 := by omega
    have hbase : C.height≤C.height*(n+1) := by
      calc
        C.height=C.height*1 := by simp
        _≤C.height*(n+1) := Nat.mul_le_mul_left _ hn
    have hr : RecursAt (Transformation.iterate L (n+1)) C.height 1 := by
      unfold RecursAt
      rw [iterate_iterate,iterate_iterate,Nat.succ_mul]
      exact iterate_add_of_period_dvd C hbase (by rw [hp]; exact one_dvd _)
    exact Nat.dvd_one.mp (certificate_period_dvd_of_recursAt D hr)

/-- EXACT original monogenic-group equivalence. In the forward direction
the group carrier consists of actual powers of L, with canonical local
identity; the reverse direction permits any represented nontrivial group. -/
theorem period_gt_one_iff_powerMonoid_group (L : Transformation K)
    (C : HeightPeriodCertificate L) :
    1<C.period ↔ HasNontrivialLocalGroup (powerMonoid L) := by
  constructor
  · intro hp
    exact (hasPeriodicElement_iff_hasNontrivialLocalGroup _).mp
      ⟨L,generator_mem L,C,hp⟩
  · intro hg
    by_contra hn
    have hp : C.period=1 := by have := C.period_pos; omega
    have ha := powerMonoid_aperiodic_of_period_one L C hp
    exact ((aperiodic_iff_not_hasPeriodicElement _).mp ha)
      ((hasPeriodicElement_iff_hasNontrivialLocalGroup _).mpr hg)

end SixBirdsBH.SoftHair.MemoryPowers
