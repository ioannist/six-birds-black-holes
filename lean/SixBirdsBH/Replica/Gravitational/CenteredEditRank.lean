import SixBirdsBH.Replica.Gravitational.CenteredEditProduct

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.CenteredEdit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 960000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

open SourceLimit
variable {n : ℕ → ℕ} {δ ε η r : ℝ} {k m : ℕ}

open MarkedLimit
variable {P Q G U V : ℝ} {X Y Z : Coupling D}


variable {A A' B B' C C' E E' : Coupling D}

theorem blank (D : ℕ) {M : ℝ} (hm : 0 ≤ M) : Bill (0 : Coupling D) M :=
  ⟨hm,fun Y => by simp [mul_nonneg hm (norm_nonneg Y)]⟩

theorem Near.constant (h : ‖A‖ ≤ M) (hg : 0 ≤ δ) : Near A A M δ :=
  ⟨h,h,by simpa using mul_nonneg ((norm_nonneg _).trans h) hg⟩

theorem Local.constant (h : Bill A M) (hg : 0 ≤ δ) : Local A A M δ :=
  ⟨h,h,by rw [sub_self]; exact blank D (mul_nonneg h.1 hg)⟩

theorem Near.same (h : Near A A' M δ) (hg : 0 ≤ δ) : Stable A A' A A' M δ :=
  ⟨h,h,by rw [sub_self,sub_self]; exact Local.constant (blank _ h.nn) hg⟩

theorem rank (D : ℕ) : Bill (darkProj D) 2 := by
  refine ⟨by norm_num,fun Y => ?_⟩
  let I := Finset.univ.filter (fun i : Fin D => i.val < 2)
  have hc : I.card ≤ 2 := by
    have hs : I.image Fin.val ⊆ Finset.range 2 := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨i,hi,rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    rw [← Finset.card_image_of_injective I Fin.val_injective]
    exact (Finset.card_le_card hs).trans (by simp)
  have ht : (darkProj D * Y).trace = ∑ i ∈ I, Y i i := by
    simp [Matrix.trace,I,darkProj,Matrix.diagonal_mul,Finset.sum_filter]
  rw [ht]
  calc ‖∑ i ∈ I, Y i i‖
      ≤ ∑ i ∈ I, ‖Y i i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ I, ‖Y‖ := Finset.sum_le_sum fun i _ => entry_le Y i i
    _ ≤ 2*‖Y‖ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (norm_nonneg _)

theorem projection (hd : 0 < D) (hg : 0 ≤ δ) :
    Stable 1 1 (darkCompProj D) (darkCompProj D) 2 δ := by
  haveI : NeZero D := ⟨hd.ne'⟩
  have hr : darkCompProj D - 1 = -darkProj D := by
    ext i j
    by_cases h : i = j
    · subst j;by_cases hi : i.val < 2 <;> simp [darkCompProj,darkProj,hi]
    simp [darkCompProj,darkProj,h]
  have hn : ‖darkCompProj D‖ ≤ 2 := by
    rw [darkCompProj,Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    split <;> norm_num
  refine ⟨Near.constant (by rw [norm_one];norm_num) hg,Near.constant hn hg,?_⟩
  rw [hr]
  exact Local.constant (rank D).neg hg

theorem compress (h : Near A A' M δ) (hd : 0 < D) (hg : 0 ≤ δ) :
    Stable A A' (darkBohrCoupling A) (darkBohrCoupling A') (64*M) δ := by
  have hp := projection hd hg
  have he := (hp.mul (h.same hg) hg).mul hp hg
  rw [one_mul,one_mul,mul_one,mul_one,←darkBohrCoupling_eq_mul,
    ←darkBohrCoupling_eq_mul,show 4*(4*2*M)*2=64*M by ring] at he
  exact he

#print axioms blank
#print axioms Near.constant
#print axioms Local.constant
#print axioms Near.same
#print axioms rank
#print axioms projection
#print axioms compress
end SixBirdsBH.Replica.Gravitational.CenteredEdit
