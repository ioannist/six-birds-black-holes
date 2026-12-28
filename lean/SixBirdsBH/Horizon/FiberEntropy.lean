import SixBirdsBH.Foundation.ClockLaw
import Mathlib.Tactic

noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Horizon
variable {H Q : Type*} [Fintype H] [Nonempty H] [Fintype Q] [DecidableEq Q]

def fiberCard (q : H → Q) (y : Q) : ℕ :=
  (Finset.univ.filter (fun h => q h=y)).card

theorem fiber_card_positive (q : H → Q) (h : H) : 0<fiberCard q (q h) := by
  classical
  exact Finset.card_pos.mpr ⟨h,by simp⟩

theorem uniform_push_mass (q : H → Q) (y : Q) :
    ((FiniteLaw.uniform H).push q).mass y=(fiberCard q y : ℝ)/(Fintype.card H : ℝ) := by
  classical
  simp only [FiniteLaw.push,FiniteLaw.uniform,fiberCard]
  rw [← Finset.sum_filter]
  simp [div_eq_mul_inv]

theorem push_expectation (μ : FiniteLaw H) (q : H → Q) (f : Q → ℝ) :
    ∑ y,(μ.push q).mass y*f y=∑ h,μ.mass h*f (q h) := by
  simp only [FiniteLaw.push,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  simp [ite_mul]

theorem uniform_entropy : (FiniteLaw.uniform H).entropy=Real.log (Fintype.card H) := by
  have hn : (Fintype.card H : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [FiniteLaw.entropy,FiniteLaw.uniform,Real.log_inv,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul]
  field_simp

/-- Uniform-catalog hidden fiber volume; this is not the Shannon entropy of
the coarse quotient. Both use natural logarithms. -/
def fiberVolume (q : H → Q) : ℝ :=
  (Fintype.card H : ℝ)⁻¹ * ∑ h,Real.log (fiberCard q (q h))

theorem uniform_fiber_shannon (q : H → Q) :
    (FiniteLaw.uniform H).entropy=((FiniteLaw.uniform H).push q).entropy+fiberVolume q := by
  have hn : (Fintype.card H : ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have hf (h : H) : (fiberCard q (q h) : ℝ)≠0 := by
    exact_mod_cast (ne_of_gt (fiber_card_positive q h))
  have he : ((FiniteLaw.uniform H).push q).entropy=
      -∑ h,(Fintype.card H : ℝ)⁻¹*
        (Real.log (fiberCard q (q h))-Real.log (Fintype.card H)) := by
    unfold FiniteLaw.entropy
    rw [push_expectation]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro h _
    rw [uniform_push_mass,Real.log_div (hf h) hn]
    rfl
  rw [uniform_entropy,he]
  simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    fiberVolume,← Finset.mul_sum]
  field_simp
  ring

theorem fiber_volume_nonnegative (q : H → Q) : 0≤fiberVolume q := by
  apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
  apply Finset.sum_nonneg
  intro h _
  exact Real.log_nonneg (by exact_mod_cast fiber_card_positive q h)

theorem fiber_card_one_of_injective (q : H → Q) (hq : Function.Injective q) (h : H) :
    fiberCard q (q h)=1 := by
  classical
  have he : Finset.univ.filter (fun i => q i=q h)=({h} : Finset H) := by
    ext i
    simp [hq.eq_iff]
  rw [fiberCard,he,Finset.card_singleton]

theorem fiber_volume_of_injective (q : H → Q) (hq : Function.Injective q) : fiberVolume q=0 := by
  simp [fiberVolume,fiber_card_one_of_injective q hq]

theorem fiber_volume_zero_iff_injective (q : H → Q) : fiberVolume q=0 ↔ Function.Injective q := by
  classical
  constructor
  · intro hv h j he
    by_contra hne
    have hsub : ({h,j} : Finset H) ⊆ Finset.univ.filter (fun i => q i=q h) := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp
      · simp [he]
    have htwo : 2≤fiberCard q (q h) := by
      have hh := Finset.card_le_card hsub
      simpa [fiberCard,hne] using hh
    have hl : 0<Real.log (fiberCard q (q h)) := Real.log_pos
      (by exact_mod_cast (lt_of_lt_of_le (by decide : 1<2) htwo))
    have hall (i : H) : 0≤Real.log (fiberCard q (q i) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast fiber_card_positive q i)
    have hs : 0<∑ i,Real.log (fiberCard q (q i)) :=
      lt_of_lt_of_le hl (Finset.single_le_sum (fun i _ => hall i) (Finset.mem_univ h))
    have hn : 0<(Fintype.card H : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast Fintype.card_pos (α:=H))
    have hp : 0<fiberVolume q := mul_pos hn hs
    rw [hv] at hp
    exact (lt_irrefl 0) hp
  · exact fiber_volume_of_injective q

theorem uniform_push_entropy_of_injective (q : H → Q) (hq : Function.Injective q) :
    ((FiniteLaw.uniform H).push q).entropy=Real.log (Fintype.card H) := by
  have he := uniform_fiber_shannon q
  rw [uniform_entropy,fiber_volume_of_injective q hq,add_zero] at he
  exact he.symm

/-- The predictive Shannon statement once a continuation family actually
separates the catalog; separation still needs its physical source proof. -/
theorem predictive_shannon_split {P : Type*} [Fintype P] [DecidableEq P]
    (q : H → Q) (p : H → P) (hp : Function.Injective p) :
    ((FiniteLaw.uniform H).push p).entropy=
      ((FiniteLaw.uniform H).push q).entropy+fiberVolume q := by
  rw [uniform_push_entropy_of_injective p hp,← uniform_entropy]
  exact uniform_fiber_shannon q

def unevenSector (h : Fin 4) : Bool := decide (h≠0)

theorem uneven_fiber_card (h : Fin 4) : fiberCard unevenSector (unevenSector h)=if h=0 then 1 else 3 := by
  fin_cases h <;> decide

theorem uneven_fiber_volume : fiberVolume unevenSector=(3/4 : ℝ)*Real.log 3 := by
  norm_num [fiberVolume,Fin.sum_univ_succ,uneven_fiber_card]
  ring

theorem uneven_current_shannon :
    ((FiniteLaw.uniform (Fin 4)).push unevenSector).entropy=Real.log 4-(3/4 : ℝ)*Real.log 3 := by
  have he := uniform_fiber_shannon unevenSector
  rw [uniform_entropy,uneven_fiber_volume] at he
  norm_num at he
  linarith

end SixBirdsBH.Horizon
