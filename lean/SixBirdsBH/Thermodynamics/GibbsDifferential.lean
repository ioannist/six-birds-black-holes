import SixBirdsBH.Thermodynamics.GibbsCore
import SixBirdsBH.Foundation.ClockLaw
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Thermodynamics.GibbsDifferential
open SixBirdsBH.Thermodynamics.GibbsCore
variable {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]

def variance (p : FiniteLaw K) (u : K → ℝ) : ℝ :=
  ∑ i,p.mass i*(u i-meanCost p u)^2

theorem variance_second_moment (p : FiniteLaw K) (u : K → ℝ) :
    variance p u=(∑ i,p.mass i*(u i)^2)-(meanCost p u)^2 := by
  have ht (i : K) : p.mass i*(u i-meanCost p u)^2=
      p.mass i*(u i)^2-2*meanCost p u*(p.mass i*u i)+(meanCost p u)^2*p.mass i := by ring
  unfold variance
  simp_rw [ht]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,p.total]
  change _-2*meanCost p u*meanCost p u+(meanCost p u)^2*1=_
  ring

theorem gibbs_positive (u : K → ℝ) (lam : ℝ) (i : K) : 0<(gibbs u lam).mass i :=
  div_pos (Real.exp_pos _) (partition_positive u lam)

theorem gibbs_log (u : K → ℝ) (lam : ℝ) (i : K) :
    Real.log ((gibbs u lam).mass i) = -lam*u i-Real.log (partition u lam) := by
  change Real.log (Real.exp (-lam*u i)/partition u lam)=_
  rw [Real.log_div (Real.exp_ne_zero _) (ne_of_gt (partition_positive u lam)),Real.log_exp]

theorem gibbs_mean_numerator (u : K → ℝ) (lam : ℝ) :
    meanCost (gibbs u lam) u=(∑ i,Real.exp (-lam*u i)*u i)/partition u lam := by
  unfold meanCost gibbs
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem exponential_weight_deriv (u : K → ℝ) (lam : ℝ) (i : K) :
    HasDerivAt (fun x => Real.exp (-x*u i)) (-u i*Real.exp (-lam*u i)) lam := by
  convert (Real.hasDerivAt_exp (-lam*u i)).comp lam ((hasDerivAt_id lam).neg.mul_const (u i)) using 1 <;> ring

theorem partition_hasDerivAt (u : K → ℝ) (lam : ℝ) :
    HasDerivAt (partition u) (-partition u lam*meanCost (gibbs u lam) u) lam := by
  have hs := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => exponential_weight_deriv u lam i)
  have he : (∑ i,-u i*Real.exp (-lam*u i)) = -partition u lam*meanCost (gibbs u lam) u := by
    rw [gibbs_mean_numerator]
    have hz := ne_of_gt (partition_positive u lam)
    rw [neg_mul, mul_div_cancel₀ _ hz]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  convert hs using 1
  exact he.symm

theorem gibbs_mass_hasDerivAt (u : K → ℝ) (lam : ℝ) (i : K) :
    HasDerivAt (fun x => (gibbs u x).mass i)
      ((gibbs u lam).mass i*(meanCost (gibbs u lam) u-u i)) lam := by
  have hd := (exponential_weight_deriv u lam i).div (partition_hasDerivAt u lam)
    (ne_of_gt (partition_positive u lam))
  convert hd using 1
  change Real.exp (-lam*u i)/partition u lam*(meanCost (gibbs u lam) u-u i)=_
  field_simp
  ring

theorem mean_hasDerivAt (u : K → ℝ) (lam : ℝ) :
    HasDerivAt (fun x => meanCost (gibbs u x) u) (-variance (gibbs u lam) u) lam := by
  have hs := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (gibbs_mass_hasDerivAt u lam i).mul_const (u i))
  have he : (∑ i,(gibbs u lam).mass i*(meanCost (gibbs u lam) u-u i)*u i)=
      -variance (gibbs u lam) u := by
    rw [variance_second_moment]
    have ht (i : K) : (gibbs u lam).mass i*(meanCost (gibbs u lam) u-u i)*u i=
        meanCost (gibbs u lam) u*((gibbs u lam).mass i*u i)-(gibbs u lam).mass i*(u i)^2 := by ring
    simp_rw [ht]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    change meanCost (gibbs u lam) u*meanCost (gibbs u lam) u-_= _
    ring
  convert hs using 1
  exact he.symm

theorem variance_positive (u : K → ℝ) (hu : ∃ i j,u i≠u j) (lam : ℝ) :
    0<variance (gibbs u lam) u := by
  have hnonneg (i : K) : 0≤(gibbs u lam).mass i*(u i-meanCost (gibbs u lam) u)^2 :=
    mul_nonneg ((gibbs u lam).nonneg i) (sq_nonneg _)
  have hw : ∃ i,u i≠meanCost (gibbs u lam) u := by
    obtain ⟨i,j,hij⟩ := hu
    by_cases hi : u i=meanCost (gibbs u lam) u
    · exact ⟨j,fun hj => hij (hi.trans hj.symm)⟩
    · exact ⟨i,hi⟩
  obtain ⟨i,hi⟩ := hw
  have hpos : 0<(gibbs u lam).mass i*(u i-meanCost (gibbs u lam) u)^2 :=
    mul_pos (gibbs_positive u lam i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i))

theorem mean_strictAnti (u : K → ℝ) (hu : ∃ i j,u i≠u j) :
    StrictAnti (fun lam => meanCost (gibbs u lam) u) := by
  apply strictAnti_of_deriv_neg
  intro lam
  rw [(mean_hasDerivAt u lam).deriv]
  exact neg_neg_of_pos (variance_positive u hu lam)

end SixBirdsBH.Thermodynamics.GibbsDifferential
