import SixBirdsBH.Singularity.MatchedSourceRadialVariables

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Weyl
namespace Radial
namespace Slice
variable (p : Slice)

def I (k : ℝ) := p.ω^2 * p.ω^k * p.j
def II := 4*p.ω^2*p.j+2*p.ω^3*p.j^2
def III := 6*p.ω^3*p.j+6*p.ω^4*p.j^2

theorem separate (a k : ℝ) :
    p.slope a k = base a k p.r*p.I k + p.C/p.r^3*p.II + p.D/p.r^4*p.III := by
  have hr := p.pos
  have hx := p.valid
  have hk : p.ω^k = p.r^k/p.x^k := Real.div_rpow hr.le hx.le k
  rw [slope,I,II,III,hk,base,base,grow,drop,ω]
  field_simp
  ring

theorem prod {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    x*y ∈ Icc (0:ℝ) 1 ∧ 1-x*y ≤ (1-x)+(1-y) := by
  exact ⟨⟨mul_nonneg hx.1 hy.1,(mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩,
    by linarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)]⟩

theorem powers {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    x^n ∈ Icc (0:ℝ) 1 ∧ 1-x^n ≤ n*(1-x) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    have hh := prod ih.1 hx
    refine ⟨hh.1,?_⟩
    push_cast
    linarith only [hh.2,ih.2]

theorem factors {k N : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hc : p.C ≤ N) (hd : p.D ≤ N) :
    p.I k ∈ Icc (0:ℝ) 1 ∧ 1-p.I k ≤ 9*N/p.r^2 ∧
    p.II ∈ Icc (0:ℝ) 6 ∧ 6-p.II ≤ 52*N/p.r^2 ∧ p.III ∈ Icc (0:ℝ) 12 := by
  have ho : p.ω ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self p.op
  have hj : p.j ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self p.jp
  have h₁ : p.ω ≤ p.ω^k := by
    simpa using Real.rpow_le_rpow_of_exponent_ge p.op.1 ho.2 hk.2.le
  have h₂ : p.ω^k ∈ Icc (0:ℝ) 1 :=
    ⟨ho.1.trans h₁,Real.rpow_le_one ho.1 ho.2 hk.1.le⟩
  obtain ⟨hu,hv⟩ := p.shift hc hd
  have a := powers ho 2
  have b := powers ho 3
  have c := powers ho 4
  have d := powers hj 2
  have i := prod a.1 h₂
  have j := prod i.1 hj
  have e := prod a.1 hj
  have f := prod b.1 d.1
  have g := prod b.1 hj
  have h := prod c.1 d.1
  push_cast at a b d hu hv
  rw [mul_div_assoc] at hu hv
  refine ⟨j.1,?_,⟨?_,?_⟩,?_,?_,?_⟩
  · unfold I
    rw [mul_div_assoc]
    linarith only [hu,hv,h₁,i.2,j.2,a.2]
  · unfold II; linarith only [e.1.1,f.1.1]
  · unfold II; linarith only [e.1.2,f.1.2]
  · unfold II; rw [mul_div_assoc]; linarith only [hu,hv,e.2,f.2,a.2,b.2,d.2]
  · unfold III; linarith only [g.1.1,h.1.1]
  · unfold III; linarith only [g.1.2,h.1.2]
end Slice

end Radial
end Weyl

#print axioms Weyl.Radial.Slice.separate
#print axioms Weyl.Radial.Slice.prod
#print axioms Weyl.Radial.Slice.powers
#print axioms Weyl.Radial.Slice.factors
end SixBirdsBH.Singularity.MatchedSource
