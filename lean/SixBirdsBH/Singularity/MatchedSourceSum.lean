import SixBirdsBH.Singularity.MatchedSourceRotation

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Sphere
variable {W Z M a b c γ r s t R u D : ℝ} {E F : Form}

theorem Bounds.add (e : Bounds W Z M a E) (f : Bounds W Z M b F) :
    Bounds W Z M (a+b) (E+F) := by
  have pair {x y w : ℝ} (h : |x| ≤ a*w) (k : |y| ≤ b*w) : |x+y| ≤ (a+b)*w := by
    rw [add_mul]
    exact (abs_add_le x y).trans (add_le_add h k)
  refine ⟨add_nonneg e.pos f.pos,by rw [Matrix.transpose_add,e.hh,f.hh],
    pair e.kk f.kk,pair e.nn f.nn,?_,?_,fun j hj => pair (e.k j hj) (f.k j hj),
    fun j hj => pair (e.n j hj) (f.n j hj)⟩
  · rw [show joint (E+F) = joint E+joint F by simp [joint,alAngularTrace];ring]
    exact pair e.pressure f.pressure
  · intro i j
    rw [show alAnisotropy (E+F) i j = alAnisotropy E i j + alAnisotropy F i j by
      fin_cases i <;> fin_cases j <;> simp [alAnisotropy,alAngularTrace] <;> ring]
    exact pair (e.tf i j) (f.tf i j)

theorem Bounds.zero (W Z M : ℝ) : Bounds W Z M 0 0 := by
  constructor <;> simp [joint,alAnisotropy,alAngularTrace]

theorem Bounds.sum {ι : Type*} (T : ι → Form) (u : ι → ℝ)
    (h : ∀ i, Bounds W Z M (u i) (T i)) (S : Finset ι) :
    Bounds W Z M (∑ i ∈ S, u i) (∑ i ∈ S, T i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero W Z M
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

/-- Two transverse vectors in the true null frame, *before*
eliminating the radial block. Their normalized square sum is the
quantity in (1765). -/
def sides (T : Form) (i : Fin 4) := T i 2 ^ 2 + T i 3 ^ 2

theorem transverse (hw : 0 < W) (hz : 0 < Z) (ha : 0 ≤ a)
    (h : sides E 0 / W + sides E 1 / Z ≤ a^2 * W) :
    (∀ j ∈ ({2,3} : Finset (Fin 4)), |E 0 j| ≤ a * W) ∧
    (∀ j ∈ ({2,3} : Finset (Fin 4)), |E 1 j| ≤ a * root Z W) := by
  have t (i : Fin 4) : 0 ≤ sides E i := by unfold sides; positivity
  have s (i j : Fin 4) (hj : j ∈ ({2,3} : Finset (Fin 4))) : E i j ^ 2 ≤ sides E i := by
    simp at hj
    rcases hj with rfl|rfl <;> unfold sides <;> nlinarith [sq_nonneg (E i 2),sq_nonneg (E i 3)]
  constructor
  · have hc : sides E 0 / W ≤ a^2*W := by linarith [div_nonneg (t 1) hz.le]
    intro j hj
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow]
    linarith only [s 0 j hj,(div_le_iff₀ hw).mp hc]
  · have hc : sides E 1 / Z ≤ a^2*W := by linarith [div_nonneg (t 0) hw.le]
    intro j hj
    unfold root
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [s 1 j hj,(div_le_iff₀ hz).mp hc]

theorem apparatus (hw : 0 < W) (hz : 0 < Z) (ha : 0 ≤ a)
    (sym : Eᵀ = E) (hk : |E 0 0| ≤ a*W) (hn : |E 1 1| ≤ a*Z)
    (hp : |joint E| ≤ a*M) (ht : ∀ i j, |alAnisotropy E i j| ≤ a*M)
    (hv : sides E 0 / W + sides E 1 / Z ≤ a^2 * W) : Bounds W Z M a E :=
  ⟨ha,sym,hk,hn,hp,ht,(transverse hw hz ha hv).1,(transverse hw hz ha hv).2⟩
end Sphere

#print axioms Sphere.Bounds.add
#print axioms Sphere.Bounds.zero
#print axioms Sphere.Bounds.sum
#print axioms Sphere.transverse
#print axioms Sphere.apparatus
end SixBirdsBH.Singularity.MatchedSource
