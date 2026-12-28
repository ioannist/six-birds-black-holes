import SixBirdsBH.Singularity.MatchedSourceNorm

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

namespace Sphere
variable {W Z M a b c γ r s t R u D : ℝ} {E F : Form}
def joint (T : Form) := T 0 1 + alAngularTrace T / 2
def root (Z W : ℝ) := Real.sqrt (Z*W)
def quarter : Form := !![1,0,0,0;0,1,0,0;0,0,0,-1;0,0,1,0]

structure Bounds (W Z M a : ℝ) (T : Form) : Prop where
  pos : 0 ≤ a
  hh : Tᵀ = T
  kk : |T 0 0| ≤ a * W
  nn : |T 1 1| ≤ a * Z
  pressure : |joint T| ≤ a * M
  tf : ∀ i j, |alAnisotropy T i j| ≤ a * M
  k : ∀ j ∈ ({2,3} : Finset (Fin 4)), |T 0 j| ≤ a * W
  n : ∀ j ∈ ({2,3} : Finset (Fin 4)), |T 1 j| ≤ a * root Z W

theorem rotation (sym : Eᵀ = E) (h : quarterᵀ * E * quarter = E) :
    (∀ i j, alAnisotropy E i j = 0) ∧
    ∀ j ∈ ({2,3} : Finset (Fin 4)), E 0 j = 0 ∧ E 1 j = 0 := by
  have he (i j : Fin 4) := congrArg (fun T : Form => T i j) h
  have s : E 3 2 = E 2 3 := congrArg (fun T : Form => T 2 3) sym
  have r := he 2 2
  have t := he 2 3
  have a := he 0 2
  have b := he 0 3
  have c := he 1 2
  have d := he 1 3
  simp [quarter,Matrix.mul_apply,Fin.sum_univ_succ] at r t a b c d
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [alAnisotropy,alAngularTrace] <;> linarith
  · intro j hj
    simp at hj
    rcases hj with rfl|rfl <;> constructor <;> linarith

theorem homogeneous (ha : 0 ≤ a) (hw : 0 < W) (hm : 0 < M) (sym : Eᵀ = E)
    (h : quarterᵀ * E * quarter = E)
    (hk : |E 0 0| ≤ a*W) (hn : |E 1 1| ≤ a*Z) (hp : |joint E| ≤ a*M) :
    Bounds W Z M a E := by
  obtain ⟨ht,hv⟩ := rotation sym h
  refine ⟨ha,sym,hk,hn,hp,?_,?_,?_⟩
  · intro i j
    rw [ht,abs_zero]
    positivity
  · intro j hj
    rw [(hv j hj).1,abs_zero]
    positivity
  · intro j hj
    rw [(hv j hj).2,abs_zero]
    exact mul_nonneg ha (Real.sqrt_nonneg _)

theorem Bounds.reverse (h : Bounds W Z M a E) :
    Bounds W Z M a (rev nullMetric4D nullMetric4D E) := by
  generalize he : (nullMetric4D * E).trace/2 = v
  have rev' : rev nullMetric4D nullMetric4D E = E - v • nullMetric4D := by rw [rev,he]
  rw [rev']
  refine ⟨h.pos,?_,by simpa [nullMetric4D] using h.kk,by simpa [nullMetric4D] using h.nn,?_,?_,?_,?_⟩
  · rw [Matrix.transpose_sub,h.hh,Matrix.transpose_smul]
    rw [show nullMetric4Dᵀ = nullMetric4D by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl]
  · have eq : joint (E - v • nullMetric4D) = joint E := by
      simp [joint,alAngularTrace,nullMetric4D]; ring
    rw [eq]
    exact h.pressure
  · intro i j
    have eq : alAnisotropy (E - v • nullMetric4D) i j = alAnisotropy E i j := by
      fin_cases i <;> fin_cases j <;> simp [alAngularTrace,alAnisotropy,nullMetric4D] <;> ring
    rw [eq]
    exact h.tf i j
  · intro j hj
    have hh := h.k j hj
    simp at hj
    rcases hj with rfl|rfl <;> simpa [nullMetric4D] using hh
  · intro j hj
    have hh := h.n j hj
    simp at hj
    rcases hj with rfl|rfl <;> simpa [nullMetric4D] using hh
end Sphere

#print axioms Sphere.rotation
#print axioms Sphere.homogeneous
#print axioms Sphere.Bounds.reverse
end SixBirdsBH.Singularity.MatchedSource
