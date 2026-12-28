import SixBirdsBH.Closure.Smoothness.RetimedProtected

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

open SixBirdsBH.Singularity.Retirement Filter Set Real
open scoped Topology
namespace Shield

def mix (z t : ℝ) := z+(1-z)*t
def mass (m z t d : ℝ) := (1-mix z t*d)*m
def rate (m z t t' d d' : ℝ) := m*(mix z t*d'+(1-z)*t'*d)

theorem legal {z t : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    mix z t ∈ Icc (0:ℝ) 1 := by
  refine ⟨add_nonneg hz.1 (mul_nonneg (sub_nonneg.mpr hz.2) ht.1),?_⟩
  unfold mix
  linarith [mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hz.2)]

theorem time {t d : ℝ → ℝ} {a b u : ℝ} (m z : ℝ)
    (ht : HasDerivAt t a u) (hd : HasDerivAt d b u) :
    HasDerivAt (fun v => mass m z (t v) (d v)) (-rate m z (t u) a (d u) b) u := by
  refine ((((ht.const_mul (1-z)).const_add z).mul hd).const_sub 1 |>.mul_const m).congr_deriv ?_
  unfold rate mix
  ring

theorem signs {m z t a d b : ℝ} (hm : 0 < m)
    (hz : z ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hd : d ∈ Icc (0:ℝ) (1/4)) (hb : 0 < b) :
    0 < mass m z t d ∧ mass m z t d ≤ m ∧ 0 ≤ rate m z t a d b ∧
    (z = 1 → rate m z t a d b = m*b ∧ 0 < rate m z t a d b) := by
  have hh := legal hz ht
  have hl := mul_nonneg hh.1 hd.1
  have hu := mul_le_mul hh.2 hd.2 hd.1 zero_le_one
  refine ⟨mul_pos (by linarith : 0 < 1-mix z t*d) hm,
    mul_le_of_le_one_left hm.le (by linarith),mul_nonneg hm.le
      (add_nonneg (mul_nonneg hh.1 hb.le)
        (mul_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) ha) hd.1)),?_⟩
  rintro rfl
  simp [rate,mix,mul_pos hm hb]

def radial (m n z w t d : ℝ) := (1-mix z t*d)*n - d*w*(1-t)*m
def twice (m n l z w v t d : ℝ) :=
  (1-mix z t*d)*l - 2*d*w*(1-t)*n - d*v*(1-t)*m

theorem jets {m n z w : ℝ → ℝ} {l v r : ℝ}
    (hm : HasDerivAt m (n r) r) (hn : HasDerivAt n l r)
    (hz : HasDerivAt z (w r) r) (hw : HasDerivAt w v r) (t d : ℝ) :
    HasDerivAt (fun x => mass (m x) (z x) t d) (radial (m r) (n r) (z r) (w r) t d) r ∧
    HasDerivAt (fun x => radial (m x) (n x) (z x) (w x) t d)
      (twice (m r) (n r) l (z r) (w r) v t d) r := by
  have h := ((hz.add ((hz.const_sub 1).mul_const t)).mul_const d).const_sub 1
  exact ⟨(h.mul hm).congr_deriv (by simp only [radial,mix,Pi.add_apply]; ring),
    ((h.mul hn).sub (((hw.const_mul d).mul_const (1-t)).mul hm)).congr_deriv
      (by simp only [twice,mix,Pi.add_apply]; ring)⟩

theorem split (m n l z w v t d r : ℝ) :
    2*radial m n z w t d-r*twice m n l z w v t d =
      (1-mix z t*d)*(2*n-r*l)+2*d*(w*(1-t))*(r*n-m)+d*r*(v*(1-t))*m := by
  unfold radial twice
  ring

end Shield

#print axioms Shield.legal
#print axioms Shield.time
#print axioms Shield.signs
#print axioms Shield.jets
#print axioms Shield.split
end SixBirdsBH.Closure.Smoothness.NarrowStation
