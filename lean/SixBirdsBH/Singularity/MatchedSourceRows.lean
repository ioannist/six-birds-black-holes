import SixBirdsBH.Singularity.MatchedSourcePlane

noncomputable section
namespace SixBirdsBH.Singularity.MatchedSource
open scoped Matrix BigOperators Topology
open MatchedHistory MatchedHistoryCoframeAndStock Filter Set
set_option maxHeartbeats 1300000

variable {w z X Z γ u a b t q : ℝ} {E : Form}

def weight (w z γ : ℝ) := w + γ * Real.sqrt (w*z) / 2

/-- Two independent positive radial lower scales. P7 may use any
γ on the ordinary step; the weaker angular price of P8–10 is used
only at full pressure. All bounds are on actual tensor components.
u and a are Ric(K,N) and the common spherical angular Ricci entry. -/
structure Exterior (w z γ u a : ℝ) (E : Form) : Prop where
  hw : 0 < w
  hz : 0 < z
  hg : 0 ≤ γ
  hg' : γ ≤ 1
  geom : 2*w ≤ a + u
  sym : Eᵀ = E
  scalar : |E 0 1 + alAngularTrace E / 2| ≤ weight w z γ / 8
  tf : ∀ i j, |alAnisotropy E i j| ≤ weight w z γ / 8
  k : E 0 2 ^ 2 + E 0 3 ^ 2 ≤ w^2/16
  n : E 1 2 ^ 2 + E 1 3 ^ 2 ≤ z*w/16

theorem floor (h : Exterior w z γ u a E) (hx : w ≤ X) (hz : z ≤ Z) :
    0 < weight w z γ ∧ 7 * weight w z γ / 8 ≤ alPressure X Z γ u a E := by
  have hw := h.hw
  have hg := h.hg
  have hl : 0 ≤ X := (hw.le.trans hx)
  have he : Real.sqrt (w*z) ≤ Real.sqrt (X*Z) :=
    Real.sqrt_le_sqrt (mul_le_mul hx hz h.hz.le hl)
  have hp := (abs_le.mp h.scalar).2
  unfold weight at hp ⊢
  unfold alPressure
  exact ⟨by positivity,by linarith only [h.geom,hp,hw,mul_le_mul_of_nonneg_left he hg]⟩

theorem strict (h : Exterior w z γ u a E) (hx : w ≤ X) (hz : z ≤ Z) (y : Plane) (hy : y ≠ 0) :
    let M := alMixed X Z u a E
    2 * (dotProduct (M 0) y ^ 2 / X + dotProduct (M 1) y ^ 2 / Z) <
      dotProduct y (alAngularBlock X Z γ u a E *ᵥ y) := by
  intro M
  obtain ⟨hp,hq⟩ := floor h hx hz
  have hw : w ≤ weight w z γ := le_add_of_nonneg_right
    (div_nonneg (mul_nonneg h.hg (Real.sqrt_nonneg _)) (by norm_num))
  have hk : dotProduct (M 0) (M 0) ≤ X * weight w z γ / 16 := by
    have hh := h.k.trans (show w^2/16 ≤ X * weight w z γ / 16 from
      by rw [sq]; exact div_le_div_of_nonneg_right (mul_le_mul hx hw h.hw.le
        (h.hw.le.trans hx)) (by norm_num))
    simpa [dotProduct,Fin.sum_univ_two,M,alMixed,alOriginal,alGeometry,sq] using hh
  have hn : dotProduct (M 1) (M 1) ≤ Z * weight w z γ / 16 := by
    have hh := h.n.trans (div_le_div_of_nonneg_right (mul_le_mul hz hw h.hw.le
      (h.hz.le.trans hz)) (show (0:ℝ) ≤ 16 by norm_num))
    simpa [dotProduct,Fin.sum_univ_two,M,alMixed,alOriginal,alGeometry,sq] using hh
  apply lt_of_lt_of_le _ (angular _ hq _ hp.le h.tf y hy)
  linarith only [transverse y (h.hw.trans_le hx) hk, transverse y (h.hz.trans_le hz) hn,
    mul_pos hp (size y hy)]

theorem scaled (h : Exterior w z γ u a E) (hx : w ≤ X) (hz : z ≤ Z) :
    ∀ v : Vec, v ≠ 0 → 0 < dotProduct v (alNormalizedBlock X Z γ u a E *ᵥ v) :=
  (al_nonspherical_coframe_block_and_schur_positivity X Z γ u a E
    (h.hw.trans_le hx) (h.hz.trans_le hz) h.hg h.hg' h.sym).2.2.2.2.2.2.2.2.2
    (strict h hx hz)

#print axioms floor
#print axioms strict
#print axioms scaled
end SixBirdsBH.Singularity.MatchedSource
