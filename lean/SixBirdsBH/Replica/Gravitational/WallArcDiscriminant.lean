import SixBirdsBH.Replica.Gravitational.WallArcJacobian

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

variable {v V : ℝ → ℝ} {D : ℕ} {l r t : ℝ}

def factors (v : ℝ → ℝ) (t : ℝ) (x : Fin D → ℝ) :=
  ∏ p : Fin D × Fin D, factor v t (x p.2) (x p.1)

theorem Field.full_square (h : Field l r v) (hp : Positive l r v t) (x : Fin D → ℝ)
    (hx : x ∈ bohrOrderedSpectrum D l r) :
    |(jacobian v t x).det| * bohrRawVandermonde (move v t x) =
      factors v t x * bohrRawVandermonde x := by
  let s := (Finset.univ : Finset (Fin D))
  let p (i : Fin D × Fin D) := factor v t (x i.2) (x i.1)
  have he : factors v t x =
      (∏ i, factor v t (x i) (x i)) * ∏ i ∈ s.offDiag, p i := by
    have hu : (Finset.univ : Finset (Fin D × Fin D)) = s.diag ∪ s.offDiag := by
      rw [Finset.diag_union_offDiag]
      simp [s]
    change (∏ i, p i) = _
    rw [hu,Finset.prod_union (Finset.disjoint_diag_offDiag s),Finset.prod_diag]
  have hh : bohrRawVandermonde (move v t x) =
      (∏ i ∈ s.offDiag, p i) * bohrRawVandermonde x := by
    unfold bohrRawVandermonde
    rw [←Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold move p
    rw [h.difference,abs_mul,abs_of_pos (hp _ (hx.2 _) _ (hx.2 _))]
  have hn := Finset.prod_pos (s := s)
    (f := fun i => factor v t (x i) (x i)) fun i _ => hp _ (hx.2 i) _ (hx.2 i)
  rw [jacobian_det,abs_of_pos hn,hh,he,mul_assoc]

def shifted (V v : ℝ → ℝ) (t : ℝ) (x : Fin D → ℝ) :=
  factors v t x * Real.exp (-(D:ℝ) * ∑ i, V (walk v t (x i))) * bohrRawVandermonde x

theorem Field.constant_mass (h : Field l r v) (hp : Positive l r v t)
    (D : ℕ) (V : ℝ → ℝ) :
    (∫ x in bohrOrderedSpectrum D l r, shifted V v t x) =
      ∫ x in bohrOrderedSpectrum D l r, bohrRawDensityWeight V x := by
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    (bohrOrderedSpectrum_measurable D l r)
    (fun x _ => (derivative h.regular t x).hasFDerivWithinAt)
    (h.injection hp) (bohrRawDensityWeight V)
  rw [h.domain hp] at he
  rw [he]
  refine setIntegral_congr_fun (bohrOrderedSpectrum_measurable _ _ _) fun x hx => ?_
  rw [smul_eq_mul,bohrRawDensityWeight,mul_left_comm,h.full_square hp x hx]
  unfold shifted move
  ring

#print axioms factors
#print axioms Field.full_square
#print axioms shifted
#print axioms Field.constant_mass
end SixBirdsBH.Replica.Gravitational.WallInverse
