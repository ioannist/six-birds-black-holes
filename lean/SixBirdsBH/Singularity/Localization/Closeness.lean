import SixBirdsBH.Singularity.Localization.Ladder

/-! Nearness in explicit squared Euclidean energy and squared Frobenius
energy. The all-vector response bound earns Euclidean operator closeness
without identifying Lean's default Matrix norm with a spectral norm. -/
noncomputable section
open scoped BigOperators Matrix Topology
namespace SixBirdsBH.Singularity.Localization
open SixBirdsQGGR Filter
open SixBirdsBH.Singularity.Completion.Model

theorem actual_source_vector_difference (j : Nat) :
    routeVector j true-routeVector j false=
      ((2*delta j/Real.sqrt (routeNormSq j) : ℝ) : ℂ) • needleVector j := by
  ext p
  simp [routeVector,normalizedRoute,rawRoute,broad,needleVector,
    Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_sub]
  ring

theorem actual_source_squared_distance (j : Nat) :
    energy (routeVector j true-routeVector j false)=
      4*(delta j)^2/((cellCount j : ℝ)+(delta j)^2) := by
  rw [actual_source_vector_difference,energy_smul,needle_vector_energy]
  simp only [Complex.normSq_ofReal,←pow_two]
  rw [div_pow,Real.sq_sqrt (le_of_lt (route_norm_sq_pos j))]
  unfold routeNormSq
  field_simp <;> ring

theorem actual_source_distance_delta (j : Nat) :
    energy (routeVector j true-routeVector j false)=4*(delta j)^3/(1+(delta j)^3) := by
  rw [actual_source_squared_distance]
  have hk : (cellCount j : ℝ)≠0 := by exact_mod_cast ne_of_gt (cellCount_pos j)
  have hd : (cellCount j : ℝ)+(delta j)^2≠0 := by
    have hp : (0 : ℝ)<cellCount j := by exact_mod_cast cellCount_pos j
    positivity
  unfold delta at *
  field_simp <;> ring

theorem same_source_routes_near :
    Tendsto (fun j => energy (routeVector (resolutionDepth j) true-
      routeVector (resolutionDepth j) false)) atTop (𝓝 0) := by
  simp_rw [actual_source_distance_delta]
  have hp := route_delta_limit.pow 3
  have hh := (hp.const_mul 4).div (tendsto_const_nhds.add hp) (by norm_num : (1 : ℝ)+0^3≠0)
  simpa using hh

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def frobeniusSquared (A : CMatrix I J) : ℝ := ∑i,energy (A i)

theorem frobenius_squared_nonnegative (A : CMatrix I J) : 0≤frobeniusSquared A :=
  Finset.sum_nonneg (fun i _ => energy_nonneg _)

/-- Every complex input direction is controlled by the explicit squared
Frobenius quantity. No default norm on matrices appears. -/
theorem actual_all_vector_response_bound (A : CMatrix I J) (v : J → ℂ) :
    energy (A*ᵥv)≤frobeniusSquared A*energy v := by
  calc
    _≤∑i,energy (A i)*energy v := Finset.sum_le_sum
      (fun i _ => complex_cauchy_squared (A i) v)
    _=frobeniusSquared A*energy v := by simp only [frobeniusSquared,Finset.sum_mul]

def routeProjectorDifference (j : Nat) : CMatrix (Sites j) (Sites j) :=
  frameProjector (routeFrame j true)-frameProjector (routeFrame j false)

theorem actual_projector_difference_entry (j : Nat) (p q : Sites j) :
    routeProjectorDifference j p q=
      ((delta j/((cellCount j : ℝ)+(delta j)^2)*(needle p+needle q) : ℝ) : ℂ) := by
  have hs := Real.sq_sqrt (le_of_lt (route_norm_sq_pos j))
  have he : normalizedRoute j true p*normalizedRoute j true q-
      normalizedRoute j false p*normalizedRoute j false q=
      delta j/((cellCount j : ℝ)+(delta j)^2)*(needle p+needle q) := by
    simp only [normalizedRoute,div_mul_div_comm,←pow_two,hs]
    simp [rawRoute,broad,routeNormSq]
    field_simp
    ring
  simpa [routeProjectorDifference,frameProjector,routeFrame,routeVector,
    Matrix.mul_apply,Matrix.conjTranspose_apply,←Complex.ofReal_mul,←Complex.ofReal_sub] using
    congrArg (fun x : ℝ => (x : ℂ)) he

theorem needle_pair_squared_sum (j : Nat) :
    (∑p : Sites j,∑q : Sites j,(needle p+needle q)^2)=8*(cellCount j : ℝ) := by
  have he (p q : Sites j) : (needle p+needle q)^2=
      (needle p)^2+2*needle p*needle q+(needle q)^2 := by ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,needle_sum,needle_sq_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  simp <;> ring

/-- Exact squared Frobenius/HS mismatch. The squared spectral/operator norm
is NOT assigned this value; the separate finite model has a spectral certificate. -/
theorem actual_projector_frobenius_squared (j : Nat) :
    frobeniusSquared (routeProjectorDifference j)=
      8*(cellCount j : ℝ)*(delta j)^2/((cellCount j : ℝ)+(delta j)^2)^2 := by
  simp only [frobeniusSquared,energy,actual_projector_difference_entry,Complex.normSq_ofReal,←pow_two,mul_pow]
  calc
    _=(delta j/((cellCount j : ℝ)+(delta j)^2))^2*
        (∑p : Sites j,∑q : Sites j,(needle p+needle q)^2) := by
      simp only [Finset.mul_sum]
    _=_ := by rw [needle_pair_squared_sum,div_pow];ring

theorem actual_projector_frobenius_delta (j : Nat) :
    frobeniusSquared (routeProjectorDifference j)=8*(delta j)^3/(1+(delta j)^3)^2 := by
  rw [actual_projector_frobenius_squared]
  have hk : (cellCount j : ℝ)≠0 := by exact_mod_cast ne_of_gt (cellCount_pos j)
  unfold delta
  field_simp <;> ring

theorem same_source_projector_frobenius_near :
    Tendsto (fun j => frobeniusSquared (routeProjectorDifference (resolutionDepth j))) atTop (𝓝 0) := by
  simp_rw [actual_projector_frobenius_delta]
  have hp := route_delta_limit.pow 3
  have hh := (hp.const_mul 8).div ((tendsto_const_nhds.add hp).pow 2)
    (by norm_num : ((1 : ℝ)+0^3)^2≠0)
  simpa using hh

/-- Uniform over ALL complex vectors at each growing dimension: the output
energy response tends to zero relative to the input energy. -/
theorem same_source_projector_uniform_response :
    ∀ε>0,∀ᶠj in atTop,∀v : Sites (resolutionDepth j) → ℂ,
      energy (routeProjectorDifference (resolutionDepth j)*ᵥv)≤ε*energy v := by
  intro ε hε
  have hh := (tendsto_order.mp same_source_projector_frobenius_near).2 ε hε
  filter_upwards [hh] with j hj v
  exact (actual_all_vector_response_bound _ v).trans
    (mul_le_mul_of_nonneg_right hj.le (energy_nonneg v))

end SixBirdsBH.Singularity.Localization
