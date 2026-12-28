import SixBirdsBH.Singularity.Completion.History

/-! Actual finite normalized densities and one source-independent Hermitian
population observable. These returns concern every finite resolution and do
NOT turn the zero product-limit vector data into a quantum state or channel. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Singularity.Completion.Model
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Singularity.Localization

section DiagonalTrace
variable {I : Type} [Fintype I] [DecidableEq I]

theorem real_vector_unit_complex (v : I → ℝ) (hv : (∑i,(v i)^2)=1) :
    (∑i,(v i : ℂ)*star (v i : ℂ))=1 := by
  have h := congrArg (fun x : ℝ => (x : ℂ)) hv
  simpa [Complex.ofReal_sum,Complex.ofReal_pow,pow_two] using h

def realDensity (v : I → ℝ) (hv : (∑i,(v i)^2)=1) : Density I :=
  Density.pure (fun i => (v i : ℂ)) (real_vector_unit_complex v hv)

theorem real_pure_diagonal_trace (v : I → ℝ) (hv : (∑i,(v i)^2)=1)
    (d : I → ℝ) :
    (Matrix.trace ((realDensity v hv).matrix*Matrix.diagonal (fun i => (d i : ℂ)))).re=
      ∑i,(v i)^2*d i := by
  simp [realDensity,Density.pure,Matrix.trace,Matrix.mul_diagonal,Matrix.vecMulVec,pow_two]

theorem real_pure_two_population (v : I → ℝ) (hv : (∑i,(v i)^2)=1)
    (a b : I) (hab : a≠b) (c : ℝ) :
    (Matrix.trace ((realDensity v hv).matrix*Matrix.diagonal
      (fun i => (((if i=a then c else if i=b then -c else 0) : ℝ) : ℂ)))).re=
      c*((v a)^2-(v b)^2) := by
  rw [real_pure_diagonal_trace]
  have hd (i : I) : (v i)^2*(if i=a then c else if i=b then -c else 0)=
      (if i=a then c*(v a)^2 else 0)+(if i=b then -c*(v b)^2 else 0) := by
    by_cases ha : i=a <;> by_cases hb : i=b <;> simp_all <;> ring
  simp_rw [hd]
  rw [Finset.sum_add_distrib]
  simp
  ring
end DiagonalTrace

/-- The SAME normalizedRoute used by the native localization/route theorem. -/
def routeDensity (j : Nat) (plus : Bool) : Density (Sites (resolutionDepth j)) :=
  realDensity (normalizedRoute (resolutionDepth j) plus)
    (normalized_route_unit_norm (resolutionDepth j) plus)

def smoothSite (j : Nat) : Sites (resolutionDepth j) :=
  (⟨1,by have h := shifted_cell_count_lower j;omega⟩,0)

def smoothVector (j : Nat) (p : Sites (resolutionDepth j)) : ℝ :=
  if p=smoothSite j then 1 else 0

theorem smooth_vector_unit_norm (j : Nat) : (∑p,(smoothVector j p)^2)=1 := by
  simp [smoothVector]

def smoothDensity (j : Nat) : Density (Sites (resolutionDepth j)) :=
  realDensity (smoothVector j) (smooth_vector_unit_norm j)

theorem smooth_site_chart (j : Nat) : (siteChart (resolutionDepth j) (smoothSite j)).val=2 := by
  simp [site_chart_value,smoothSite]

theorem smooth_vector_actual_chart (j : Nat) (p : Sites (resolutionDepth j)) :
    smoothField (siteChart (resolutionDepth j) p).val=smoothVector j p := by
  have he : (siteChart (resolutionDepth j) p).val=2 ↔ p=smoothSite j := by
    constructor
    · intro h
      apply (siteChart (resolutionDepth j)).injective
      apply Fin.ext
      exact h.trans (smooth_site_chart j).symm
    · rintro rfl
      exact smooth_site_chart j
  simp [smoothField,smoothVector,he]

/-- One independently declared finite Hamiltonian-like readout, diagonal with
real eigenvalues c,-c,0,... . It is not calibrated as geometric curvature. -/
def populationObservable (j : Nat) : CMatrix (Sites (resolutionDepth j)) (Sites (resolutionDepth j)) :=
  Matrix.diagonal (fun p => ((if p=(0,0) then populationWeight j
    else if p=(0,1) then -populationWeight j else 0) : ℝ) : Sites (resolutionDepth j) → ℂ)

theorem population_observable_hermitian (j : Nat) : (populationObservable j).IsHermitian := by
  apply Matrix.isHermitian_diagonal_iff.mpr
  intro p
  simp [isSelfAdjoint_iff]

theorem route_density_observable_return (j : Nat) (plus : Bool) :
    (Matrix.trace ((routeDensity j plus).matrix*populationObservable j)).re=
      if plus then 1 else -1 := by
  have hh : ((0,0) : Sites (resolutionDepth j))≠(0,1) := by
    intro he
    have h := congrArg (fun p : Sites (resolutionDepth j) => p.2.val) he
    norm_num at h
  rw [show (Matrix.trace ((routeDensity j plus).matrix*populationObservable j)).re=
    populationWeight j*((normalizedRoute (resolutionDepth j) plus (0,0))^2-
      (normalizedRoute (resolutionDepth j) plus (0,1))^2) from
    real_pure_two_population _ _ (0,0) (0,1) hh (populationWeight j)]
  exact first_cell_population_contrast (resolutionDepth j) plus

theorem smooth_density_observable_return (j : Nat) :
    (Matrix.trace ((smoothDensity j).matrix*populationObservable j)).re=0 := by
  have hh : ((0,0) : Sites (resolutionDepth j))≠(0,1) := by
    intro he
    have h := congrArg (fun p : Sites (resolutionDepth j) => p.2.val) he
    norm_num at h
  rw [show (Matrix.trace ((smoothDensity j).matrix*populationObservable j)).re=
    populationWeight j*((smoothVector j (0,0))^2-(smoothVector j (0,1))^2) from
    real_pure_two_population _ _ (0,0) (0,1) hh (populationWeight j)]
  have ha : ((0,0) : Sites (resolutionDepth j))≠smoothSite j := by
    intro he
    have h := congrArg (fun p : Sites (resolutionDepth j) => p.1.val) he
    norm_num [smoothSite] at h
  have hb : ((0,1) : Sites (resolutionDepth j))≠smoothSite j := by
    intro he
    have h := congrArg (fun p : Sites (resolutionDepth j) => p.1.val) he
    norm_num [smoothSite] at h
  simp [smoothVector,ha,hb]

def finiteDensity (p : Process) (j : Nat) : Density (Sites (resolutionDepth j)) :=
  match p with
  | .smooth => smoothDensity j
  | .plus => routeDensity j true
  | .minus => routeDensity j false

/-- Actual complex density/observable expectation equals the trajectory target
probe for EVERY process and EVERY finite resolution, with no target-label input. -/
theorem actual_density_signature_return (p : Process) (j : Nat) :
    (Matrix.trace ((finiteDensity p j).matrix*populationObservable j)).re=populationProbe p j := by
  cases p
  · rw [population_probe_return]
    exact smooth_density_observable_return j
  · rw [population_probe_return]
    exact route_density_observable_return j true
  · rw [population_probe_return]
    exact route_density_observable_return j false

end SixBirdsBH.Singularity.Completion.Model
