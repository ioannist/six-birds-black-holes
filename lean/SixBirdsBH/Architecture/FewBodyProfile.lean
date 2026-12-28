import SixBirdsBH.Architecture.ProbabilityPrecision
import SixBirdsBH.Decoding.AncillasOutputs
import SixBirdsBH.Instruments.Projective

noncomputable section
namespace SixBirdsBH.Architecture
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The actual selected-radiation partial-trace channel, with no hidden wires
adjoined and no access to the original interior/environment state. -/
def fewBodyDensity (A : Finset W) (ρ : Density (Basis W)) : Density (Basis (Selected A)) :=
  (outputFamily A).apply ρ

theorem few_body_density_return (A : Finset W) (ρ : Density (Basis W)) :
    fewBodyDensity A ρ=(ρ.reindex (outputChart A)).marginalRight := by
  apply density_ext
  exact traceFamily_map (outputChart A) ρ.matrix

theorem local_tomography_projective_tensor {V : Type*} [Fintype V] [DecidableEq V]
    (s : V → Fin 4) (h : Basis V) :
    (tomographyPOVM s).effect h*(tomographyPOVM s).effect h=(tomographyPOVM s).effect h := by
  change FiniteTensor.matrix _*FiniteTensor.matrix _=FiniteTensor.matrix _
  rw [← FiniteTensor.matrix_mul]
  congr 1
  funext w
  exact local_tomography_projective (s w) (h w)

def LocalProbe (W : Type*) [Fintype W] [DecidableEq W] (k : ℕ) :=
  (A : {A : Finset W // A.card≤k}) × ((Selected A.val → Fin 4) × Basis (Selected A.val))

instance localProbeFintype (k : ℕ) : Fintype (LocalProbe W k) := by
  unfold LocalProbe
  infer_instance
instance localProbeDecidable (k : ℕ) : DecidableEq (LocalProbe W k) := Classical.decEq _

def localProbeProbability {k : ℕ} (p : LocalProbe W k) (ρ : Density (Basis W)) : ℝ :=
  outcomeProbability (tomographyPOVM p.2.1) p.2.2 (fewBodyDensity p.1.val ρ)

theorem local_probe_probability_bounds {k : ℕ} (p : LocalProbe W k) (ρ : Density (Basis W)) :
    0≤localProbeProbability p ρ ∧ localProbeProbability p ρ≤1 := by
  let M := luders (tomographyPOVM p.2.1) (local_tomography_projective_tensor p.2.1)
  have he : localProbeProbability p ρ=M.probability p.2.2 (fewBodyDensity p.1.val ρ) := by
    rw [luders_probability]
    rfl
  rw [he]
  exact ⟨M.probability_nonnegative _ _,M.probability_le_one _ _⟩

def localProfile (k N : ℕ) (ρ : Density (Basis W)) : LocalProbe W k → Fin (N+1) :=
  fun p => probabilityBin N (localProbeProbability p ρ)

theorem local_profile_probability_error {k N : ℕ} (hN : 0<N)
    (ρ : Density (Basis W)) (p : LocalProbe W k) :
    0≤localProbeProbability p ρ-binValue (localProfile k N ρ p) ∧
      localProbeProbability p ρ-binValue (localProfile k N ρ p)<1/(N : ℝ) :=
  probability_bin_error N hN _ (local_probe_probability_bounds p ρ).1 (local_probe_probability_bounds p ρ).2

theorem same_local_profile_probability_close {k N : ℕ} (hN : 0<N)
    (ρ σ : Density (Basis W)) (he : localProfile k N ρ=localProfile k N σ) (p : LocalProbe W k) :
    |localProbeProbability p ρ-localProbeProbability p σ|<1/(N : ℝ) := by
  exact same_bin_probability_close N hN _ _ (local_probe_probability_bounds p ρ).1
    (local_probe_probability_bounds p ρ).2 (local_probe_probability_bounds p σ).1
      (local_probe_probability_bounds p σ).2 (congrFun he p)

end SixBirdsBH.Architecture
