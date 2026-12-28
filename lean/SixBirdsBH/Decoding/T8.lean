import SixBirdsBH.Decoding.Surrogate.SharpnessAllN

/-! The original finite SPT6 APIs and an actual scaled three-slice return.
The dissimilarity below is independently declared; no decoder/resource or
geometric identification is assumed or concluded by these theorems. -/
noncomputable section
set_option maxHeartbeats 2000000
namespace SixBirdsBH.Decoding.T8
open SixBirdsBH.Decoding.SurrogatePackaging SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion

def rawValues (N : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0,N,8*N/3; N,0,N; 8*N/3,N,0]
def lineValues (N : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0,N,2*N; N,0,N; 2*N,N,0]
def flatValues (N : ℚ) (i j : Fin 3) : ℚ := if i=j then 0 else N

def threeSlice (N : ℚ) (hN : 0≤N) : Dissimilarity (Fin 3) where
  dist := rawValues N
  nonnegative i j := by
    fin_cases i <;> fin_cases j <;> norm_num [rawValues] <;> positivity
  symmetric i j := by fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl

def lineSlice (N : ℚ) (hN : 0≤N) : Dissimilarity (Fin 3) where
  dist := lineValues N
  nonnegative i j := by
    fin_cases i <;> fin_cases j <;> norm_num [lineValues] <;> positivity
  symmetric i j := by fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl

def flatSlice (N : ℚ) (hN : 0≤N) : Dissimilarity (Fin 3) where
  dist := flatValues N
  nonnegative i j := by by_cases h : i=j <;> simp [flatValues,h,hN]
  symmetric i j := by simp [flatValues,eq_comm]
  diagonal i := by simp [flatValues]

theorem line_triangle (N : ℚ) (hN : 0≤N) : TriangleLaw .additive (lineSlice N hN) := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [lineSlice,lineValues,combine] <;> nlinarith

theorem flat_triangle (N : ℚ) (hN : 0≤N) : TriangleLaw .bottleneck (flatSlice N hN) := by
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [flatSlice,flatValues,combine,max_eq_left hN,max_eq_right hN,hN]

theorem actual_additive_table (N : ℚ) (hN : 0≤N) :
    additive (threeSlice N hN)=lineSlice N hN := by
  apply Dissimilarity.ext
  intro i j
  apply le_antisymm
  · change distance .additive (threeSlice N hN) i j ≤ (lineSlice N hN).dist i j
    by_cases hij : i=j
    · subst j
      rw [distance_diagonal,(lineSlice N hN).diagonal]
    · have hw := distance_le_walk .additive (threeSlice N hN) i ([1,j] : List (Fin 3))
      change distance .additive (threeSlice N hN) i j ≤ _ at hw
      fin_cases i <;> fin_cases j <;>
        norm_num [threeSlice,rawValues,lineSlice,lineValues,cost,combine] at * <;> linarith
  · apply greatest .additive (threeSlice N hN) (lineSlice N hN) (line_triangle N hN)
    intro a b
    fin_cases a <;> fin_cases b <;>
      norm_num [threeSlice,rawValues,lineSlice,lineValues] <;> nlinarith

theorem actual_bottleneck_table (N : ℚ) (hN : 0≤N) :
    bottleneck (threeSlice N hN)=flatSlice N hN := by
  apply Dissimilarity.ext
  intro i j
  apply le_antisymm
  · change distance .bottleneck (threeSlice N hN) i j ≤ (flatSlice N hN).dist i j
    by_cases hij : i=j
    · subst j
      rw [distance_diagonal,(flatSlice N hN).diagonal]
    · have hw := distance_le_walk .bottleneck (threeSlice N hN) i ([1,j] : List (Fin 3))
      change distance .bottleneck (threeSlice N hN) i j ≤ _ at hw
      fin_cases i <;> fin_cases j <;>
        simp [threeSlice,rawValues,flatSlice,flatValues,cost,combine,max_eq_left hN,
          max_eq_right hN,hN] at * <;> linarith
  · apply greatest .bottleneck (threeSlice N hN) (flatSlice N hN) (flat_triangle N hN)
    intro a b
    fin_cases a <;> fin_cases b <;>
      norm_num [threeSlice,rawValues,flatSlice,flatValues] <;> nlinarith

theorem three_slice_endpoint (N : ℚ) (hN : 0≤N) :
    (bottleneck (threeSlice N hN)).dist 0 2=N ∧
    (additive (threeSlice N hN)).dist 0 2=2*N ∧
    (threeSlice N hN).dist 0 2=8*N/3 := by
  rw [actual_additive_table,actual_bottleneck_table]
  exact ⟨rfl,rfl,rfl⟩

theorem three_slice_strict (N : ℚ) (hN : 0<N) :
    (bottleneck (threeSlice N hN.le)).dist 0 2 <
      (additive (threeSlice N hN.le)).dist 0 2 ∧
    (additive (threeSlice N hN.le)).dist 0 2 < (threeSlice N hN.le).dist 0 2 := by
  obtain ⟨hb,ha,hr⟩ := three_slice_endpoint N hN.le
  rw [hb,ha,hr]
  constructor <;> nlinarith

/-- Same-carrier perturbations: actual endpoint constants one and two.
This is not an estimate across carriers or a stable choice of minimizing route. -/
theorem three_slice_stability (N : ℚ) (hN : 0≤N) (e : Dissimilarity (Fin 3))
    {κ : ℚ} (hκ : 0≤κ) (h : UniformBound (threeSlice N hN) e κ) :
    |N-(bottleneck e).dist 0 2|≤κ ∧
    |2*N-(additive e).dist 0 2|≤2*κ := by
  have hb := bottleneck_perturbation (threeSlice N hN) e hκ h 0 2
  have ha := additive_perturbation (threeSlice N hN) e hκ h 0 2
  rw [actual_bottleneck_table] at hb
  rw [actual_additive_table] at ha
  norm_num [flatSlice,flatValues,lineSlice,lineValues] at *
  exact ⟨hb,ha⟩

theorem zero_scale_control :
    (bottleneck (threeSlice 0 (by norm_num))).dist 0 2=0 ∧
    (additive (threeSlice 0 (by norm_num))).dist 0 2=0 ∧
    (threeSlice 0 (by norm_num)).dist 0 2=0 := by
  simpa using three_slice_endpoint 0 (by norm_num)

/-- The generic bottleneck constant one is attained, not only bounded. -/
theorem two_point_bottleneck_sharp :
    ∃ d e : Dissimilarity (Fin 2),UniformBound d e 1 ∧
      tableSup (bottleneck d) (bottleneck e)=1 := by
  refine ⟨sharpLine 2,sharpCut 2,sharp_input_bound 2,?_⟩
  have hd : TriangleLaw .bottleneck (sharpLine 2) := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [sharpLine,combine]
  have he : TriangleLaw .bottleneck (sharpCut 2) := by
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [sharpLine,sharpCut,combine]
  change tableSup (completion .bottleneck (sharpLine 2))
    (completion .bottleneck (sharpCut 2))=1
  rw [recovers .bottleneck (sharpLine 2) hd,recovers .bottleneck (sharpCut 2) he]
  apply le_antisymm (tableSup_le _ _ (by norm_num) (sharp_input_bound 2))
  have h := tableSup_bound (sharpLine 2) (sharpCut 2) (0 : Fin 2) 1
  norm_num [sharpLine,sharpCut] at h
  exact h

#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.erase_loops_exists
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.route_length_bound
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.distance_attained
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.distance_le_walk
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.completion_triangle
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.greatest
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.recovers_iff
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.idempotent
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.reflectionHomEquiv
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.extension_unique
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.completionMap_id
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.completionMap_comp
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.completion_monotone
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.completion_sandwich
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.bottleneck_perturbation
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.additive_perturbation
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.tableSup_subsingleton
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.SPT_T6_quantitative_completions
#print axioms SixBirdsBH.Decoding.SurrogatePackaging.PathCompletion.additive_all_n_sharp
#print axioms line_triangle
#print axioms flat_triangle
#print axioms actual_additive_table
#print axioms actual_bottleneck_table
#print axioms three_slice_endpoint
#print axioms three_slice_strict
#print axioms three_slice_stability
#print axioms zero_scale_control
#print axioms two_point_bottleneck_sharp
end SixBirdsBH.Decoding.T8
