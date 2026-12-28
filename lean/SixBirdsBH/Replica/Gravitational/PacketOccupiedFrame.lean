import SixBirdsBH.Replica.Gravitational.PacketJointScore
/-! Exact transport from the realized spectral list. The frame is
normalized only on the classical event. There is no inverse on failed
draws and no polar replacement of the actual finite pulse program. -/
noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Replica.Gravitational.PacketCircuit
open SixBirdsQGGR Evaporation EulerGaussianReceiver
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1500000

open CanonicalFormationBall CanonicalPacketFrame EulerRayJets Matrix
open scoped Matrix.Norms.L2Operator

namespace Realized

def normalize (r : R) : CMatrix Rows Rows :=
  diagonal (fun i => ((Real.sqrt (r i))⁻¹ : ℝ))

theorem occupied {κ g T : ℝ} (hk : 0 < κ) (hg : 0 < g) {z : Prior}
    (hz : z ∈ accepts κ g T) :
    let F := physicalFrame (N:=8) κ z.1
    let r : R := weights κ z.1
    let V := F * normalize r
    IsEncoding V ∧ V * squareFrame r = F := by
  intro F r V
  have hp (i : Rows) : 0 < r i := by
    have hu : 0 ≤ r i := mul_nonneg (inv_nonneg.mpr hk.le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    apply lt_of_le_of_ne hu
    intro he
    have hem := zero_row hg T i (show weights κ z.1 i = 0 from he.symm)
    exact Set.notMem_empty z.2 (hem ▸ (show z.2 ∈ formation r g T from hz))
  have hs (i : Rows) : (Real.sqrt (r i) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hp i)).ne'
  constructor
  · unfold IsEncoding V
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Fᴴ,
      show Fᴴ * F = diagonal (fun i => (r i : ℂ)) from physical_gram hk z.1]
    simp only [normalize,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    have he : (Real.sqrt (r i) : ℂ)^2 = (r i : ℂ) := by
      exact_mod_cast Real.sq_sqrt (hp i).le
    simp [← he]
    field_simp [hs i]
  · have hn : normalize r * squareFrame r = 1 := by
      rw [normalize,squareFrame,diagonal_mul_diagonal,← diagonal_one]
      congr 1
      funext i
      simp [hs i]
    rw [show V = F * normalize r from rfl,Matrix.mul_assoc,hn,Matrix.mul_one]

def raw (x : Draw) : Physical := fun i j => x (i,j)

theorem weighted_columns (s : Side) (x : Draw) (r : R) :
    columns s (weighted r x) = squareFrame r * columns s (raw x) := by
  ext i j
  rw [squareFrame, diagonal_mul]
  cases s <;> cases j <;> simp [columns,raw,weighted]

variable {J : Type} [Fintype J] [DecidableEq J]

abbrev Body (J : Type) := Cols ⊕ J

def chart (V : CMatrix J Rows) : CMatrix (Body J) Carrier :=
  fromBlocks 1 0 0 V

omit [DecidableEq J] in theorem chart_isometry {V : CMatrix J Rows} (hV : IsEncoding V) : IsEncoding (chart V) := by
  simp [IsEncoding,chart,fromBlocks_conjTranspose,fromBlocks_multiply,
    show Vᴴ * V = 1 from hV,fromBlocks_one]

def activated (s : Side) (F : CMatrix J Rows) (x : Draw) :
    CMatrix (Body J) (Body J) :=
  let G := F * columns s (raw x)
  fromBlocks 0 Gᴴ G 0

def grading (J : Type) [DecidableEq J] : CMatrix (Body J) (Body J) :=
  fromBlocks 1 0 0 (-1)

omit [DecidableEq J] in theorem active_block {F V : CMatrix J Rows} {r : R} (hV : IsEncoding V)
    (h : V * squareFrame r = F) (s : Side) (x : Draw) :
    activated s F x * chart V = chart V * native s (weighted r x) := by
  have eq : F * columns s (raw x) = V * columns s (weighted r x) := by
    rw [weighted_columns, ← Matrix.mul_assoc,h]
  simp [activated,chart,native,fromBlocks_multiply,eq,Matrix.mul_assoc,
    show Vᴴ * V = 1 from hV]

theorem phase_block (V : CMatrix J Rows) :
    grading J * chart V = chart V * grade := by
  simp [grading,chart,grade,fromBlocks_multiply]

theorem exp_intertwines {I L : Type} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
    (A : CMatrix L L) (B : CMatrix I I) (V : CMatrix L I) (h : A * V = V * B) (a : ℂ) :
    NormedSpace.exp (a • A) * V = V * NormedSpace.exp (a • B) := by
  have hp (n : ℕ) : (a • A)^n * V = V * (a • B)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,pow_succ (a • B),Matrix.mul_assoc,Matrix.smul_mul,h,
        ← Matrix.mul_smul,← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have u := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (a • A)
  have v := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (a • B)
  have hu := (continuous_id.matrix_mul (continuous_const (y:=V))).tendsto _ |>.comp u
  have hv := ((continuous_const (y:=V)).matrix_mul continuous_id).tendsto _ |>.comp v
  refine tendsto_nhds_unique hu ?_
  convert hv using 1
  funext t
  simp only [Function.comp_apply,id_eq,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,hp]

def physical (s : Side) (F : CMatrix J Rows) (x : Draw) :
    List Pulse → CMatrix (Body J) (Body J)
  | [] => 1
  | .transfer t :: rest => physical s F x rest *
      NormedSpace.exp (((-t:ℂ)*Complex.I) • activated s F x)
  | .phase t :: rest => physical s F x rest *
      NormedSpace.exp (((-t:ℂ)*Complex.I) • grading J)

theorem word_transport {F V : CMatrix J Rows} {r : R} (hV : IsEncoding V)
    (h : V * squareFrame r = F) (s : Side) (x : Draw) (p : List Pulse) :
    physical s F x p * chart V = chart V * (word s p).run (weighted r x) := by
  induction p with
  | nil => simp [physical,word,Circuit.idle]
  | cons a p ih =>
    cases a with
    | transfer t =>
      simp only [physical,word,Circuit.thenDo,Circuit.expGate]
      rw [Matrix.mul_assoc,exp_intertwines _ _ _ (active_block hV h s x),
        ← Matrix.mul_assoc,ih,Matrix.mul_assoc]
    | phase t =>
      simp only [physical,word,Circuit.thenDo,Circuit.expGate]
      rw [Matrix.mul_assoc,exp_intertwines _ _ _ (phase_block V),
        ← Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem physical_unitary (s : Side) (F : CMatrix J Rows) (x : Draw) (p : List Pulse) :
    physical s F x p ∈ Matrix.unitaryGroup (Body J) ℂ := by
  have ha : (activated s F x).IsHermitian := by
    simp [activated,IsHermitian,fromBlocks_conjTranspose]
  have hg : (grading J).IsHermitian := by simp [grading,IsHermitian,fromBlocks_conjTranspose]
  have hu (A : CMatrix (Body J) (Body J)) (he : A.IsHermitian) (t : ℝ) :
      NormedSpace.exp (((-t:ℂ)*Complex.I) • A) ∈ Matrix.unitaryGroup (Body J) ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr ((Circuit.expGate (fun _ => A) (fun _ => he)
      continuous_const t).iso 0)
  induction p with
  | nil => exact one_mem _
  | cons a p ih =>
    cases a with
    | transfer t => exact mul_mem ih (hu _ ha t)
    | phase t => exact mul_mem ih (hu _ hg t)

theorem back_transport {F V : CMatrix J Rows} {r : R} (hV : IsEncoding V)
    (h : V * squareFrame r = F) (s : Side) (x : Draw) (p : List Pulse) :
    (physical s F x p)ᴴ * chart V = chart V * ((word s p).run (weighted r x))ᴴ := by
  have he := Matrix.mem_unitaryGroup_iff'.mp (physical_unitary s F x p)
  have hc := Matrix.mem_unitaryGroup_iff.mp ((complete_word s p).2 (weighted r x))
  simp only [Matrix.star_eq_conjTranspose] at he hc
  calc
    _ = (physical s F x p)ᴴ * (chart V * ((word s p).run (weighted r x) *
        ((word s p).run (weighted r x))ᴴ)) := by rw [hc, Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc (chart V),← word_transport hV h,← Matrix.mul_assoc,
        ← Matrix.mul_assoc, he,Matrix.one_mul]

#print axioms word_transport
#print axioms physical_unitary
#print axioms back_transport

#print axioms occupied
#print axioms weighted_columns
#print axioms chart_isometry
#print axioms active_block
#print axioms phase_block
#print axioms exp_intertwines

end Realized
end SixBirdsBH.Replica.Gravitational.PacketCircuit
