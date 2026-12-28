import SixBirdsBH.Replica.Gravitational.WallWidthBare

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.WallInverse
open Filter MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal Topology Interval
set_option maxHeartbeats 650000

open BohrThermalEmissionContinuumReturn BohrBeyEquilibrium BohrSpectralQuantiles
variable {lam b₀ B R x y z S K A L m a c t J : ℝ} (hl : 0 < lam) (h₀ : 0 < b₀)
variable {d : ℕ} {X Y : Fin d → ℝ}

open Joint Matrix SoftClock SixBirdsBH.Replica.Scrambling
open scoped Matrix Matrix.Norms.L2Operator
local instance {I : Type*} : MeasurableSpace (Matrix I I ℂ) := borel _
local instance {I : Type*} : BorelSpace (Matrix I I ℂ) := ⟨rfl⟩
variable {C : Type*} [Fintype C] [DecidableEq C] {j : ℕ} {M : ℝ}
variable (p : Tags) (P : ℕ → ℝ → ℝ → ℝ) (X Y : Fin d → ℝ)
variable (s : Fin d → C) (Q : Matrix (Fin d) (Fin d) ℂ)

variable {W : Type*} [MeasurableSpace W]
variable {U V : W → ℝ} {raw chart : W → Fin d → ℝ}
variable {q0 : W → Matrix (Fin d) (Fin d) ℂ}
variable (hr : Measurable raw) (hy : Measurable chart) (hq : Measurable q0)
variable (hP : ∀ n, Measurable (Function.uncurry (P n)))
variable (h₁ : Measurable p.χ₁) (h₂ : Measurable p.χ₂)

theorem block_cont :
    Continuous (asBlocks s) := by
  unfold asBlocks
  fun_prop

theorem rotated_cont (a b : C) (i : FibreOf s a) (j : FibreOf s b) :
    Continuous fun q : Matrix (Fin d) (Fin d) ℂ × Frames (FibreOf s) =>
      intensity (asBlocks s q.1) i j q.2 := by
  have he := block_cont s
  unfold intensity Joint.amplitude rows
  fun_prop

theorem cumulant_cont (a b c : C) :
    Continuous fun q => cumulant (asBlocks s q) d a b c := by
  have he := block_cont s
  unfold cumulant cross Joint.gram rows
  fun_prop

theorem rotated_entry_meas {I J D : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype D]
    (p : I → D) (q : J → D) (i : I) (j : J) :
    Measurable fun z : Matrix D D ℂ × (Joint.U I × Joint.U J) =>
      Complex.normSq ((z.2.1.val * z.1.submatrix p q * z.2.2.valᴴ) i j) := by
  apply Continuous.measurable
  fun_prop

theorem paired_cont_meas {A B : Type*}
    [TopologicalSpace A] [SecondCountableTopology A] [MeasurableSpace A] [BorelSpace A]
    [TopologicalSpace B] [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
    {f : A × B → ℝ} (hf : Continuous f) {g : W → A} {h : W → B}
    (hg : Measurable g) (hh : Measurable h) :
    Measurable fun w => f (g w,h w) :=
  hf.measurable.comp (hg.prodMk hh)

include hq

theorem intensity_meas {V : W → Frames (FibreOf s)} (hV : Measurable V)
    (a b : C) (i : FibreOf s a) (j : FibreOf s b) :
    Measurable fun w => intensity (asBlocks s (q0 w)) i j (V w) :=
by
  have he := paired_cont_meas (rotated_cont s a b i j) hq hV
  exact he

theorem cumulant_meas (a b c : C) :
    Measurable fun w => cumulant (asBlocks s (q0 w)) d a b c :=
  (cumulant_cont s a b c).measurable.comp hq

#print axioms block_cont
#print axioms rotated_cont
#print axioms cumulant_cont
#print axioms rotated_entry_meas
#print axioms paired_cont_meas
#print axioms intensity_meas
#print axioms cumulant_meas
end SixBirdsBH.Replica.Gravitational.WallInverse
