import SixBirdsBH.Replica.Gravitational.ThermalMarkAverage

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.ThermalMark
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter MeasureTheory Real
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker ENNReal NNReal
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
open scoped ComplexConjugate
variable {μ t T δ ε : ℝ} {D n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Z gives credit one to vacuum only while building the source. It is
replaced by the unmodified physical test before any time comparison. -/
structure Path (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  B : ℝ → Bands H
  Z : ℝ → H →ₗ[ℂ] H
  vacuum : ∀ μ, Z μ (B μ).e = (B μ).e
  grades : ∀ μ D x, x ∈ (B μ).cap D → Z μ x ∈ (B μ).cap D

namespace Path
def Flat (c : Path H) := ∀ n : ℕ, ∀ δ : ℝ, 0 < δ →
  ∀ᶠ μ in atTop, (c.B μ).Flat n δ

def Quiet (c : Path H) (A : ℝ → H →ₗ[ℂ] H) := ∀ n : ℕ, ∀ δ : ℝ, 0 < δ →
  ∀ᶠ μ in atTop, ∀ x ∈ (c.B μ).cap n, ‖c.Z μ (A μ x) - A μ (c.Z μ x)‖ ≤ δ*‖x‖

def Seed (c : Path H) (f : ℝ → H) := (∃ (D : ℕ) (R : ℝ), 0 < R ∧
  ∀ᶠ μ in atTop, f μ ∈ (c.B μ).cap D ∧ ‖f μ‖ ≤ R) ∧
  ∀ ε : ℝ, 0 < ε → ∀ᶠ μ in atTop, ‖c.Z μ (f μ) - f μ‖ ≤ ε

variable {c : Path H} {f g : ℝ → H}

theorem init (c : Path H) : c.Seed (fun μ => (c.B μ).e) := by
  refine ⟨⟨0,1,zero_lt_one,Eventually.of_forall fun μ =>
    ⟨(c.B μ).toGrades.inside le_rfl (c.B μ).start,(c.B μ).unit.le⟩⟩,fun ε he => ?_⟩
  exact Eventually.of_forall fun μ => by simp [c.vacuum,he.le]

theorem empty (c : Path H) : c.Seed (fun _ => 0) := by
  refine ⟨⟨0,1,zero_lt_one,Eventually.of_forall fun μ => by simp⟩,fun ε he => ?_⟩
  exact Eventually.of_forall fun μ => by simp [he.le]

theorem Seed.add (hf : c.Seed f) (hg : c.Seed g) : c.Seed (fun μ => f μ + g μ) := by
  obtain ⟨⟨i,R,hR,hi⟩,hp⟩ := hf
  obtain ⟨⟨j,S,hS,hj⟩,hq⟩ := hg
  constructor
  · refine ⟨i+j,R+S,by positivity,?_⟩
    filter_upwards [hi,hj] with μ hx hy
    exact ⟨Submodule.add_mem _ ((c.B μ).toGrades.more (Nat.le_add_right i j) hx.1)
      ((c.B μ).toGrades.more (Nat.le_add_left j i) hy.1),
      (norm_add_le _ _).trans (add_le_add hx.2 hy.2)⟩
  intro ε he
  filter_upwards [hp _ (half_pos he),hq _ (half_pos he)] with μ hx hy
  rw [map_add,add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith)

theorem Seed.scale (hf : c.Seed f) (a : ℝ) : c.Seed (fun μ => a • f μ) := by
  obtain ⟨⟨i,R,hR,hi⟩,hp⟩ := hf
  constructor
  · refine ⟨i,‖a‖*R+1,by positivity,?_⟩
    filter_upwards [hi] with μ hx
    refine ⟨Submodule.smul_of_tower_mem _ _ hx.1,?_⟩
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hx.2 (norm_nonneg a)).trans (by linarith)
  intro ε he
  have ha : 0 < ‖a‖+1 := by positivity
  filter_upwards [hp _ (div_pos he ha)] with μ hx
  rw [LinearMap.map_smul_of_tower,← smul_sub,norm_smul]
  nlinarith [(le_div_iff₀ ha).mp hx,norm_nonneg (c.Z μ (f μ) - f μ)]

theorem Seed.pass {A : ℝ → H →ₗ[ℂ] H} (hf : c.Seed f) (ha : c.Quiet A)
    (hu : ∀ i : ℕ, ∀ᶠ μ in atTop, ∀ x ∈ (c.B μ).cap i,
      A μ x ∈ (c.B μ).cap (i+1) ∧ ‖A μ x‖ ≤ 4 * ‖x‖) :
    c.Seed (fun μ => A μ (f μ)) := by
  obtain ⟨⟨i,R,hR,hi⟩,hp⟩ := hf
  constructor
  · refine ⟨i+1,4*R,by positivity,?_⟩
    filter_upwards [hi,hu i] with μ hx hm
    exact ⟨(hm _ hx.1).1, (hm _ hx.1).2.trans (by linarith [hx.2])⟩
  intro ε he
  filter_upwards [hi,hu i,hp (ε/8) (by positivity),ha i _ (div_pos (half_pos he) hR)]
    with μ hx hm he' hq
  have hs := (hm _ (Submodule.sub_mem _ (c.grades μ _ _ hx.1) hx.1)).2
  rw [map_sub] at hs
  have hv := (hq _ hx.1).trans (mul_le_mul_of_nonneg_left hx.2 (by positivity))
  rw [div_mul_cancel₀ _ hR.ne'] at hv
  exact (norm_sub_le_norm_sub_add_norm_sub _ (A μ (c.Z μ (f μ))) _).trans (by linarith)
end Path

#print axioms Path.Flat
#print axioms Path.Quiet
#print axioms Path.Seed
#print axioms Path.init
#print axioms Path.empty
#print axioms Path.Seed.add
#print axioms Path.Seed.scale
#print axioms Path.Seed.pass
end SixBirdsBH.Replica.Gravitational.ThermalMark
