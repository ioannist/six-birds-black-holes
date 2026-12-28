import SixBirdsBH.Replica.Gravitational.WeightedColumn

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.SourceLimit
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 480000
open SoftClock TwinRecord HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}
variable {W : Type*} [MeasurableSpace W]

abbrev Cell (l : ℝ) := Icc (-bohrRawRadius l) (bohrRawRadius l)
abbrev SquareTest (l : ℝ) := ContinuousMap (Cell l × Cell l) ℝ
abbrev SingleTest (l : ℝ) := ContinuousMap (Cell l) ℝ

def point (h : 0 < l) := projIcc (-bohrRawRadius l) (bohrRawRadius l)
  (neg_le_self (radius_pos h).le)

theorem point_eq (h : 0 < l) {x : ListOf D} (hx : UnitBand l x) (i : Fin D) :
    (point h (x i)).val = x i := by
  rw [point,projIcc_of_mem _ (band_slot h hx i)]

def squareGrid (h : 0 < l) (u : SquareTest l) (x : ListOf D) (p : Fin D × Fin D) :=
  u (point h (x p.1),point h (x p.2))

theorem square_cont (h : 0 < l) (u : SquareTest l) (d : ℕ) :
    Continuous (squareGrid h u (D := d)) := by
  refine continuous_pi fun p => u.continuous.comp ?_
  exact (continuous_projIcc.comp (continuous_apply p.1)).prodMk
    (continuous_projIcc.comp (continuous_apply p.2))

theorem square_le (h : 0 < l) (u : SquareTest l) (x : ListOf D) :
    ‖squareGrid h u x‖ ≤ ‖u‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => u.norm_coe_le_norm _

def gridGap (h : 0 < l) (u : SquareTest l) (x : ListOf D) :=
  ‖squareGrid h u x - squareGrid h u (quant h D)‖

theorem grid_limit (h : 0 < l) (u : SquareTest l) (x : ∀ d, ListOf d)
    (hx : ∀ d, UnitBand l (x d))
    (ht : Tendsto (fun d => ‖x d - quant h d‖) atTop (𝓝 0)) :
    Tendsto (fun d => gridGap h u (x d)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous u.continuous) (ε/2) (half_pos hε)
  filter_upwards [ht.eventually_lt_const hδ] with d hd
  have he (i : Fin d) : dist (point h (x d i)) (point h (quant h d i)) < δ := by
    rw [Subtype.dist_eq,point_eq h (hx d),point_eq h (quant_band h d),dist_eq_norm]
    exact (norm_le_pi_norm (x d - quant h d) i).trans_lt hd
  rw [gridGap,dist_zero_right,Real.norm_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  apply (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr
  intro p
  have hs : dist (point h (x d p.1),point h (x d p.2))
      (point h (quant h d p.1),point h (quant h d p.2)) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (he _) (he _)
  have hy := (hu hs).le
  rwa [dist_eq_norm] at hy

theorem grid_gap_small (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (u : SquareTest l) :
    Small (law h ha) (fun d w => gridGap h u (level l a d w)) :=
  grid_small bey h ha (fun _ x => gridGap h u x)
    (fun d => (((square_cont h u d).measurable.comp (level_meas h a d)).sub measurable_const).norm)
    (fun _ _ _ => norm_nonneg _)
    (fun _ _ _ => (norm_sub_le _ _).trans (add_le_add (square_le h u _) (square_le h u _)))
    (grid_limit h u)

def atStart (u : SingleTest l) : SquareTest l := ⟨fun p => u p.1,u.continuous.comp continuous_fst⟩

theorem gap_slot (h : 0 < l) (u : SquareTest l) (x : ListOf D) (i j : Fin D) :
    |u (point h (x i),point h (x j))-u (point h (quant h D i),point h (quant h D j))| ≤
      gridGap h u x :=
  norm_le_pi_norm (squareGrid h u x - squareGrid h u (quant h D)) (i,j)

#print axioms point_eq
#print axioms grid_limit
#print axioms grid_gap_small
#print axioms gap_slot
end SixBirdsBH.Replica.Gravitational.SourceLimit
