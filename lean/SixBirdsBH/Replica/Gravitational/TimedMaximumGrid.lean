import SixBirdsBH.Replica.Gravitational.TimedFiniteMaximum

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace SixBirdsBH.Replica.Gravitational.TimedDrops
set_option maxHeartbeats 1300000

/-- Largest absolute error up to physical horizon T, including the
endpoint even when the path jumps there. -/
def worst (X : ℝ → World → ℝ) (T : ℝ) (w : World) :=
  sSup ((fun t => |X t w|) '' Icc 0 T)

def grid (T : ℝ) (n : ℕ) :=
  (Finset.range (⌈T*n⌉₊+1)).image (fun i : ℕ => min T ((i:ℝ)/n))

theorem grid_range {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {s : ℝ} (hs : s ∈ grid T n) :
    s ∈ Icc 0 T := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
  exact ⟨le_min hT (by positivity),min_le_left _ _⟩

variable {X : ℝ → World → ℝ} {T B : ℝ} {w : World}

def Good (X : ℝ → World → ℝ) (T B : ℝ) (w : World) : Prop :=
  ∀ s ∈ Icc 0 T, |X s w| ≤ B ∧ ContinuousWithinAt (fun t => X t w) (Ici s) s

theorem Good.upper (hg : Good X T B w) :
    BddAbove ((fun t => |X t w|) '' Icc 0 T) :=
  ⟨B,fun _ ⟨s,hs,e⟩ => e ▸ (hg s hs).1⟩

theorem Good.controls (hg : Good X T B w) {s : ℝ} (hs : s ∈ Icc 0 T) :
    |X s w| ≤ worst X T w := le_csSup hg.upper (mem_image_of_mem _ hs)

theorem Good.range (hg : Good X T B w) (hT : 0 ≤ T) : worst X T w ∈ Icc 0 B := by
  have ht : T ∈ Icc 0 T := ⟨hT,le_rfl⟩
  refine ⟨(abs_nonneg _).trans (hg.controls ht),csSup_le ⟨_,mem_image_of_mem _ ht⟩ ?_⟩
  rintro _ ⟨s,hs,rfl⟩
  exact (hg s hs).1

theorem Good.sample (hg : Good X T B w) (hT : 0 ≤ T) (n : ℕ) :
    peak X (grid T n) T w ≤ worst X T w := by
  apply Finset.sup'_le
  intro s hs
  rcases Finset.mem_insert.1 hs with rfl|hs
  · exact hg.controls ⟨hT,le_rfl⟩
  · exact hg.controls (grid_range hT n hs)

theorem Good.limit (hg : Good X T B w) (hT : 0 ≤ T) :
    Tendsto (fun n => peak X (grid T n) T w) atTop (𝓝 (worst X T w)) := by
  refine tendsto_order.2 ⟨fun b hb => ?_,fun b hb =>
    Eventually.of_forall (fun n => lt_of_le_of_lt (hg.sample hT n) hb)⟩
  obtain ⟨v,⟨s,hs,rfl⟩,hv⟩ := exists_lt_of_lt_csSup
    (show ((fun t => |X t w|) '' Icc 0 T).Nonempty from
      ⟨_,mem_image_of_mem _ (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩)⟩) hb
  let z (n : ℕ) := min T ((⌈s*n⌉₊ : ℝ)/n)
  have he : Tendsto z atTop (𝓝[Ici s] s) := by
    have hh := (tendsto_nat_ceil_mul_div_atTop hs.1).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · simpa only [min_eq_right hs.2] using
        (tendsto_const_nhds (x := T)).min hh
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact le_min hs.2 ((le_div_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).2 (Nat.le_ceil _))
  have hl := (((hg s hs).2.tendsto.comp he).abs).eventually (lt_mem_nhds hv)
  filter_upwards [hl] with n hn
  have hx : z n ∈ grid T n := Finset.mem_image.2
    ⟨⌈s*n⌉₊,Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hs.2 (by positivity)))),rfl⟩
  exact lt_of_lt_of_le hn (Finset.le_sup' (fun r => |X r w|) (Finset.mem_insert_of_mem hx))

#print axioms grid_range
#print axioms Good.upper
#print axioms Good.controls
#print axioms Good.range
#print axioms Good.sample
#print axioms Good.limit
end SixBirdsBH.Replica.Gravitational.TimedDrops
