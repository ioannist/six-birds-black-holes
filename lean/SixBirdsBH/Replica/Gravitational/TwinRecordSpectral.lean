import SixBirdsBH.Replica.Gravitational.TwinRecordFrame

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.TwinRecord
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open SoftClock HardRecord BohrSpectralQuantiles BohrBeyEquilibrium BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi Φ M K L q g Ω T F S : ℝ} {D : ℕ}

def build (l a C : ℝ) (x : ListOf D) (ξ : ℝ) (B : Coupling D) : Frame D :=
  ⟨energy l a C x,B,ξ,endpoints l a x⟩

def Regular (h : 0 < l) (a C Φ K S : ℝ) (x : ListOf D × ℝ) :=
  let v := build l a C x.1 x.2 0
  Near h C K S v ∧ Legal (canonicalHeatQ l) Φ 0 v

theorem admissible {h : 0 < l} {x : ListOf D × ℝ}
    (hx : Regular h a C Φ K S x) {B : Coupling D}
    (hb : ‖selectedBohrCoupling (canonicalHeatQ l) B‖ ≤ M) :
    Legal (canonicalHeatQ l) Φ M (build l a C x.1 x.2 B) ∧
    Near h C K S (build l a C x.1 x.2 B) :=
  ⟨⟨hx.2.1,hx.2.2.1,hb,hx.2.2.2.2⟩,hx.1⟩

theorem near_locations (h : 0 < l) (a : ℝ) (hd : 2 ≤ D) (hS : 0 ≤ S)
    (x : ListOf D)
    (hshift : ∀ i, |latent l a x i - x i| ≤ S * (D:ℝ)^(-7/8:ℝ))
    (hr : ∀ i, |x i - classicalLocation h i| ≤ (D:ℝ)^(-5/8:ℝ)) :
    ∀ i, |latent l a x i - classicalLocation h i| ≤ (S+1)*(D:ℝ)^(-5/8:ℝ) := by
  have hh : 1 ≤ (D:ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  intro i
  calc
    _ ≤ |latent l a x i - x i| + |x i - classicalLocation h i| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (latent l a x i - x i)
        (x i - classicalLocation h i)
    _ ≤ S * (D:ℝ)^(-5/8:ℝ) + (D:ℝ)^(-5/8:ℝ) :=
      add_le_add ((hshift i).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hh (by norm_num)) hS)) (hr i)
    _ = _ := by ring

abbrev spectral (l : ℝ) (D : ℕ) := (wallLaw l D).prod plusBohrSplitMeasure

theorem spectral_law (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (hC : 0 < C) (hΦ : 0 < Φ) :
    ∃ K S : ℝ, Tendsto (fun n => (spectral l (dim n)).real
      {x | ¬Regular h a C Φ K S x}) atTop (𝓝 0) := by
  obtain ⟨_,S,hS,hshift⟩ := ward_latent_ordered_wall h ha dim two grow
  obtain ⟨K,_,hk⟩ := ward_clipped_rank_of_uniform_location_bound h
    (C := S+1) (by positivity) dim two grow
  have hs := ward_dark_plus_spectral_draw h ha hC hΦ dim two grow
  refine ⟨K,S+1,squeeze_zero_norm' ?_ (ward_uniform_rank_rigidity bey h dim two grow)⟩
  filter_upwards [hshift,hk,hs] with n hn hr hs'
  haveI := wall_prob h (two n)
  let bad : Set (ListOf (dim n)) :=
    {x | ∃ i, (dim n : ℝ)^(-5/8:ℝ) < |x i - classicalLocation h i|}
  have hf := measurePreserving_fst (μ := wallLaw l (dim n)) (ν := plusBohrSplitMeasure)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  apply ENNReal.toReal_mono (measure_ne_top (wallLaw l (dim n)) bad)
  refine le_trans ?_ (hf.measure_preimage_le bad)
  apply measure_mono_ae
  filter_upwards [hs',hf.quasiMeasurePreserving.ae hn] with x hx hy
  intro hn'
  by_contra hb
  have hnear := near_locations h a (two n) hS x.1 hy.2.2
    (fun i => le_of_not_gt fun h' => hb ⟨i,h'⟩)
  apply hn'
  refine ⟨⟨hr _ hnear,_,rfl,hnear⟩,hx.1,fun i => (hx.2.2.1 i).1,?_,?_⟩
  · simp [build,selectedBohrCoupling]
  · have hm (i) (hi : i ∉ endpoints l a x.1) :=
      hx.2.2.2 i (by simpa [endpoints,wardClippedIndices] using hi)
    exact fun _ => ⟨fun i hi _ => (hm i hi).1,fun i hi => (hm i hi).2,hx.2.1⟩

#print axioms admissible
#print axioms near_locations
#print axioms spectral_law
end SixBirdsBH.Replica.Gravitational.TwinRecord
