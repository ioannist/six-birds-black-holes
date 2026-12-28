import SixBirdsBH.Replica.Gravitational.HardRecordPriors

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardRecord
open Matrix Filter MeasureTheory Set
open scoped ENNReal NNReal Topology Matrix BigOperators Matrix.Norms.L2Operator
set_option maxHeartbeats 320000
open SoftClock BohrThermalEmissionContinuumReturn BohrBeyRigidity
variable {l a C β lo hi : ℝ} {D : ℕ}

def dim (n : ℕ) := max 2 n

theorem two (n : ℕ) : 2 ≤ dim n := le_max_left _ _

theorem grow : Tendsto dim atTop atTop :=
  tendsto_atTop_mono (fun n => le_max_right (2:ℕ) n) tendsto_id

theorem rich_law (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (hC : 0 < C) (hβ : 0 ≤ β)
    {J : Band} (hm : Admitted h C J) :
    ∃ z : ℝ, 0 < z ∧ Tendsto (fun n => (wallLaw l (dim n)).real
      {x | ¬ Rich β z (energy l a C x) J}) atTop (𝓝 0) := by
  cases J with
  | none =>
    refine ⟨_,Real.exp_pos (-(β*(2*C))),?_⟩
    have hu (n : ℕ) : {x : ListOf (dim n) | ¬ Rich β (Real.exp (-(β*(2*C))))
        (energy l a C x) none} = ∅ := by
      exact eq_empty_of_forall_notMem fun x h' =>
        h' (unconditioned h hC hβ (Nat.zero_lt_two.trans_le (two n)) a x)
    simp_rw [hu,measureReal_empty]
    exact tendsto_const_nhds
  | some J =>
    obtain ⟨u,v⟩ := J
    obtain ⟨p,hp,ht⟩ := ward_band_prior_on_native_wall bey (lo := u) (hi := v)
      h ha hC hβ hm dim two grow
    let z := Real.exp (-(β*(2*C)))
    refine ⟨p*z,mul_pos hp (Real.exp_pos _),squeeze_zero_norm' ?_ ht⟩
    filter_upwards with n
    haveI := wall_prob h (two n)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    refine measureReal_mono ?_ (measure_ne_top (wallLaw l (dim n)) _)
    intro x hx
    apply mt _ hx
    rintro ⟨hs,_,_,hw⟩
    have hd := Nat.zero_lt_two.trans_le (two n)
    have hpos : 0 < ((slots (energy l a C x) (some (u,v))).card : ℝ) :=
      (mul_pos (by positivity : 0 < (dim n:ℝ)) hp).trans_le hs
    have hn : (slots (energy l a C x) (some (u,v))).Nonempty :=
      Finset.card_pos.mp (by exact_mod_cast hpos)
    refine ⟨hn,fun i => ?_⟩
    rw [gibbs,filled,if_pos hn,← mul_assoc]
    exact (hw i).2

def Safe (l a C K : ℝ) (x : ListOf D) : Prop :=
  (∀ i ∉ endpoints l a x, ∀ j, energy l a C x j = energy l a C x i → j = i) ∧
  ((endpoints l a x).card:ℝ) ≤ K * (D:ℝ)^(1/12:ℝ)

theorem safe_law (bey : BeyTheorem24) (h : 0 < l) (ha : 0 < a) (hC : 0 < C) :
    ∃ K : ℝ, 0 ≤ K ∧ Tendsto (fun n => (wallLaw l (dim n)).real
      {x | ¬ Safe l a C K x}) atTop (𝓝 0) := by
  obtain ⟨K,hK,hr⟩ := ward_clipped_rank_on_native_wall bey h ha dim two grow
  obtain ⟨_,_,ht⟩ := (ward_latent_ordered_wall h ha dim two grow).2
  refine ⟨K,hK,squeeze_zero_norm' ?_ hr⟩
  filter_upwards [ht] with n hn
  haveI := wall_prob h (two n)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  apply ENNReal.toReal_mono (measure_ne_top (wallLaw l (dim n)) _)
  apply measure_mono_ae
  filter_upwards [hn] with x hx
  intro hf
  by_contra hcount
  apply hf
  refine ⟨fun i hi => ?_, le_of_not_gt hcount⟩
  have hs : latent l a x i ∈ Ioo (-bohrRawRadius l) (bohrRawRadius l) := by
    simpa [endpoints,wardClippedIndices] using hi
  exact ((hard_bohr_interior_simple (radius_pos h) hC hx.2.1).2 i hs).2

#print axioms two
#print axioms grow
#print axioms rich_law
#print axioms safe_law
end SixBirdsBH.Replica.Gravitational.HardRecord
