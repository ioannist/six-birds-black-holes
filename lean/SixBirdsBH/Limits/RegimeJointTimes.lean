import SixBirdsBH.Limits.RecoveryTime.Limit
import SixBirdsBH.Limits.RecoveryTime.Boundary
import Mathlib.Data.Nat.Sqrt

/-! Joint normalized actual collapse and saturation times, returned to constant
regime centers for every fixed nonempty diary. All five coordinates use one
original sampled schedule. The square-root window and its vanishing width are
proved internally; only actual size and formation-ratio limits are inputs. -/
noncomputable section
open scoped Topology
namespace SixBirdsBH.Limits.RegimeJointTimes
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 200000
open Filter SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.UniformNormalizerChannels SixBirdsBH.Evaporation.FinalChannelSource
open SixBirdsBH.Limits.EarlyClassical SixBirdsBH.Limits.RecoveryFailure
open SixBirdsBH.Limits.RecoveryTime SixBirdsBH.Prediction.OriginalSaturation

/-- Center of all three collapse coordinates. -/
def recoveryCenter (N m k : ℕ) : ℝ := ((N+m+k : ℕ) : ℝ)/(2*(N : ℝ))
/-- Classical saturation center. -/
def classicalCenter (N : ℕ) : ℝ := (N : ℝ)/(2*(N : ℝ))
/-- Conditioned quantum saturation center. -/
def quantumCenter (N m : ℕ) : ℝ := ((N+m : ℕ) : ℝ)/(2*(N : ℝ))

universe u
variable {D F Z : Type u} [Fintype D] [DecidableEq D]
  [Fintype F] [DecidableEq F] [Fintype Z] [DecidableEq Z]
  {N : ℕ} {order : ClassicalWires D F Z ≃ Fin N}

/-- A joint bad event for the actual three collapse and two saturation minima.
The three real center arguments allow the exact finite centers to be retained. -/
def jointTimesOutside (S : LegalSchedule order) (hN : 0<N)
    (d : D→Bool) (f : F→Bool) (a b c ε : ℝ) : Prop :=
  ε < |(descriptiveCollapseTime S : ℝ)/(N : ℝ)-a| ∨
  ε < |(operationalCollapseTime S : ℝ)/(N : ℝ)-a| ∨
  ε < |(coherentCollapseTime S : ℝ)/(N : ℝ)-a| ∨
  ε < |(classicalSaturationTime S hN d f : ℝ)/(N : ℝ)-b| ∨
  ε < |(quantumSaturationTime S f : ℝ)/(N : ℝ)-c|

/-- The exact five-coordinate finite rate on the original source. The
operational coordinate incurs no extra union cost, because it equals the
descriptive coordinate on every schedule. -/
theorem original_joint_finite_rate {n : ℕ}
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (d0 : D)
    (d : D→Bool) (f : F→Bool) (L : ℕ) :
    eventMass (scheduleLaw (order:=order)) (fun x =>
      jointTimesOutside (sampledSchedule x.1 x.2) (by omega) d f
        (recoveryCenter (n+1) (Fintype.card D) (Fintype.card F))
        (classicalCenter (n+1)) (quantumCenter (n+1) (Fintype.card D))
        (((L+1 : ℕ) : ℝ)/(n+1))) ≤ 6*(1/2 : ℝ)^(2*L) := by
  let A := fun x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order =>
    (((L+1 : ℕ) : ℝ)/(n+1) <
      |(descriptiveCollapseTime (sampledSchedule x.1 x.2) : ℝ)/(n+1)-
        recoveryCenter (n+1) (Fintype.card D) (Fintype.card F)|) ∨
    (((L+1 : ℕ) : ℝ)/(n+1) <
      |(classicalSaturationTime (sampledSchedule x.1 x.2) (by omega) d f : ℝ)/(n+1)-
        classicalCenter (n+1)|)
  let B := fun x : PhysicalNormalizerChannel (ClassicalWires D F Z) × SuffixChannels order =>
    (((L+1 : ℕ) : ℝ)/(n+1) <
      |(coherentCollapseTime (sampledSchedule x.1 x.2) : ℝ)/(n+1)-
        recoveryCenter (n+1) (Fintype.card D) (Fintype.card F)|) ∨
    (((L+1 : ℕ) : ℝ)/(n+1) <
      |(quantumSaturationTime (sampledSchedule x.1 x.2) f : ℝ)/(n+1)-
        quantumCenter (n+1) (Fintype.card D)|)
  have ha : eventMass (scheduleLaw (order:=order)) A ≤ 3*(1/2 : ℝ)^(2*L) := by
    simpa only [A,recoveryCenter,classicalCenter,Nat.cast_add,Nat.cast_one] using
      original_classical_joint_normalized (order:=order) d0 d f L
  have hb : eventMass (scheduleLaw (order:=order)) B ≤ 3*(1/2 : ℝ)^(2*L) := by
    simpa only [B,recoveryCenter,quantumCenter,Nat.cast_add,Nat.cast_one] using
      original_quantum_joint_normalized (order:=order) d0 f L
  have hm : eventMass (scheduleLaw (order:=order)) (fun x =>
      jointTimesOutside (sampledSchedule x.1 x.2) (by omega) d f
        (recoveryCenter (n+1) (Fintype.card D) (Fintype.card F))
        (classicalCenter (n+1)) (quantumCenter (n+1) (Fintype.card D))
        (((L+1 : ℕ) : ℝ)/(n+1))) ≤
      eventMass (scheduleLaw (order:=order)) (fun x => A x ∨ B x) := by
    apply event_mass_mono
    intro x hx
    dsimp only [jointTimesOutside] at hx
    simp only [Nat.cast_add,Nat.cast_one] at hx
    dsimp only [A,B]
    simp only [Nat.cast_add,Nat.cast_one]
    rcases hx with hd | ho | hq | hc | hqSat
    · exact Or.inl (Or.inl hd)
    · have hd := ho
      rw [←classical_collapse_times_equal] at hd
      exact Or.inl (Or.inl hd)
    · exact Or.inr (Or.inl hq)
    · exact Or.inl (Or.inr hc)
    · exact Or.inr (Or.inr hqSat)
  have hu := event_mass_or_le (scheduleLaw (order:=order)) A B
  linarith

private theorem transfer_deviation (x c a r ε : ℝ)
    (h : r + |c-a| ≤ ε) (hx : ε < |x-a|) : r < |x-c| := by
  have ht : |x-a| ≤ |x-c|+|c-a| := by
    exact abs_sub_le x c a
  linarith

/-- Explicit finite radius around the proposed constant regime centers. -/
def regimeRadius (N m k L : ℕ) (κ : ℝ) : ℝ :=
  ((L+1 : ℕ) : ℝ)/(N : ℝ) +
    |recoveryCenter N m k-(1+κ)/2| +
    |classicalCenter N-1/2| + |quantumCenter N m-1/2|

/-- Quantitative return to constant centers, before taking a limit. -/
theorem original_joint_regime_rate {n : ℕ}
    (order : ClassicalWires D F Z ≃ Fin (n+1)) (d0 : D)
    (d : D→Bool) (f : F→Bool) (L : ℕ) (κ : ℝ) :
    eventMass (scheduleLaw (order:=order)) (fun x =>
      jointTimesOutside (sampledSchedule x.1 x.2) (by omega) d f
        ((1+κ)/2) (1/2) (1/2)
        (regimeRadius (n+1) (Fintype.card D) (Fintype.card F) L κ)) ≤
      6*(1/2 : ℝ)^(2*L) := by
  apply (event_mass_mono _ _ _ ?_).trans (original_joint_finite_rate order d0 d f L)
  intro x hx
  have hrec : ((L+1 : ℕ) : ℝ)/(n+1) +
      |recoveryCenter (n+1) (Fintype.card D) (Fintype.card F)-(1+κ)/2| ≤
      regimeRadius (n+1) (Fintype.card D) (Fintype.card F) L κ := by
    unfold regimeRadius
    simp only [Nat.cast_add,Nat.cast_one]
    linarith [abs_nonneg (classicalCenter (n+1)-1/2),
      abs_nonneg (quantumCenter (n+1) (Fintype.card D)-1/2)]
  have hclass : ((L+1 : ℕ) : ℝ)/(n+1) + |classicalCenter (n+1)-1/2| ≤
      regimeRadius (n+1) (Fintype.card D) (Fintype.card F) L κ := by
    unfold regimeRadius
    simp only [Nat.cast_add,Nat.cast_one]
    linarith [abs_nonneg (recoveryCenter (n+1) (Fintype.card D) (Fintype.card F)-(1+κ)/2),
      abs_nonneg (quantumCenter (n+1) (Fintype.card D)-1/2)]
  have hquant : ((L+1 : ℕ) : ℝ)/(n+1) + |quantumCenter (n+1) (Fintype.card D)-1/2| ≤
      regimeRadius (n+1) (Fintype.card D) (Fintype.card F) L κ := by
    unfold regimeRadius
    simp only [Nat.cast_add,Nat.cast_one]
    linarith [abs_nonneg (recoveryCenter (n+1) (Fintype.card D) (Fintype.card F)-(1+κ)/2),
      abs_nonneg (classicalCenter (n+1)-1/2)]
  rcases hx with hd | ho | hq | hc | hs
  · exact Or.inl (transfer_deviation _ _ _ _ _ hrec hd)
  · exact Or.inr (Or.inl (transfer_deviation _ _ _ _ _ hrec ho))
  · exact Or.inr (Or.inr (Or.inl (transfer_deviation _ _ _ _ _ hrec hq)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (transfer_deviation _ _ _ _ _ hclass hc))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (transfer_deviation _ _ _ _ _ hquant hs))))

/-- Concrete divergence of the chosen integer window. -/
theorem sqrt_window_depth_limit (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => Nat.sqrt (N j)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (hN.eventually_ge_atTop (b*b)).mono (fun j hj => Nat.le_sqrt.mpr hj)

/-- No sublinear-window assumption: it follows from the square-root choice. -/
theorem sqrt_window_width_limit (N : ℕ→ℕ) (hpos : ∀j,0<N j)
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => ((Nat.sqrt (N j)+1 : ℕ) : ℝ)/(N j : ℝ)) atTop (𝓝 0) := by
  have hL := sqrt_window_depth_limit N hN
  have hu : Tendsto (fun j => (2 : ℝ)/(Nat.sqrt (N j) : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hL)).const_mul (2 : ℝ)
  apply squeeze_zero (fun j => by positivity) (fun j => ?_) hu
  have hn : (0 : ℝ)<N j := by exact_mod_cast hpos j
  have hl : (1 : ℝ)≤Nat.sqrt (N j) := by
    exact_mod_cast (show 1≤Nat.sqrt (N j) from (Nat.sqrt_pos.mpr (hpos j)))
  have hs : (Nat.sqrt (N j) : ℝ)*(Nat.sqrt (N j) : ℝ)≤(N j : ℝ) := by
    exact_mod_cast Nat.sqrt_le (N j)
  apply (div_le_div_iff₀ hn (by linarith : (0 : ℝ)<Nat.sqrt (N j))).2
  push_cast
  nlinarith [mul_nonneg (by linarith : (0 : ℝ)≤Nat.sqrt (N j))
    (by linarith : (0 : ℝ)≤(Nat.sqrt (N j) : ℝ)-1)]

private theorem fixed_mass_ratio_limit (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (m : ℕ) :
    Tendsto (fun j => (m : ℝ)/(N j : ℝ)) atTop (𝓝 0) := by
  simpa only [div_eq_mul_inv,mul_zero] using
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)).const_mul (m : ℝ)

/-- The exact moving centers converge to the constants, including κ=1. -/
theorem regime_centers_limit (N k : ℕ→ℕ) (m : ℕ) (κ : ℝ)
    (hpos : ∀j,0<N j) (hN : Tendsto N atTop atTop)
    (hk : Tendsto (fun j => (k j : ℝ)/(N j : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun j => recoveryCenter (N j) m (k j)) atTop (𝓝 ((1+κ)/2)) ∧
    Tendsto (fun j => classicalCenter (N j)) atTop (𝓝 (1/2)) ∧
    Tendsto (fun j => quantumCenter (N j) m) atTop (𝓝 (1/2)) := by
  have hm := fixed_mass_ratio_limit N hN m
  have hr : Tendsto (fun j => ((1 : ℝ)+(m : ℝ)/(N j : ℝ)+(k j : ℝ)/(N j : ℝ))/2)
      atTop (𝓝 ((1+κ)/2)) := by
    simpa only [add_zero] using ((tendsto_const_nhds.add hm).add hk).div_const (2 : ℝ)
  have hc : Tendsto (fun _ : ℕ => (1/2 : ℝ)) atTop (𝓝 (1/2)) := tendsto_const_nhds
  have hq : Tendsto (fun j => ((1 : ℝ)+(m : ℝ)/(N j : ℝ))/2) atTop (𝓝 (1/2)) := by
    simpa only [add_zero] using (tendsto_const_nhds.add hm).div_const (2 : ℝ)
  refine ⟨hr.congr (fun j => ?_),hc.congr (fun j => ?_),hq.congr (fun j => ?_)⟩
  all_goals
    have hn : (N j : ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt (hpos j))
    simp only [recoveryCenter,classicalCenter,quantumCenter,Nat.cast_add]
    field_simp [hn]
    <;> ring

/-- The finite radius is earned from actual parameter limits. -/
theorem regime_radius_limit (N k : ℕ→ℕ) (m : ℕ) (κ : ℝ)
    (hpos : ∀j,0<N j) (hN : Tendsto N atTop atTop)
    (hk : Tendsto (fun j => (k j : ℝ)/(N j : ℝ)) atTop (𝓝 κ)) :
    Tendsto (fun j => regimeRadius (N j) m (k j) (Nat.sqrt (N j)) κ) atTop (𝓝 0) := by
  obtain ⟨hr,hc,hq⟩ := regime_centers_limit N k m κ hpos hN hk
  have har := (hr.sub_const ((1+κ)/2)).abs
  have hac := (hc.sub_const (1/2)).abs
  have haq := (hq.sub_const (1/2)).abs
  have hw := sqrt_window_width_limit N hpos hN
  simpa only [sub_self,abs_zero,add_zero,regimeRadius] using ((hw.add har).add hac).add haq

variable {F' Z' : ℕ→Type u} [∀j,Fintype (F' j)] [∀j,DecidableEq (F' j)]
  [∀j,Fintype (Z' j)] [∀j,DecidableEq (Z' j)]

/-- JOINT convergence in probability of all five actual normalized times under
one original source per size: collapse triple at (1+κ)/2, saturation pair at 1/2.
No desired radius, tail, or probability convergence is assumed. -/
theorem original_fixed_diary_joint_times_convergence (n : ℕ→ℕ)
    (order : ∀j,ClassicalWires D (F' j) (Z' j) ≃ Fin (n j+1))
    (d0 : D) (d : D→Bool) (f : ∀j,F' j→Bool) (κ : ℝ)
    (hN : Tendsto (fun j => n j+1) atTop atTop)
    (hk : Tendsto (fun j => (Fintype.card (F' j) : ℝ)/(n j+1)) atTop (𝓝 κ))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun j => eventMass (scheduleLaw (order:=order j)) (fun x =>
      jointTimesOutside (sampledSchedule x.1 x.2) (by omega) d (f j)
        ((1+κ)/2) (1/2) (1/2) ε)) atTop (𝓝 0) := by
  let R := fun j => regimeRadius (n j+1) (Fintype.card D) (Fintype.card (F' j))
    (Nat.sqrt (n j+1)) κ
  have hk' : Tendsto (fun j => (Fintype.card (F' j) : ℝ)/((n j+1 : ℕ) : ℝ))
      atTop (𝓝 κ) := by simpa only [Nat.cast_add,Nat.cast_one] using hk
  have hR : Tendsto R atTop (𝓝 0) :=
    regime_radius_limit (fun j => n j+1) (fun j => Fintype.card (F' j))
      (Fintype.card D) κ (fun j => Nat.succ_pos (n j)) hN hk'
  have hsmall : ∀ᶠ j in atTop,R j≤ε :=
    (hR.eventually (eventually_lt_nhds hε)).mono (fun _ hj => hj.le)
  have htail : Tendsto (fun j => 6*(1/2 : ℝ)^(2*Nat.sqrt (n j+1))) atTop (𝓝 0) := by
    have ht := (dyadic_profile_tail_limit (fun j => Nat.sqrt (n j+1))
      (sqrt_window_depth_limit _ hN)).const_mul (2 : ℝ)
    simpa only [mul_zero,←mul_assoc,show (2 : ℝ)*3=6 by norm_num] using ht
  apply squeeze_zero' (Eventually.of_forall (fun j => event_mass_nonneg _ _)) ?_ htail
  apply hsmall.mono
  intro j hj
  apply (event_mass_mono _ _ _ ?_).trans
    (original_joint_regime_rate (order j) d0 d (f j) (Nat.sqrt (n j+1)) κ)
  intro x hx
  rcases hx with hd | ho | hq | hc | hs
  · exact Or.inl (lt_of_le_of_lt hj hd)
  · exact Or.inr (Or.inl (lt_of_le_of_lt hj ho))
  · exact Or.inr (Or.inr (Or.inl (lt_of_le_of_lt hj hq)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (lt_of_le_of_lt hj hc))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (lt_of_le_of_lt hj hs))))

/-- Separate actual boundary: an empty diary has exactly zero collapse triple
on every schedule, hence also after any normalization. -/
theorem empty_diary_normalized_collapse [IsEmpty D] (S : LegalSchedule order) :
    (descriptiveCollapseTime S : ℝ)/(N : ℝ)=0 ∧
    (operationalCollapseTime S : ℝ)/(N : ℝ)=0 ∧
    (coherentCollapseTime S : ℝ)/(N : ℝ)=0 := by
  obtain ⟨hd,ho,hq⟩ := empty_diary_times S
  simp only [hd,ho,hq,Nat.cast_zero,zero_div,and_self]

#print axioms original_joint_finite_rate
#print axioms original_joint_regime_rate
#print axioms sqrt_window_depth_limit
#print axioms sqrt_window_width_limit
#print axioms regime_centers_limit
#print axioms regime_radius_limit
#print axioms original_fixed_diary_joint_times_convergence
#print axioms empty_diary_normalized_collapse
end SixBirdsBH.Limits.RegimeJointTimes
