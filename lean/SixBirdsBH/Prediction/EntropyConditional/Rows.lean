import SixBirdsBH.Information.ConditionalRows
import SixBirdsBH.Singularity.Crowding
import SixBirdsBH.Limits.EarlyClassical.Incidence

/-! UNCHECKED. Real TV and derived Bayes rows on the actual finite joint
carrier; unsupported rows use the owned posterior fallback. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Prediction.EntropyConditional
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
open SixBirdsBH.Information SixBirdsBH.Limits.EarlyClassical
open SixBirdsBH.Singularity.Crowding (TV TV_positivePart TV_le_one TV_nonneg)

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

theorem mass_neq (p : FiniteLaw Z) (b : Z) : eventMass p (fun z=>z≠b)=1-p.mass b := by
  have he (z : Z) : (if z≠b then p.mass z else 0)=p.mass z-(if z=b then p.mass b else 0) := by
    by_cases hz:z=b
    · subst z;simp
    · simp [hz]
  unfold eventMass
  calc
    _=(∑z,(p.mass z-(if z=b then p.mass b else 0))) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz:z=b <;> simp [hz]
    _=_ := by
      rw [Finset.sum_sub_distrib,p.total]
      congr 1
      rw [Finset.sum_eq_single b]
      · simp only [if_true]
      · intro z _ hz
        exact if_neg hz
      · intro hb
        exact (hb (Finset.mem_univ b)).elim

theorem TV_point (p : FiniteLaw Z) (b : Z) : TV p (FiniteLaw.point b)=1-p.mass b := by
  rw [TV_positivePart]
  have he (z : Z) : max (p.mass z-(FiniteLaw.point b).mass z) 0=
      (if z≠b then p.mass z else 0) := by
    by_cases hz:z=b
    · subst z
      simp only [FiniteLaw.point,if_pos rfl,ne_eq,not_true_eq_false,if_false]
      exact max_eq_right (sub_nonpos.mpr (p.mass_le_one b))
    · simp [FiniteLaw.point,hz,max_eq_left (p.nonneg z)]
  simp_rw [he]
  calc
    _=eventMass p (fun z=>z≠b) := by
      unfold eventMass
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz:z=b <;> simp [hz]
    _=1-p.mass b := mass_neq p b

/-- True derived entropy row: q=current, r=next on the SAME hidden source x. -/
def trueRow (μ : FiniteLaw X) (q : X→Y) (r : X→Z) (y : Y) : FiniteLaw Z :=
  μ.conditional q (fun x=>FiniteLaw.point (r x)) y

def trueJoint (μ : FiniteLaw X) (q : X→Y) (r : X→Z) : FiniteLaw (Y×Z) :=
  μ.push (fun x=>(q x,r x))

theorem actual_joint_disintegration (μ : FiniteLaw X) (q : X→Y) (r : X→Z) (y : Y) (z : Z) :
    (trueJoint μ q r).mass (y,z)=(μ.push q).mass y*(trueRow μ q r y).mass z := by
  rw [trueRow,FiniteLaw.weighted_conditional]
  unfold trueJoint FiniteLaw.push
  apply Finset.sum_congr rfl
  intro x _
  have hq' : (y=q x) ↔ (q x=y) := eq_comm
  have hr' : (z=r x) ↔ (r x=z) := eq_comm
  simp only [FiniteLaw.point,Prod.mk.injEq,hq',hr']
  by_cases hq:q x=y <;> by_cases hr:r x=z <;> simp [hq,hr]

/-- Unsupported row extension is EXACTLY the owned original-law posterior
fallback. It is not assigned zero probability-law mass or charged row error. -/
theorem true_row_unsupported (μ : FiniteLaw X) (q : X→Y) (r : X→Z) (y : Y)
    (hy:(μ.push q).mass y=0) : trueRow μ q r y=μ.mixture (fun x=>FiniteLaw.point (r x)) := by
  simp only [trueRow,FiniteLaw.conditional,FiniteLaw.posterior,dif_pos hy]

/-- Weighted TV to the fixed next-clock tropical point is EXACTLY the actual
NEXT mismatch probability, including zero-weight current rows. -/
theorem weighted_TV_identity (μ : FiniteLaw X) (q : X→Y) (r : X→Z) (b : Z) :
    (∑y,(μ.push q).mass y*TV (trueRow μ q r y) (FiniteLaw.point b))=
      eventMass μ (fun x=>r x≠b) := by
  simp_rw [TV_point,mul_sub,mul_one]
  rw [Finset.sum_sub_distrib,(μ.push q).total]
  have hm : (∑y,(μ.push q).mass y*(trueRow μ q r y).mass b)=(μ.push r).mass b := by
    unfold trueRow
    simp_rw [FiniteLaw.weighted_conditional]
    rw [Finset.sum_comm]
    simp [FiniteLaw.point,FiniteLaw.push,eq_comm]
  rw [hm]
  have h := mass_neq (μ.push r) b
  rw [eventMass_push] at h
  exact h.symm

theorem supported_row_bound (μ : FiniteLaw X) (q : X→Y) (r : X→Z) (b : Z)
    (e : ℝ) (he:eventMass μ (fun x=>r x≠b)≤e) (y : Y) (hy:0<(μ.push q).mass y) :
    TV (trueRow μ q r y) (FiniteLaw.point b)≤ min 1 (e/(μ.push q).mass y) := by
  have hs := Finset.single_le_sum
    (f:=fun a : Y=>(μ.push q).mass a*TV (trueRow μ q r a) (FiniteLaw.point b))
    (fun a _=>mul_nonneg ((μ.push q).nonneg a) (TV_nonneg _ _)) (Finset.mem_univ y)
  rw [weighted_TV_identity] at hs
  apply le_min (TV_le_one _ _)
  exact (le_div_iff₀ hy).mpr (by simpa only [mul_comm] using hs.trans he)

theorem typical_and_rare_bounds (μ : FiniteLaw X) (q : X→Y) (r : X→Z) (a : Y) (b : Z)
    (ec en : ℝ) (hec:eventMass μ (fun x=>q x≠a)≤ec)
    (hen:eventMass μ (fun x=>r x≠b)≤en) (hc:ec<1) :
    1-ec≤(μ.push q).mass a ∧ 0<(μ.push q).mass a ∧
    TV (trueRow μ q r a) (FiniteLaw.point b)≤ min 1 (en/(1-ec)) ∧
    eventMass (μ.push q) (fun y=>y≠a)≤ec := by
  have hm : eventMass μ (fun x=>q x≠a)=1-(μ.push q).mass a := by
    have hh := mass_neq (μ.push q) a
    rw [eventMass_push] at hh
    exact hh
  have hmass : 1-ec≤(μ.push q).mass a := by linarith
  have hp:0<(μ.push q).mass a := by linarith
  have hrow := supported_row_bound μ q r b en hen a hp
  have hen0:0≤en := (by
    unfold eventMass
    exact Finset.sum_nonneg (fun x _=>by split_ifs <;> first | exact μ.nonneg x | exact le_rfl) :
    0≤eventMass μ (fun x=>r x≠b)).trans hen
  refine ⟨hmass,hp,le_min (TV_le_one _ _) ?_,?_⟩
  · exact (hrow.trans (min_le_right _ _)).trans
      (div_le_div_of_nonneg_left hen0 (by linarith) hmass)
  · rw [eventMass_push]
    exact hec

#print axioms mass_neq
#print axioms TV_point
#print axioms actual_joint_disintegration
#print axioms true_row_unsupported
#print axioms weighted_TV_identity
#print axioms supported_row_bound
#print axioms typical_and_rare_bounds
end SixBirdsBH.Prediction.EntropyConditional
