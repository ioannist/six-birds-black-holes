import SixBirdsBH.Dictionary.SoftMin
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Powerset

/-! Constructed finite weighted path network for the original T4.2 cut model.
All boundary-separating VERTEX bipartitions are included. No quantum/tensor,
unitary-to-capacity, entropy, replica or continuum identification is asserted. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Dictionary.PageCut
open Real SixBirdsBH.Dictionary.SoftMin

inductive Vertex where
  | horizon | bulk | radiation
  deriving DecidableEq, Fintype

/-- Edges are enumerated once: false is horizon--bulk, true is bulk--radiation. -/
def left : Bool → Vertex
  | false => .horizon
  | true => .bulk

def right : Bool → Vertex
  | false => .bulk
  | true => .radiation

def network : SimpleGraph Vertex where
  Adj u v := ∃ e : Bool, (left e=u ∧ right e=v) ∨ (left e=v ∧ right e=u)
  symm := by
    intro u v h
    rcases h with ⟨e,h|h⟩
    · exact ⟨e,Or.inr h⟩
    · exact ⟨e,Or.inl h⟩
  loopless := ⟨by
    intro v
    cases v <;> decide⟩

theorem each_edge_is_adjacent (e : Bool) : network.Adj (left e) (right e) :=
  ⟨e,Or.inl ⟨rfl,rfl⟩⟩

theorem enumerated_edges_are_distinct :
    (left false,right false) ≠ (left true,right true) ∧
    (left false,right false) ≠ (right true,left true) := by decide

/-- Primitive bond capacities of the declared horizon/radiation model. -/
def capacity (S₀ t : ℝ) : Bool → ℝ
  | false => S₀-t
  | true => t

theorem capacities_nonnegative (S₀ t : ℝ) (hS : 0≤S₀) (ht : t∈Set.Icc 0 S₀) (e : Bool) :
    0≤capacity S₀ t e := by
  cases e <;> simp only [capacity] <;> linarith [ht.1,ht.2]

/-- Every vertex partition with opposite boundary sides is admitted. -/
def Cut := {side : Vertex → Bool // side .horizon=false ∧ side .radiation=true}

def branchCut (b : Bool) : Cut :=
  ⟨(fun v => match v with | .horizon => false | .bulk => b | .radiation => true),rfl,rfl⟩

def cutEquiv : Bool ≃ Cut where
  toFun := branchCut
  invFun c := c.val .bulk
  left_inv _ := rfl
  right_inv c := by
    apply Subtype.ext
    funext v
    cases v
    · exact c.property.1.symm
    · rfl
    · exact c.property.2.symm

instance cutFintype : Fintype Cut := Fintype.ofEquiv Bool cutEquiv
instance cutDecidableEq : DecidableEq Cut := Classical.decEq _

theorem exactly_two_admissible_cuts : Fintype.card Cut=2 := by
  simpa using Fintype.card_congr cutEquiv.symm

/-- Crossing is computed from actual incidence and the full vertex partition. -/
def crossingEdges (c : Cut) : Finset Bool :=
  Finset.univ.filter (fun e => c.val (left e) ≠ c.val (right e))

def cutCapacity (S₀ t : ℝ) (c : Cut) : ℝ :=
  ∑ e∈crossingEdges c, capacity S₀ t e

theorem branch_crossings (b : Bool) : crossingEdges (branchCut b)={(!b)} := by
  cases b <;> decide

/-- The two costs RETURN from the graph's crossing-edge sums. -/
theorem cut_capacity_return (S₀ t : ℝ) (b : Bool) :
    cutCapacity S₀ t (branchCut b)=branchCost S₀ t b := by
  rw [cutCapacity,branch_crossings]
  cases b <;> simp [capacity,branchCost]

theorem cut_capacity_nonnegative (S₀ t : ℝ) (hS : 0≤S₀) (ht : t∈Set.Icc 0 S₀) (c : Cut) :
    0≤cutCapacity S₀ t c := by
  apply Finset.sum_nonneg
  intro e he
  exact capacities_nonnegative S₀ t hS ht e

/-- Enumeration is complete over the independently defined boundary partitions. -/
theorem sum_all_cuts (f : Cut → ℝ) :
    (∑ c,f c)=f (branchCut false)+f (branchCut true) := by
  calc
    (∑ c,f c)=(∑ b : Bool,f (cutEquiv b)) := (cutEquiv.sum_comp f).symm
    _=f (branchCut false)+f (branchCut true) := by simp [cutEquiv,Fintype.sum_bool,add_comm]

def minimumCutValue (S₀ t : ℝ) : ℝ :=
  min (cutCapacity S₀ t (branchCut false)) (cutCapacity S₀ t (branchCut true))

theorem minimum_cut_return (S₀ t : ℝ) : minimumCutValue S₀ t=tropical S₀ t := by
  rw [minimumCutValue,cut_capacity_return,cut_capacity_return]
  rfl

theorem every_cut_lower_bound (S₀ t : ℝ) (c : Cut) : minimumCutValue S₀ t≤cutCapacity S₀ t c := by
  have hc := cutEquiv.apply_symm_apply c
  rw [← hc]
  cases cutEquiv.symm c
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem minimum_cut_attained (S₀ t : ℝ) : ∃ c : Cut,cutCapacity S₀ t c=minimumCutValue S₀ t := by
  rcases le_total (cutCapacity S₀ t (branchCut false)) (cutCapacity S₀ t (branchCut true)) with h | h
  · exact ⟨branchCut false,(min_eq_left h).symm⟩
  · exact ⟨branchCut true,(min_eq_right h).symm⟩

def networkPartition (S₀ ε t : ℝ) : ℝ := ∑ c : Cut,exp (-cutCapacity S₀ t c/ε)
def networkWeight (S₀ ε t : ℝ) (c : Cut) : ℝ := exp (-cutCapacity S₀ t c/ε)/networkPartition S₀ ε t

theorem partition_return (S₀ ε t : ℝ) : networkPartition S₀ ε t=partition S₀ ε t := by
  rw [networkPartition,sum_all_cuts,cut_capacity_return,cut_capacity_return]
  rfl

theorem normalized_island_weight_return (S₀ ε t : ℝ) :
    networkWeight S₀ ε t (branchCut true)=islandWeight S₀ ε t := by
  rw [networkWeight,cut_capacity_return,partition_return]
  rfl

theorem normalized_no_island_weight_return (S₀ ε t : ℝ) :
    networkWeight S₀ ε t (branchCut false)=noIslandWeight S₀ ε t := by
  rw [networkWeight,cut_capacity_return,partition_return]
  rfl

theorem graph_weights_normalized (S₀ ε t : ℝ) :
    (∑ c : Cut,networkWeight S₀ ε t c)=1 ∧
    ∀ c : Cut,0<networkWeight S₀ ε t c ∧ networkWeight S₀ ε t c<1 := by
  have hs := normalized_weights S₀ ε t
  constructor
  · rw [sum_all_cuts,normalized_no_island_weight_return,normalized_island_weight_return]
    linarith [hs.2.2.2.2]
  · intro c
    have hc := cutEquiv.apply_symm_apply c
    rw [← hc]
    cases cutEquiv.symm c
    · rw [show cutEquiv false=branchCut false from rfl,normalized_no_island_weight_return]
      exact ⟨hs.2.2.1,hs.2.2.2.1⟩
    · rw [show cutEquiv true=branchCut true from rfl,normalized_island_weight_return]
      exact ⟨hs.1,hs.2.1⟩

def networkFreeEnergy (S₀ ε t : ℝ) : ℝ := -ε*log (networkPartition S₀ ε t)

theorem free_energy_return (S₀ ε t : ℝ) : networkFreeEnergy S₀ ε t=freeEnergy S₀ ε t := by
  rw [networkFreeEnergy,partition_return]
  rfl

/-- Minimal cuts versus arbitrary separating edge subsets are different Gibbs
families. A set containing either actual boundary cut also separates it. -/
def separatingEdgeSubset (D : Finset Bool) : Prop :=
  ∃ b : Bool,crossingEdges (branchCut b)⊆D

instance separatingEdgeSubsetDecidable (D : Finset Bool) : Decidable (separatingEdgeSubset D) := by
  unfold separatingEdgeSubset
  infer_instance

def separatingEdgeFamily : Finset (Finset Bool) := Finset.univ.filter separatingEdgeSubset

theorem separating_edge_family_exact : separatingEdgeFamily={{false},{true},{false,true}} := by decide

theorem three_separating_edge_subsets : separatingEdgeFamily.card=3 := by
  rw [separating_edge_family_exact]
  decide

def deletionCapacity (S₀ t : ℝ) (D : Finset Bool) : ℝ := ∑ e∈D,capacity S₀ t e

theorem redundant_both_edges_capacity (S₀ t : ℝ) : deletionCapacity S₀ t {false,true}=S₀ := by
  simp [deletionCapacity,capacity]

/-- This three-term partition would be incorrect for the declared two-cut model. -/
def allEdgeSubsetPartition (S₀ ε t : ℝ) : ℝ :=
  ∑ D∈separatingEdgeFamily,exp (-deletionCapacity S₀ t D/ε)

theorem redundant_edge_partition_return (S₀ ε t : ℝ) :
    allEdgeSubsetPartition S₀ ε t=partition S₀ ε t+exp (-S₀/ε) := by
  have h₀ : ({false} : Finset Bool) ≠ {true} := by decide
  have h₁ : ({false} : Finset Bool) ≠ {false,true} := by decide
  have h₂ : ({true} : Finset Bool) ≠ {false,true} := by decide
  simp [allEdgeSubsetPartition,separating_edge_family_exact,h₀,h₁,h₂,
    redundant_both_edges_capacity,deletionCapacity,capacity,partition]
  ring

theorem redundant_edge_partition_strict (S₀ ε t : ℝ) :
    partition S₀ ε t<allEdgeSubsetPartition S₀ ε t := by
  rw [redundant_edge_partition_return]
  linarith [exp_pos (-S₀/ε)]

/-- This is an ordinary bipartite finite graph. This coloring is not a
quantum Hilbert-factor or gravitational identification. -/
def bipartition : Vertex → Bool
  | .bulk => true
  | _ => false

theorem graph_is_bipartite {u v : Vertex} (h : network.Adj u v) :
    bipartition u ≠ bipartition v := by
  rcases h with ⟨e,h|h⟩
  · rcases h with ⟨rfl,rfl⟩
    cases e <;> decide
  · rcases h with ⟨rfl,rfl⟩
    cases e <;> decide

/-- F_0 is the separate hard minimum. Substitution epsilon=0 into Lean's
TOTALIZED logarithmic definition is not that zero-temperature limit. -/
theorem zero_epsilon_is_not_tropical :
    freeEnergy 2 0 1=0 ∧ tropical 2 1=1 ∧ freeEnergy 2 0 1 ≠ tropical 2 1 := by
  norm_num [freeEnergy,partition,tropical]

theorem zero_epsilon_totalized_weights (S₀ t : ℝ) :
    islandWeight S₀ 0 t=1/2 ∧ noIslandWeight S₀ 0 t=1/2 := by
  norm_num [islandWeight,noIslandWeight,partition]

/-- Continuous tie uniqueness must not be retyped as a sampled integer-clock
tie when the total initial integer capacity is odd. -/
theorem odd_integer_clock_no_tie (k t : ℕ) :
    (t:ℝ) ≠ ((2*k+1:ℕ):ℝ)/2 := by
  intro h
  have hr : (2:ℝ)*(t:ℝ)=2*(k:ℝ)+1 := by
    push_cast at h
    linarith
  have hn : 2*t=2*k+1 := by exact_mod_cast hr
  omega

theorem odd_integer_clock_deficit_strict (k t : ℕ) (ε : ℝ) (hε : 0<ε) :
    deficit ((2*k+1:ℕ):ℝ) ε (t:ℝ)<ε*log 2 :=
  deficit_strict_off_tie _ _ _ hε (odd_integer_clock_no_tie k t)

/-- A direct normalized-exponential estimate; no asymptotic premise. -/
private theorem logistic_tail (x : ℝ) : 1/(1+exp x) ≤ exp (-x) := by
  apply (div_le_iff₀ (by positivity : 0<1+exp x)).mpr
  have hmul : exp (-x)*(1+exp x)=exp (-x)+1 := by
    rw [mul_add, mul_one, ← exp_add]
    simp
  rw [hmul]
  linarith [exp_pos (-x)]

/-- Before the tie, the more expensive island branch is exponentially suppressed. -/
theorem pre_island_weight_tail (S₀ ε t : ℝ) (_hε : 0<ε) (ht : t≤S₀/2) :
    islandWeight S₀ ε t ≤ exp (-margin S₀ t/ε) := by
  rw [island_weight_logistic, margin, abs_of_nonneg (by linarith : 0≤S₀-2*t)]
  simpa only [neg_div] using logistic_tail ((S₀-2*t)/ε)

/-- After the tie, the more expensive no-island branch is exponentially suppressed. -/
theorem post_no_island_weight_tail (S₀ ε t : ℝ) (hε : 0<ε) (ht : S₀/2≤t) :
    noIslandWeight S₀ ε t ≤ exp (-margin S₀ t/ε) := by
  have hreflect : S₀-(S₀-t)=t := by ring
  have hw : noIslandWeight S₀ ε t=islandWeight S₀ ε (S₀-t) := by
    simp [islandWeight, noIslandWeight, partition, hreflect, add_comm]
  have hm : margin S₀ (S₀-t)=margin S₀ t := by
    unfold margin
    rw [show S₀-2*(S₀-t)= -(S₀-2*t) by ring, abs_neg]
  rw [hw]
  simpa only [hm] using pre_island_weight_tail S₀ ε (S₀-t) hε (by linarith)

/-- The actual smooth derivative approaches the selected pre-tie slope. -/
theorem pre_derivative_tail (S₀ ε t : ℝ) (hε : 0<ε) (ht : t≤S₀/2) :
    |deriv (freeEnergy S₀ ε) t-1| ≤ 2*exp (-margin S₀ t/ε) := by
  rw [derivative_weight_identity S₀ ε t hε]
  rw [show 1-2*islandWeight S₀ ε t-1= -(2*islandWeight S₀ ε t) by ring,
    abs_neg, abs_of_nonneg (by have h := (normalized_weights S₀ ε t).1; positivity)]
  linarith [pre_island_weight_tail S₀ ε t hε ht]

/-- The actual smooth derivative approaches the selected post-tie slope. -/
theorem post_derivative_tail (S₀ ε t : ℝ) (hε : 0<ε) (ht : S₀/2≤t) :
    |deriv (freeEnergy S₀ ε) t-(-1)| ≤ 2*exp (-margin S₀ t/ε) := by
  have hnorm := (normalized_weights S₀ ε t).2.2.2.2
  have hpos := (normalized_weights S₀ ε t).2.2.1
  rw [derivative_weight_identity S₀ ε t hε]
  rw [show 1-2*islandWeight S₀ ε t-(-1)=2*noIslandWeight S₀ ε t by linarith,
    abs_of_nonneg (by positivity)]
  linarith [post_no_island_weight_tail S₀ ε t hε ht]

end SixBirdsBH.Dictionary.PageCut
