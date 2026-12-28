import SixBirdsBH.Replica.Gravitational.FermionCarrier

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.Fermion
open SixBirdsBH.Evaporation Matrix Filter MeasureTheory
open scoped BigOperators Matrix Topology ComplexConjugate
set_option maxHeartbeats 580000
variable {n m k d : ℕ}


open Set ProbabilityTheory


variable (Q : Fin 2 → Fin 2 → ℝ)
  (hQ : ∀ i j, Q i j ∈ Set.Icc (0:ℝ) 1) (hs : ∀ i j, Q i j = Q j i)

variable {N p : ℕ → ℕ} {l : ℝ}

def degree (p : ℕ) (i : Fin 2) := if i=0 then p else 2*p

/-- N counts pairs of Majoranas, so the physical dimension is 2^N,
and 2p²/(2N) tends to l. -/
structure Sizes (N p : ℕ → ℕ) (l : ℝ) : Prop where
  increase : StrictMono N
  positive : ∀ i, 0 < p i
  even : ∀ i, Even (p i)
  space : ∀ i, p i < N i
  grow : Tendsto p atTop atTop
  scale : Tendsto (fun i => (p i : ℝ)^2 / (N i : ℝ)) atTop (𝓝 l)

def raw (n d : ℕ) (g : MajoranaSupport n d → ℝ) : Mat n :=
  (Real.sqrt ((2*n).choose d : ℝ))⁻¹ • ∑ x, g x • atom x.val

theorem normalized {X : Mat n} (hd : d ≤ 2*n)
    (hx : X ∈ grade Finset.univ d) : ∃ g, raw n d g = X := by
  have he : {Z : Mat n | ∃ T ⊆ Finset.univ, T.card = d ∧ Z = atom T} =
      Set.range (fun x : MajoranaSupport n d => atom x.val) := by
    ext Z
    constructor
    · rintro ⟨T,_,hc,rfl⟩;exact ⟨⟨T,hc⟩,rfl⟩
    rintro ⟨x,rfl⟩;exact ⟨_,Finset.subset_univ _,x.property,rfl⟩
  rw [grade,he,Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c,rfl⟩ := hx
  let t := Real.sqrt ((2*n).choose d : ℝ)
  have ht : 0 < t := Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos hd)
  refine ⟨fun x => t*c x,?_⟩
  simp only [raw,SemigroupAction.mul_smul,←Finset.smul_sum]
  exact inv_smul_smul₀ ht.ne' _

theorem enough (s : Sizes N p l) (m : ℕ) :
    ∀ᶠ i in atTop, Room m (degree (p i)) (Finset.univ : Finset (MajoranaLabel (N i))) := by
  obtain ⟨K,hK⟩ := exists_nat_gt l
  filter_upwards [s.grow.eventually (eventually_ge_atTop (4*m*K)),
    s.grow.eventually (eventually_ge_atTop m),s.scale.eventually_lt_const hK] with i hi hg hl
  refine ⟨fun j => ?_,?_⟩
  · rw [degree]
    split
    · exact ⟨s.even i,hg⟩
    exact ⟨even_two_mul _,by omega⟩
  have hp := s.positive i
  have hn := hp.trans (s.space i)
  have hr : p i^2 < K * N i := by
    exact_mod_cast (div_lt_iff₀ (by exact_mod_cast hn : 0 < (N i:ℝ))).mp hl
  have ht : 4*m*p i ≤ N i := by
    have hk : K * (4*m*p i) < K * N i := by
      calc
        _ = 4*m*K*p i := by ring
        _ ≤ p i^2 := by rw [sq];gcongr
        _ < _ := hr
    exact (lt_of_mul_lt_mul_left' hk).le
  simp [MajoranaLabel,degree]
  calc
    _ ≤ m*(4*p i) := Nat.mul_le_mul_left _ (by omega)
    _ = 4*m*p i := by ring
    _ ≤ _ := by omega

#print axioms normalized
#print axioms enough
end SixBirdsBH.Replica.Gravitational.Fermion
