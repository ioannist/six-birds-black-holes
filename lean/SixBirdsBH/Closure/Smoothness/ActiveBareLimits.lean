import SixBirdsBH.Closure.Smoothness.WholeRadiationChart

/-! Independent active and spectator cutoffs of the actual oscillator readout.
The code occupies only a subspace of the first factor. Even the empty cut
has a physical spectator and need not have exact purity one. -/
noncomputable section
open scoped Matrix Kronecker ComplexOrder Topology
namespace SixBirdsBH.Closure.Smoothness.ActiveBareLimits
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling Filter
open SixBirdsBH.Access.TerminalField FilteredPortSource FourDReadouts OrderedBareHistory
open MatchedPortReadouts RawBareReadouts CalibratedBarePrefixes ThreeRealizations WholeRadiationChart
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1600000

variable {m : ℕ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem finite_bound (A : Frame I J) (τ : Density I) (ρ : Density (J × Fin (m+1)))
    (k : Fin (m+1) → ℕ) (hk : ∀ s, s ≠ 0 → 1 ≤ k s) (hocc : energy ρ k ≤ limit)
    (e : ℝ) (hd : (1/2:ℝ)*traceNorm (partialTraceSpec ρ.matrix - (A.push τ).matrix) ≤ e) :
    |purity ρ - purity τ| ≤ 2*(e + allowance limit) := by
  let σ := A.push τ
  have hbase : (1/2:ℝ)*traceNorm (partialTraceSpec ρ.matrix - σ.matrix) ≤ e := hd
  have he := terminal_full_catalogue_cq_ledger_and_spectator_cap (0 : Fin (m+1))
    (fun _ : Unit => ρ.matrix) (fun _ => ρ.matrix) (fun _ => σ.matrix) 1 limit e
    (fun _ => rfl) (fun _ => ρ.positive) (by simp [ρ.trace_one])
    (by simpa using (leakage ρ k hk).trans hocc) (by simpa using hbase) (by norm_num [limit])
  have hv : vacProj (0 : Fin (m+1)) = (basisState (0 : Fin (m+1))).matrix := by
    ext i j
    by_cases hi : i=0 <;> by_cases hj : j=0 <;>
      simp [vacProj,basisState,Density.pure,Matrix.vecMulVec,hi,hj]
  have hy := he.2
  simp only [hv,Fintype.sum_unique,Nat.cast_one,one_mul] at hy
  have hfull : (1/2:ℝ) * traceNorm (ρ.matrix - (σ.tensor (basisState (0 : Fin (m+1)))).matrix) ≤
      e + allowance limit := hy.trans_eq (by unfold allowance; ring)
  have ht := prefix_purity_trace_distance ρ (σ.tensor (basisState (0 : Fin (m+1))))
  rw [comparator_tensor,pure_word,mul_one,show purity σ = purity τ from preserve A τ] at ht
  linarith

def base : ℝ := 1/256 + 1/1024
def loss : ℝ := 2*(base + allowance limit)

variable {S : ℕ → Type} [∀ n, Fintype (S n)] [∀ n, DecidableEq (S n)]

/-- A sufficient criterion at finite cutoffs. The input execution
estimate is for the *active* marginal in its full chart. -/
def RawAt (A : ∀ n, Frame I (S n)) (τ : Density I) (p : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (n m : ℕ) (ρ : Density (S n × Fin (m+1))) (k : Fin (m+1) → ℕ),
    |p - purity ρ| ≤ ε ∧ (∀ s, s ≠ 0 → 1 ≤ k s) ∧ energy ρ k ≤ limit ∧
    (1/2:ℝ) * traceNorm (partialTraceSpec ρ.matrix - ((A n).push τ).matrix) ≤ base + ε

theorem stability {A : ∀ n, Frame I (S n)} {τ : Density I} {p : ℝ} (h : RawAt A τ p) :
    |p - purity τ| ≤ loss ∧ p ≤ 1 := by
  constructor
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨n,m,ρ,k,hp,hk,ho,hd⟩ := h (ε/3) (by linarith)
    have hs := finite_bound (A n) τ ρ k hk ho _ hd
    unfold loss
    linarith [abs_le.mp hp,abs_le.mp hs,abs_sub_le p (purity ρ) (purity τ)]
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨n,m,ρ,k,hp,_⟩ := h ε hε
    linarith [(abs_le.mp hp).2,purity_le_one ρ]

theorem small : loss < 3/256 := by
  unfold loss base
  linarith [spectator limit (by norm_num [limit]) le_rfl]

def EarlyCut (τ : Density Flags) (p : ℝ) : Prop :=
  RawAt initial (basisState ()) p ∨ RawAt signal τ.marginalRight p ∨ RawAt pair τ p

theorem early {τ : Density Flags} {p : ℝ}
    (hc : (1/2:ℝ) * traceNorm (τ.matrix-bBlock.matrix) < 1/20) (h : EarlyCut τ p) :
    k11EarlyPurityFloor < p ∧ floorBits p = 0 := by
  have hu : k11EarlyPurityFloor < p ∧ p ≤ 1 := by
    unfold k11EarlyPurityFloor
    rcases h with a|b|c
    · obtain ⟨hb,ht⟩ := stability a
      rw [pure_word] at hb
      exact ⟨by linarith [(abs_le.mp hb).1,small],ht⟩
    · have h' := (measured_spectrum (b:=1/20) (by norm_num) (by norm_num)
        bData τ.marginalRight filtered_data_norm (by linarith [shorter τ])).1
      exact ⟨by linarith [(abs_le.mp (stability b).1).1,small],(stability b).2⟩
    · have h' := (measured_spectrum (by norm_num) (by norm_num) bBlock τ filtered_block_norm hc).1
      exact ⟨by linarith [(abs_le.mp (stability c).1).1,small],(stability c).2⟩
  exact ⟨hu.1,low_floor hu.1 hu.2⟩

theorem later {τ : Density Flags} {φ : Density Qubit} {p : ℝ}
    (hc : (1/2:ℝ) * traceNorm (τ.matrix-bBlock.matrix) < 1/20) (hφ : purity φ = 1)
    (h : RawAt diary (joint τ φ).marginalRight p) :
    0 < p ∧ p < k11LatePurityCeil ∧ 1 ≤ floorBits p := by
  have ht := measured_spectrum (by norm_num) (by norm_num) bBlock τ filtered_block_norm hc
  have he := abs_le.mp (stability h).1
  rw [last_purity _ _ hφ] at he
  have h0 : 0 < p := by linarith [small,ht.1,he.1]
  have h1 : p < k11LatePurityCeil := by unfold k11LatePurityCeil; linarith [small,ht.2,he.2]
  exact ⟨h0,h1,high_floor h0 h1⟩

#print axioms measured_spectrum
#print axioms finite_bound
#print axioms stability
#print axioms small
#print axioms early
#print axioms later
