import SixBirdsBH.Closure.Smoothness.ActiveBareLimits
import SixBirdsBH.Closure.Smoothness.TaggedRadiationContact

/-! Margins on the whole active chart, with a different Hilbert
factor for the spectator. The original source fixes the two-mode
density once, before choosing a word or a read cut. -/
noncomputable section
open scoped Matrix Kronecker ComplexOrder
namespace SixBirdsBH.Closure.Smoothness.WholeBareCalendar
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access.TerminalField FilteredPortSource FourDReadouts OrderedBareHistory
open MatchedPortReadouts RawBareReadouts WholeRadiationChart ActiveBareLimits
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1600000

theorem pure (x : Qubit → ℂ) (hx : ∑ i, x i * star (x i) = 1) :
    purity (Density.pure x hx) = 1 := by
  let ρ := Density.pure x hx
  have he : ρ.matrix * ρ.matrix = ρ.matrix := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k, x i * star (x k) * (x k * star (x j))) = x i * star (x j)
    calc
      _ = (∑ k, x k * star (x k)) * (x i * star (x j)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by rw [hx,one_mul]
  change ((ρ.matrix * ρ.matrix).trace).re = 1
  rw [he,ρ.trace_one,Complex.one_re]

def Quiet (p : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (ρ : Density (Unit × Fin (m+1))) (k : Fin (m+1) → ℕ),
    |p - purity ρ| ≤ ε ∧ (∀ s, s ≠ 0 → 1 ≤ k s) ∧ energy ρ k ≤ limit

theorem quiet {p : ℝ} (h : Quiet p) : RawAt initial (basisState ()) p := by
  intro ε hε
  obtain ⟨m,ρ,k,hp,hk,ho⟩ := h ε hε
  refine ⟨0,m,ρ,k,hp,hk,ho,?_⟩
  let σ := (initial 0).push (basisState ())
  have ht : partialTraceSpec ρ.matrix = σ.matrix := by
    ext i j
    cases i
    cases j
    have hh := ρ.trace_one.trans σ.trace_one.symm
    simpa [partialTraceSpec,Matrix.trace,Fintype.sum_prod_type] using hh
  change (1/2:ℝ) * traceNorm (partialTraceSpec ρ.matrix - σ.matrix) ≤ _
  obtain ⟨T,_,hT⟩ := traceNorm_attained (0 : CMatrix Unit Unit)
  rw [ht,sub_self,← hT,Matrix.mul_zero,Matrix.trace_zero,Complex.zero_re]
  unfold base
  linarith

variable {T : Type} [LinearOrder T] [Fintype T]

def Calendar (τ : Density Flags) (φ : Density Qubit) (P : T → ℝ) (receipt release : T) : Prop :=
  (∀ t < receipt, Quiet (P t) ∨ RawAt signal τ.marginalRight (P t) ∨ RawAt pair τ (P t)) ∧
  RawAt pair τ (P receipt) ∧ RawAt diary (joint τ φ).marginalRight (P release)

theorem margins (ρ : Density Ports) (x : Qubit → ℂ) (hx : ∑ i, x i * star (x i) = 1)
    (P : T → ℝ) (receipt release : T)
    (hc : (1/2:ℝ) * traceNorm (ρ.matrix - source.matrix) < 1/20)
    (h : Calendar (outer ρ) (Density.pure x hx) P receipt release) :
    (∀ t ≤ receipt, k11EarlyPurityFloor < P t ∧ floorBits (P t) = 0) ∧
    (0 < P release ∧ P release < k11LatePurityCeil ∧ 1 ≤ floorBits (P release)) ∧
    receipt < release ∧
    ∃ t, receipt < t ∧ (∀ s, floorBits (P s) ≤ floorBits (P t)) ∧
      ∀ s < t, floorBits (P s) < floorBits (P t) := by
  have he : (1/2:ℝ) * traceNorm ((outer ρ).matrix - bBlock.matrix) < 1/20 := by
    linarith [outer_bound ρ]
  have h0 (t : T) (ht : t ≤ receipt) : k11EarlyPurityFloor < P t ∧ floorBits (P t) = 0 := by
    apply early he
    rcases ht.eq_or_lt with rfl|hlt
    · exact Or.inr (Or.inr h.2.1)
    exact (h.1 t hlt).imp quiet id
  have h1 := ActiveBareLimits.later he (pure x hx) h.2.2
  have later (t : T) (ht : 1 ≤ floorBits (P t)) : receipt < t := by
    by_contra! h
    have := (h0 t h).2
    omega
  refine ⟨h0,h1,later release h1.2.2,?_⟩
  let g (t : T) := floorBits (P t)
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ g ⟨release,Finset.mem_univ _⟩
  let A := Finset.univ.filter fun t => g t = g k
  have hm (i : T) : i ∈ A ↔ g i = g k := by simp [A]
  have hn : A.Nonempty := ⟨k,(hm k).mpr rfl⟩
  let t := A.min' hn
  have ht : g t = g k := (hm t).mp (Finset.min'_mem A hn)
  have hmax (i : T) : g i ≤ g t := (hk i (Finset.mem_univ _)).trans_eq ht.symm
  refine ⟨t,later t (h1.2.2.trans (hmax release)),hmax,?_⟩
  intro s hst
  exact lt_of_le_of_ne (hmax s) fun h =>
    (not_le_of_gt hst) (Finset.min'_le A s ((hm s).mpr (h.trans ht)))

#print axioms pure
#print axioms quiet
#print axioms margins
