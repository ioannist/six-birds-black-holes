import SixBirdsBH.Replica.Gravitational.HardFilterTransfer
import SixBirdsBH.Replica.Gravitational.HardFilterComplement

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

universe u
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable (X : Fin 2 → Occ k → G)
variable (P : Fin 2 → Poly k)
def Instrument (R K : ℕ) (τ : ℝ) : Prop :=
  (∀ i, R + degree (P i) ≤ K) ∧
  (∀ i, ‖filterRow R K (P i)‖ ≤ bill R (P i)) ∧
  (success P R K)ᴴ * success P R K + (failure P R K)ᴴ * failure P R K = 1 ∧
  (∀ i j (m : Box k K), act (success P R K) (sample K (X j)) (i,m) = out X P R i j m.val) ∧
  (∀ i j m, K < number m → out X P R i j m = 0) ∧
  (∀ (D : Type u) [Fintype D] [DecidableEq D],
    Accurate (D := D) τ ((nominal P R)^2) (branch X P R))

theorem choose_filter {τ : ℝ} (hτ : 0 < τ) (hhalf : τ ≤ 1/2)
    (h : HasSum (fun m => ‖X 0 m‖^2) 1) (hp : Good X P (τ/64)) :
    ∃ R, Instrument.{u} X P R (width P R) τ := by
  obtain ⟨R,hr⟩ := tail (X := X 0) h (show 0 < τ/64 by positivity)
  have hc := enough P R
  exact ⟨R,hc,fun i => filter_bound (P i) (hc i),(complete P hc).2,
    realize P hc X,fun i j => out_support X P i j ((Nat.le_add_right R _).trans (hc i)),
    fun D _ _ => uniform X P hτ hhalf h hp hr hc⟩

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
variable (c : Code H) (a : U → H → H)

/-- For each admitted source and fixed nonzero coupling the two
continuum inputs are the native span on the orbit algebra, and
the normal hard-mode representation with the one-letter action.
The packet choice, common cutoff and success price precede the
unknown input and reference. -/
theorem native (hd : DenseRows c a)
    (hv : ∀ (n : ℕ) (f : Fin n → U), Nonempty (HardRep c a f))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (f : Fin n → U) (v : HardRep c a f)
      (P : Fin 2 → Poly (Modes.count f)) (R : ℕ),
      Instrument.{u} v.data P R (width P R) (min ε (1/2)) := by
  let τ := min ε (1/2 : ℝ)
  have ht : 0 < τ := lt_min hε (by norm_num)
  obtain ⟨n,f,p,hp⟩ := simultaneous c a hd (show 0 < τ/64 by positivity)
  obtain ⟨v⟩ := hv n f
  obtain ⟨Q,_,hQ⟩ := v.convert_rows p hp
  obtain ⟨R,hr⟩ := choose_filter.{u} v.data Q ht (min_le_right _ _) (v.one 0) hQ
  exact ⟨n,f,v,Q,R,hr⟩

#print axioms Instrument
#print axioms choose_filter
#print axioms native
end SixBirdsBH.Replica.Gravitational.HardFilter
