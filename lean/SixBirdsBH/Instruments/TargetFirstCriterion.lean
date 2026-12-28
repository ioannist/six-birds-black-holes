import SixBirdsBH.Instruments.Projective

noncomputable section
open scoped BigOperators Matrix ComplexOrder

namespace SixBirdsBH.P9FinitePVMTargetFirst
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments

variable {I O R T K : Type*}
  [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
  [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T] [Fintype K]

/-- No hidden rectangular Kraus amplitude can cancel another positive Gram term. -/
private theorem gram_sum_zero (A : K → CMatrix O I)
    (h : ∑ k,A k*(A k)ᴴ=0) : ∀ k,A k=0 := by
  have ht : (∑ k,Matrix.trace (A k*(A k)ᴴ))=0 := by
    rw [← Matrix.trace_sum,h,Matrix.trace_zero]
  intro k
  apply Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => (Matrix.posSemidef_self_mul_conjTranspose (A j)).trace_nonneg)).mp
      ht k (Finset.mem_univ k)

/-- For this actual source, zero wrong-target probabilities are equivalent to
whole target-first quantum branches being the native branches tagged by ONE b.
The native instrument is admitted independently of whether either condition holds. -/
theorem target_first_exact_branch_iff
    (M : Instrument I O R K) (E : FinitePOVM I T)
    (hproj : ∀ t,E.effect t*E.effect t=E.effect t)
    (b : R → T) (ρ : Density I) :
    (∀ t r,t≠b r → ((luders E hproj).comp M).probability (t,r) ρ=0) ↔
      ∀ t r,((luders E hproj).comp M).branch (t,r) ρ.matrix=
        if t=b r then M.branch r ρ.matrix else 0 := by
  constructor
  · intro hp
    obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp ρ.positive
    let S : CMatrix I I := Bᴴ
    have hρ : ρ.matrix=S*Sᴴ := by
      simpa only [S,Matrix.conjTranspose_conjTranspose] using hB
    have hgram (t : T) (r : R) :
        ((luders E hproj).comp M).branch (t,r) ρ.matrix=
          ∑ k,(M.op r k*E.effect t*S)*(M.op r k*E.effect t*S)ᴴ := by
      rw [Instrument.comp_branch,luders_branch]
      simp only [Instrument.branch,krausMap,hρ,Matrix.conjTranspose_mul,
        (E.positive t).isHermitian.eq,Matrix.mul_assoc]
    have hnative (r : R) : M.branch r ρ.matrix=
        ∑ k,(M.op r k*S)*(M.op r k*S)ᴴ := by
      simp only [Instrument.branch,krausMap,hρ,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    have hwrong (t : T) (r : R) (hne : t≠b r) :
        ∀ k,M.op r k*E.effect t*S=0 := by
      apply gram_sum_zero
      rw [← hgram t r]
      exact Instrument.zero_probability_branch _ _ ρ (hp t r hne)
    have hgood (r : R) (k : K) : M.op r k*S=M.op r k*E.effect (b r)*S := by
      calc
        _ = M.op r k*(∑ t,E.effect t)*S := by rw [E.complete,Matrix.mul_one]
        _ = ∑ t,M.op r k*E.effect t*S := by rw [Matrix.mul_sum,Matrix.sum_mul]
        _ = M.op r k*E.effect (b r)*S := by
          apply Finset.sum_eq_single (b r)
          · intro t _ hne
            exact hwrong t r hne k
          · intro hnot
            exact False.elim (hnot (Finset.mem_univ (b r)))
    intro t r
    by_cases ht : t=b r
    · subst t
      rw [if_pos rfl,hgram,hnative]
      apply Finset.sum_congr rfl
      intro k _
      simp only [hgood r k]
    · rw [if_neg ht]
      exact Instrument.zero_probability_branch _ _ ρ (hp t r ht)
  · intro h t r hne
    change (Matrix.trace (((luders E hproj).comp M).branch (t,r) ρ.matrix)).re=0
    rw [h t r,if_neg hne,Matrix.trace_zero,Complex.zero_re]

/-- Uniformity is explicit: one M, one target PVM and the SAME b precede
ALL catalog values. The catalog need not be finite or inhabited. -/
theorem target_first_catalog_iff {X : Type*}
    (M : Instrument I O R K) (E : FinitePOVM I T)
    (hproj : ∀ t,E.effect t*E.effect t=E.effect t)
    (b : R → T) (ρ : X → Density I) :
    (∀ x t r,t≠b r → ((luders E hproj).comp M).probability (t,r) (ρ x)=0) ↔
      ∀ x t r,((luders E hproj).comp M).branch (t,r) (ρ x).matrix=
        if t=b r then M.branch r (ρ x).matrix else 0 := by
  constructor
  · intro h x
    exact (target_first_exact_branch_iff M E hproj b (ρ x)).mp (h x)
  · intro h x
    exact (target_first_exact_branch_iff M E hproj b (ρ x)).mpr (h x)

/-- Every raw target/native record and every quantum matrix cell is retained.
This is the blockwise full-CQ tag of the native recorded density, with no marginal. -/
theorem target_first_recorded_entry
    (M : Instrument I O R K) (E : FinitePOVM I T)
    (hproj : ∀ t,E.effect t*E.effect t=E.effect t)
    (b : R → T) (ρ : Density I)
    (hp : ∀ t r,t≠b r → ((luders E hproj).comp M).probability (t,r) ρ=0)
    (t s : T) (r q : R) (o p : O) :
    (((luders E hproj).comp M).recorded.apply ρ).matrix ((t,r),o) ((s,q),p)=
      if (t,r)=(s,q) then
        if t=b r then (M.recorded.apply ρ).matrix (r,o) (q,p) else 0
      else 0 := by
  have hb := (target_first_exact_branch_iff M E hproj b ρ).mp hp
  rw [Instrument.recorded_entry,hb t r]
  by_cases he : (t,r)=(s,q)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    by_cases ht : t=b r <;> simp [ht,Instrument.recorded_entry]
  · simp [he]

end SixBirdsBH.P9FinitePVMTargetFirst
