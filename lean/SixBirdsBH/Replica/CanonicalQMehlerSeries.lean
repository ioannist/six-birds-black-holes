import SixBirdsBH.Replica.CanonicalQHermiteGenerating
import SixBirdsBH.Replica.CanonicalQTripleCoefficients

/-! Reindexing the integrated generating coefficients into the
reciprocal q-product and the receiving Hermite degree. -/
noncomputable section
open Finset Filter
open scoped BigOperators Topology

namespace SixBirdsBH.Replica

theorem canonical_q_triple_coefficient_sum (lam : ℝ) (hlam : 0 < lam) (u v : ℂ)
    (huv : ‖u*v‖ < 1) (k : ℕ) :
    (∑' ij : ℕ × ℕ, u^ij.1*v^ij.2*canonicalQTripleCoefficient lam ij.1 ij.2 k) =
      canonicalQReciprocal lam (u*v) *
        ∑ b ∈ range (k+1), canonicalQSeriesTerm lam u b*canonicalQSeriesTerm lam v (k-b) := by
  let ψ (ab : ℕ × Fin (k+1)) : ℕ × ℕ := (ab.1+ab.2.val, ab.1+(k-ab.2.val))
  let G (ij : ℕ × ℕ) := u^ij.1*v^ij.2*canonicalQTripleCoefficient lam ij.1 ij.2 k
  have hψ : Function.Injective ψ := by
    intro p q hp
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg Prod.snd hp
    have hp₂ := p.2.isLt
    have hq₂ := q.2.isLt
    dsimp [ψ] at h₁ h₂
    exact Prod.ext (by omega) (Fin.ext (by omega))
  have hS : Function.support G ⊆ Set.range ψ := by
    intro p hp
    have hp' : canonicalQTripleCoefficient lam (p.1 : ℤ) (p.2 : ℤ) k ≠ 0 := by
      intro hz
      apply hp
      simp [G,hz]
    let a := ((p.1 : ℤ)+p.2-k)/2
    let b := ((p.1 : ℤ)+k-p.2)/2
    let c := ((p.2 : ℤ)+k-p.1)/2
    have hpar : ((p.1 : ℤ)+p.2+k)%2=0 := by
      by_contra hn
      exact hp' (if_neg hn)
    have hprod : canonicalQInversePrefix lam a * canonicalQInversePrefix lam b *
        canonicalQInversePrefix lam c ≠ 0 := by
      simpa only [canonicalQTripleCoefficient,hpar,if_true,a,b,c] using hp'
    have ha : 0 ≤ a := by
      by_contra hn
      apply hprod
      simp [canonicalQInversePrefix,hn]
    have hb : 0 ≤ b := by
      by_contra hn
      apply hprod
      simp [canonicalQInversePrefix,hn]
    have hc : 0 ≤ c := by
      by_contra hn
      apply hprod
      simp [canonicalQInversePrefix,hn]
    have h₀ : a+b=p.1 := by dsimp [a,b]; omega
    have h₁ : a+c=p.2 := by dsimp [a,c]; omega
    have h₂ : b+c=k := by dsimp [b,c]; omega
    refine ⟨(a.toNat,⟨b.toNat,by omega⟩),?_⟩
    apply Prod.ext
    · change a.toNat+b.toNat=p.1
      omega
    · change a.toNat+(k-b.toNat)=p.2
      omega
  have hw (ab : ℕ × Fin (k+1)) : G (ψ ab) = canonicalQSeriesTerm lam (u*v) ab.1 *
      (canonicalQSeriesTerm lam u ab.2.val*canonicalQSeriesTerm lam v (k-ab.2.val)) := by
    let a := ab.1
    let b := ab.2.val
    let c := k-b
    have hb : b ≤ k := Nat.lt_succ_iff.mp ab.2.isLt
    have hbc : b+c=k := Nat.add_sub_of_le hb
    have he (m : ℕ) : canonicalQInversePrefix lam (m : ℤ) =
        (canonicalQPochhammerPrefix (canonicalHeatQ lam) m : ℂ)⁻¹ := by
      simp [canonicalQInversePrefix]
    change u^(a+b)*v^(a+c)*canonicalQTripleCoefficient lam (↑(a+b) : ℤ) (↑(a+c) : ℤ) k = _
    push_cast
    have hpar : ((a : ℤ)+b+((a : ℤ)+c)+k)%2=0 := by omega
    have ha₀ : ((a : ℤ)+b+((a : ℤ)+c)-k)/2=a := by omega
    have hb₀ : ((a : ℤ)+b+k-((a : ℤ)+c))/2=b := by omega
    have hc₀ : ((a : ℤ)+c+k-((a : ℤ)+b))/2=c := by omega
    simp only [canonicalQTripleCoefficient,hpar,if_true,ha₀,hb₀,hc₀,he]
    change _ = canonicalQSeriesTerm lam (u*v) a*(canonicalQSeriesTerm lam u b*canonicalQSeriesTerm lam v c)
    simp only [canonicalQSeriesTerm,pow_add,mul_pow,div_eq_mul_inv]
    ring
  change (∑' p, G p) = _
  rw [← tsum_subtype_eq_of_support_subset hS,
    ← (Equiv.ofInjective ψ hψ).tsum_eq (fun p : Set.range ψ => G p.val)]
  simp_rw [Equiv.ofInjective_apply,hw]
  let g (j : Fin (k+1)) := canonicalQSeriesTerm lam u j.val*canonicalQSeriesTerm lam v (k-j.val)
  have ha := canonical_q_reciprocal_summable lam hlam (u*v) huv
  have hb : Summable g := (hasSum_fintype g).summable
  have h := ha.tsum_mul_tsum hb (summable_mul_of_summable_norm ha.norm hb.norm)
  have hg : (∑' j, g j) = ∑ b ∈ range (k+1), canonicalQSeriesTerm lam u b*canonicalQSeriesTerm lam v (k-b) := by
    rw [tsum_fintype]
    exact Fin.sum_univ_eq_sum_range (fun b => canonicalQSeriesTerm lam u b*canonicalQSeriesTerm lam v (k-b)) (k+1)
  rw [hg] at h
  exact h.symm

#print axioms canonical_q_triple_coefficient_sum

end SixBirdsBH.Replica
