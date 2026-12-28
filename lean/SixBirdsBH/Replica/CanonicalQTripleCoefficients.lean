import SixBirdsBH.Replica.CanonicalQJacobi

/-! Coefficients of the product of the three reciprocal q-Pochhammer
series in the integrated q-Hermite generating function. -/
noncomputable section

namespace SixBirdsBH.Replica

def canonicalQInversePrefix (lam : ℝ) (i : ℤ) : ℂ :=
  if 0 ≤ i then (canonicalQPochhammerPrefix (canonicalHeatQ lam) i.toNat : ℂ)⁻¹ else 0

theorem canonical_q_inverse_prefix_step (lam : ℝ) (hlam : 0 < lam) (i : ℤ) :
    (1-(canonicalHeatQ lam : ℂ)^i)*canonicalQInversePrefix lam i =
      canonicalQInversePrefix lam (i-1) := by
  by_cases hi : 0 ≤ i
  · lift i to ℕ using hi with n
    cases n with
    | zero => norm_num [canonicalQInversePrefix]
    | succ n =>
      have h₀ : 0 ≤ canonicalHeatQ lam := (Real.exp_pos _).le
      have h₁ : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have hp : (canonicalQPochhammerPrefix (canonicalHeatQ lam) n : ℂ) ≠ 0 := by
        exact_mod_cast (canonical_q_pochhammer_prefix_pos h₀ h₁ n).ne'
      have hq : 1-(canonicalHeatQ lam : ℂ)^(n+1) ≠ 0 := by
        exact_mod_cast (sub_pos.mpr (pow_lt_one₀ h₀ h₁ (by omega : n+1 ≠ 0))).ne'
      simp only [canonicalQInversePrefix,Int.natCast_nonneg,if_pos,Int.toNat_natCast,zpow_natCast,
        show (↑(n+1) : ℤ)-1 = (n : ℤ) by omega]
      rw [canonical_q_pochhammer_prefix_succ]
      push_cast
      field_simp [hp,hq]
  · simp only [canonicalQInversePrefix,if_neg hi,if_neg (show ¬0 ≤ i-1 by omega),mul_zero]

def canonicalQTripleCoefficient (lam : ℝ) (i j k : ℤ) : ℂ :=
  if (i+j+k)%2 = 0 then
    canonicalQInversePrefix lam ((i+j-k)/2)*canonicalQInversePrefix lam ((i+k-j)/2)*
      canonicalQInversePrefix lam ((j+k-i)/2)
  else 0

theorem canonical_q_triple_swap_left (lam : ℝ) (i j k : ℤ) :
    canonicalQTripleCoefficient lam i j k = canonicalQTripleCoefficient lam j i k := by
  unfold canonicalQTripleCoefficient
  rw [show i+j+k=j+i+k by omega,show i+j-k=j+i-k by omega]
  split <;> (try rfl)
  ring

theorem canonical_q_triple_swap_right (lam : ℝ) (i j k : ℤ) :
    canonicalQTripleCoefficient lam i j k = canonicalQTripleCoefficient lam i k j := by
  unfold canonicalQTripleCoefficient
  rw [show i+j+k=i+k+j by omega,show j+k-i=k+j-i by omega]
  split <;> (try rfl)
  ring

theorem canonical_q_triple_negative (lam : ℝ) (i j k : ℤ) (hi : i < 0) :
    canonicalQTripleCoefficient lam i j k = 0 := by
  unfold canonicalQTripleCoefficient
  split
  · rename_i hpar
    have h : (i+j-k)/2 + (i+k-j)/2 = i := by omega
    by_cases h₁ : 0 ≤ (i+j-k)/2
    · have h₂ : ¬0 ≤ (i+k-j)/2 := by omega
      simp [canonicalQInversePrefix,h₂]
    · simp [canonicalQInversePrefix,h₁]
  · rfl

theorem canonical_q_triple_vacuum (lam : ℝ) (i : ℤ) :
    canonicalQTripleCoefficient lam i 0 0 = if i=0 then 1 else 0 := by
  by_cases hi : i = 0
  · simp [hi,canonicalQTripleCoefficient,canonicalQInversePrefix,canonicalQPochhammerPrefix]
  · rw [if_neg hi]
    by_cases h : i < 0
    · exact canonical_q_triple_negative _ _ _ _ h
    · have hy : ¬0 ≤ (-i)/2 := by omega
      simp [canonicalQTripleCoefficient,canonicalQInversePrefix,hy]

/-- The two ways of multiplying the common spectral position commute
on the coefficients of the three-factor generating series. -/
theorem canonical_q_triple_coefficient_step (lam : ℝ) (hlam : 0 < lam) (i j k : ℤ) :
    (1-(canonicalHeatQ lam : ℂ)^(i+1))*canonicalQTripleCoefficient lam (i+1) j k +
        canonicalQTripleCoefficient lam (i-1) j k =
      (1-(canonicalHeatQ lam : ℂ)^(j+1))*canonicalQTripleCoefficient lam i (j+1) k +
        canonicalQTripleCoefficient lam i (j-1) k := by
  let a := (canonicalHeatQ lam : ℂ)
  let F := canonicalQInversePrefix lam
  let G := canonicalQTripleCoefficient lam
  have ha : a ≠ 0 := by
    change (canonicalHeatQ lam : ℂ) ≠ 0
    exact_mod_cast (Real.exp_pos (-lam)).ne'
  change (1-a^(i+1))*G (i+1) j k+G (i-1) j k = (1-a^(j+1))*G i (j+1) k+G i (j-1) k
  by_cases h : (i+j+k)%2 = 0
  · have h₀ : ((i+1)+j+k)%2 ≠ 0 := by omega
    have h₁ : ((i-1)+j+k)%2 ≠ 0 := by omega
    have h₂ : (i+(j+1)+k)%2 ≠ 0 := by omega
    have h₃ : (i+(j-1)+k)%2 ≠ 0 := by omega
    simp [G,canonicalQTripleCoefficient,h₀,h₁,h₂,h₃]
  · let u := ((i+1)+j-k)/2
    let v := ((i+1)+k-j)/2
    let w := (j+k-(i+1))/2
    have h₀ : (i+1+j+k)%2 = 0 := by omega
    have h₁ : (i-1+j+k)%2 = 0 := by omega
    have h₂ : (i+(j+1)+k)%2 = 0 := by omega
    have h₃ : (i+(j-1)+k)%2 = 0 := by omega
    have huv : i+1 = u+v := by dsimp [u,v]; omega
    have huw : j+1 = u+(w+1) := by dsimp [u,w]; omega
    have hg₀ : G (i+1) j k = F u*F v*F w := by simp [G,F,u,v,w,canonicalQTripleCoefficient,h₀]
    have hg₁ : G (i-1) j k = F (u-1)*F (v-1)*F (w+1) := by
      simp only [G,canonicalQTripleCoefficient,h₁,if_true]
      change F _*F _*F _ = _
      rw [show (i-1+j-k)/2 = u-1 by dsimp [u]; omega,
        show (i-1+k-j)/2 = v-1 by dsimp [v]; omega,
        show (j+k-(i-1))/2 = w+1 by dsimp [w]; omega]
    have hg₂ : G i (j+1) k = F u*F (v-1)*F (w+1) := by
      simp only [G,canonicalQTripleCoefficient,h₂,if_true]
      change F _*F _*F _ = _
      rw [show (i+(j+1)-k)/2 = u by dsimp [u]; omega,
        show (i+k-(j+1))/2 = v-1 by dsimp [v]; omega,
        show (j+1+k-i)/2 = w+1 by dsimp [w]; omega]
    have hg₃ : G i (j-1) k = F (u-1)*F v*F w := by
      simp only [G,canonicalQTripleCoefficient,h₃,if_true]
      change F _*F _*F _ = _
      rw [show (i+(j-1)-k)/2 = u-1 by dsimp [u]; omega,
        show (i+k-(j-1))/2 = v by dsimp [v]; omega,
        show (j-1+k-i)/2 = w by dsimp [w]; omega]
    have hs (m : ℤ) : (1-a^m)*F m = F (m-1) := canonical_q_inverse_prefix_step lam hlam m
    have hu := hs u
    have hv := hs v
    have hw : (1-a^(w+1))*F (w+1) = F w := by simpa using hs (w+1)
    rw [hg₀,hg₁,hg₂,hg₃,huv,huw,zpow_add₀ ha,zpow_add₀ ha,← hu,← hv,← hw]
    ring

private theorem q_triple_zero_of_negative (lam : ℝ) (i j k : ℤ)
    (h : i < 0 ∨ j < 0 ∨ k < 0) : canonicalQTripleCoefficient lam i j k = 0 := by
  rcases h with hi | hj | hk
  · exact canonical_q_triple_negative lam i j k hi
  · rw [canonical_q_triple_swap_left]
    exact canonical_q_triple_negative lam j i k hj
  · rw [canonical_q_triple_swap_right,canonical_q_triple_swap_left]
    exact canonical_q_triple_negative lam k i j hk

/-- The normalized vacuum coefficients are uniquely determined by the
recurrence, vanishing of the negative levels, and the vacuum axis. -/
theorem canonical_q_triple_coefficient_unique (lam : ℝ) (hlam : 0 < lam)
    (F : ℤ → ℤ → ℤ → ℂ)
    (hneg : ∀ i j k, i < 0 ∨ j < 0 ∨ k < 0 → F i j k = 0)
    (hsym : ∀ i j k, F i j k = F i k j)
    (h0 : ∀ i, F i 0 0 = if i=0 then 1 else 0)
    (hstep : ∀ i j k,
      (1-(canonicalHeatQ lam : ℂ)^(i+1))*F (i+1) j k+F (i-1) j k =
        (1-(canonicalHeatQ lam : ℂ)^(j+1))*F i (j+1) k+F i (j-1) k) :
    ∀ i j k, F i j k = canonicalQTripleCoefficient lam i j k := by
  let a := (canonicalHeatQ lam : ℂ)
  let G := canonicalQTripleCoefficient lam
  have hq₀ : 0 ≤ canonicalHeatQ lam := (Real.exp_pos _).le
  have hq₁ : canonicalHeatQ lam < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hnonzero (j : ℕ) (hj : 0 < j) : 1-a^(j : ℤ) ≠ 0 := by
    rw [zpow_natCast]
    change 1-(canonicalHeatQ lam : ℂ)^j ≠ 0
    exact_mod_cast (sub_pos.mpr (pow_lt_one₀ hq₀ hq₁ hj.ne')).ne'
  have hbad (i j k : ℤ) (h : i < 0 ∨ j < 0 ∨ k < 0) : F i j k = G i j k :=
    (hneg i j k h).trans (q_triple_zero_of_negative lam i j k h).symm
  have hnat (N : ℕ) : ∀ i j k : ℕ, i+j+k = N → F i j k = G i j k := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      have hsm (i j k : ℤ) (h : i.toNat+j.toNat+k.toNat < N) : F i j k = G i j k := by
        by_cases hb : i < 0 ∨ j < 0 ∨ k < 0
        · exact hbad i j k hb
        · have hi : 0 ≤ i := by omega
          have hj : 0 ≤ j := by omega
          have hk : 0 ≤ k := by omega
          simpa only [Int.toNat_of_nonneg hi,Int.toNat_of_nonneg hj,Int.toNat_of_nonneg hk] using
            ih _ h i.toNat j.toNat k.toNat rfl
      have hM (M : ℕ) : ∀ i j k : ℕ, i+j+k=N → j+k=M → F i j k=G i j k := by
        induction M using Nat.strong_induction_on with
        | h M ihM =>
          intro i j k hN hM
          have moveRight (i j k : ℕ) (hN : i+j+k=N) (hM : j+k=M) (hj : 0 < j) : F i j k=G i j k := by
            have he₀ := hstep i ((j : ℤ)-1) k
            have he₁ := canonical_q_triple_coefficient_step lam hlam i ((j : ℤ)-1) k
            have he₂ := ihM (j-1+k) (by omega) (i+1) (j-1) k (by omega) rfl
            have he₃ := hsm ((i : ℤ)-1) ((j : ℤ)-1) k (by omega)
            have he₄ := hsm i ((j : ℤ)-1-1) k (by omega)
            push_cast at he₂
            rw [Int.ofNat_sub (by omega : 1 ≤ j)] at he₂
            simp only [Nat.cast_one] at he₂
            simp only [Int.sub_add_cancel] at he₀ he₁
            change (1-a^((i : ℤ)+1))*G ((i : ℤ)+1) ((j : ℤ)-1) k+G ((i : ℤ)-1) ((j : ℤ)-1) k =
              (1-a^(j : ℤ))*G i j k+G i ((j : ℤ)-1-1) k at he₁
            rw [he₂,he₃,he₄] at he₀
            apply mul_left_cancel₀ (hnonzero j hj)
            linear_combination he₁ - he₀
          by_cases hj : 0 < j
          · exact moveRight i j k hN hM hj
          · by_cases hk : 0 < k
            · change F i j k = canonicalQTripleCoefficient lam i j k
              rw [hsym,canonical_q_triple_swap_right lam]
              exact moveRight i k j (by omega) (by omega) hk
            · have hj₀ : j=0 := by omega
              have hk₀ : k=0 := by omega
              simp only [hj₀,hk₀,Nat.cast_zero,h0,G,canonical_q_triple_vacuum]
      exact fun i j k h => hM _ i j k h rfl
  intro i j k
  by_cases hb : i < 0 ∨ j < 0 ∨ k < 0
  · exact hbad i j k hb
  · have hi : 0 ≤ i := by omega
    have hj : 0 ≤ j := by omega
    have hk : 0 ≤ k := by omega
    simpa only [Int.toNat_of_nonneg hi,Int.toNat_of_nonneg hj,Int.toNat_of_nonneg hk] using
      hnat _ i.toNat j.toNat k.toNat rfl

#print axioms canonical_q_inverse_prefix_step
#print axioms canonical_q_triple_coefficient_step
#print axioms canonical_q_triple_coefficient_unique

end SixBirdsBH.Replica
