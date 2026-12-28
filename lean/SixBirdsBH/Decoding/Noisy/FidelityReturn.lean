import SixBirdsBH.Decoding.Noisy.NoisySource
import SixBirdsBH.Decoding.Noisy.PhaseNoiseLaw
import SixBirdsBH.Decoding.Noisy.CodeReturn
import SixBirdsBH.Decoding.QuantumZeroBoundary
import SixBirdsBH.Decoding.CoherentCircuit

/-! Exact original noisy C2 recovery return: actual complete-channel and physical/native-code bounds, attained optimal fidelity, all-cap zero-depth classification and full tolerance/depth profile. A literal one-H witness lies in the original gate-only coherent language. Source carrier returns use value-preserving wire charts. Root authors this assembly; independent component Source review is tracked separately.
Working source SHA256 19307f2fb5b821b5deb16819efa1898a972c7cd9632715390ae10bd684a5fd1f. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.Noisy.FidelityReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Research.WeakNoisyOriginal SixBirdsBH.Research.PhaseNoiseOptimality
open SixBirdsBH.Decoding.Noisy.CodeReturn
universe u v

private theorem majority : 0 ≤ noisyP ∧ noisyP ≤ noisyQ ∧ noisyQ + noisyP = 1 := by
  refine ⟨le_of_lt noisy_weights_probability.2.1,?_,noisy_weights_probability.2.2⟩
  have h := Real.sqrt_nonneg (2 : ℝ)
  dsimp [noisyQ,noisyP]
  linarith

theorem noisy_optimum_strict_bounds : (17/20 : ℝ) < noisyQ ∧ noisyQ < 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  dsimp [noisyQ]
  constructor <;> nlinarith

/-- Exact attained optimum on the actual emitted Ref/D matrix, at arbitrary
finite Kraus rank. No assumed fidelity or desired reduced state is a premise. -/
theorem actual_qubit_optimum :
    (∀ (K : Type*) [Fintype K] (M : KrausFamily Qubit Qubit K),
      oneBellFidelity ((M.withReference Qubit).apply (qubitInput true)) ≤ noisyQ) ∧
      oneBellFidelity (oneRun [.h] (qubitInput true)) = noisyQ := by
  apply full_matrix_source_return (qubitInput true) noisyQ noisyP
    majority.1 majority.2.1 majority.2.2
  simpa only [Complex.coe_smul] using actual_full_matrix

private theorem fin_one_fidelity_chart (ρ : Density (Basis (Fin 1) × Basis (Fin 1))) :
    quantumBellFidelity ρ =
      oneBellFidelity (ρ.reindex (Equiv.prodCongr noisyDiaryChart noisyDiaryChart)) := by
  let e := Equiv.prodCongr noisyDiaryChart noisyDiaryChart
  have hb : relocate e (bellDensity (Basis (Fin 1))).matrix = (bellDensity Qubit).matrix :=
    congrArg Density.matrix (bellDensity_reindex noisyDiaryChart)
  have ht := trace_relocate e ((bellDensity (Basis (Fin 1))).matrix * ρ.matrix)
  rw [relocate_mul,hb] at ht
  exact (congrArg Complex.re ht).symm

/-- The upper bound also returns to the actual unrenamed physical source and
all complete channels on its actual radiation wire. -/
theorem every_actual_physical_channel_le {K : Type*} [Fintype K]
    (M : KrausFamily (Basis NoisyAccess) (Basis (Fin 1)) K) :
    quantumBellFidelity ((M.withReference (Basis (Fin 1))).apply (earlyInput true)) ≤ noisyQ := by
  have h := actual_qubit_optimum.1 K
    (channelCoordinates M noisyAccessChart noisyDiaryChart)
  change oneBellFidelity (((channelCoordinates M noisyAccessChart noisyDiaryChart).withReference Qubit).apply
    ((earlyInput true).reindex (Equiv.prodCongr noisyDiaryChart noisyAccessChart))) ≤ noisyQ at h
  rw [channelCoordinates_reference] at h
  simpa only [← fin_one_fidelity_chart] using h

private theorem code_bound_of_channel_bound {W : Type u} {D : Type v}
    [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
    (ρ : Density (Basis D × Basis W)) (q : ℝ)
    (bound : ∀ (K : Type u) [Fintype K] (M : KrausFamily (Basis W) (Basis D) K),
      quantumBellFidelity ((M.withReference (Basis D)).apply ρ) ≤ q)
    {cap depth : ℕ} (c : QuantumCode W D cap depth) :
    quantumBellFidelity (quantumCodeRun c ρ) ≤ q := by
  have h := bound _ (quantumCodeFamily c)
  rwa [quantumCodeFamily_run] at h

theorem every_original_physical_code_le {cap depth : ℕ}
    (c : QuantumCode NoisyAccess (Fin 1) cap depth) :
    quantumBellFidelity (quantumCodeRun c (earlyInput true)) ≤ noisyQ := by
  exact code_bound_of_channel_bound (earlyInput true) noisyQ
    (fun (K : Type) (_ : Fintype K)
      (M : KrausFamily (Basis NoisyAccess) (Basis (Fin 1)) K) =>
        every_actual_physical_channel_le M) c

/-- The actual unary radiation port uses only value-preserving wire charts. -/
def diaryUnit : Fin 1 ≃ Unit where
  toFun _ := ()
  invFun _ := 0
  left_inv q := Subsingleton.elim _ _
  right_inv _ := rfl

def accessUnit : NoisyAccess ≃ Unit where
  toFun _ := ()
  invFun _ := noisyEarlyDiary
  left_inv q := by
    apply Subtype.ext
    have h := q.property
    simp only [noisy_access_only_diary,Finset.mem_singleton] at h
    exact h.symm
  right_inv _ := rfl

theorem actual_unit_input_wire_return (prepH : Bool) :
    unitInput prepH = (earlyInput prepH).reindex
      (Equiv.prodCongr (wireBasisEquiv diaryUnit) (wireBasisEquiv accessUnit)) := by
  rw [unitInput,qubitInput,density_reindex_trans]
  congr 1

theorem every_native_code_le {cap depth : ℕ} (c : QuantumCode Unit Unit cap depth) :
    quantumBellFidelity (quantumCodeRun c (unitInput true)) ≤ noisyQ := by
  have h := actual_qubit_optimum.1 _ (codeQubitFamily c)
  rw [← unitInput_qubit_return true,code_qubit_return] at h
  simpa only [← unit_bell_fidelity_chart] using h

theorem actual_H_attains (cap : ℕ) :
    quantumBellFidelity (quantumCodeRun (hCode cap) (unitInput true)) = noisyQ := by
  rw [unit_bell_fidelity_chart,hCode_return,unitInput_qubit_return]
  exact actual_qubit_optimum.{0}.2

theorem no_exact_early_at_any_grade (cap depth : ℕ) :
    ¬QuantumExactAt (unitInput true) cap depth := by
  rintro ⟨c,hc⟩
  have h := every_native_code_le c
  rw [hc,quantum_bell_fidelity_one] at h
  linarith [noisy_optimum_strict_bounds.2]

theorem positive_depth_exact_optimum (cap depth : ℕ) (hd : 1 ≤ depth) :
    ∃ c : QuantumCode Unit Unit cap depth,
      quantumBellFidelity (quantumCodeRun c (unitInput true)) = noisyQ ∧
      ∀ other : QuantumCode Unit Unit cap depth,
        quantumBellFidelity (quantumCodeRun other (unitInput true)) ≤ noisyQ := by
  refine ⟨(hCode cap).weaken le_rfl hd,?_,every_native_code_le⟩
  exact actual_H_attains cap

theorem positive_depth_tolerance_boundary (cap depth : ℕ) (hd : 1 ≤ depth) (ε : ℝ) :
    QuantumApproxAt (unitInput true) cap depth ε ↔
      0 ≤ ε ∧ ε ≤ 1 ∧ noisyP ≤ ε := by
  constructor
  · rintro ⟨c,h0,h1,hf⟩
    exact ⟨h0,h1,by linarith [every_native_code_le c,majority.2.2]⟩
  · rintro ⟨h0,h1,hp⟩
    obtain ⟨c,hf,_⟩ := positive_depth_exact_optimum cap depth hd
    refine ⟨c,h0,h1,?_⟩
    rw [hf]
    linarith [majority.2.2]

private theorem encoded_reference (w : List OneGate) :
    (oneEncodedBell w).marginalRight = maximallyMixed Qubit := by
  rw [oneEncodedBell,oneRun,quantum_reference_marginal,bellDensity_marginal]

theorem actual_qubit_reference (prepH : Bool) :
    (qubitInput prepH).marginalRight = maximallyMixed Qubit := by
  apply density_ext
  ext r s
  change (∑ a,(qubitInput prepH).matrix (r,a) (s,a)) = _
  rw [noisy_early_mixture]
  have hh : hadamardCoefficient*hadamardCoefficient = (1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  have hh2 : hadamardCoefficient^2 = (1/2 : ℂ) := by simpa only [pow_two] using hh
  cases prepH <;> fin_cases r <;> fin_cases s <;>
    norm_num [noisyPreparation,oneEncodedBell_entry,oneWordMatrix,OneGate.matrix,
      SingleClifford.matrix,zMatrix,Matrix.mul_apply,Fin.sum_univ_succ,
      Matrix.one_apply,Matrix.smul_apply,Matrix.add_apply,maximallyMixed,
      Matrix.diagonal_apply,hadamardCoefficient_star,hh,noisyQ,noisyP,Qubit] <;>
    push_cast <;> (try simp only [starRingEnd_apply,hadamardCoefficient_star]) <;>
    ring_nf <;> norm_num [hh2]

theorem actual_unit_reference (prepH : Bool) :
    (unitInput prepH).marginalRight = maximallyMixed (Basis Unit) := by
  rw [unitInput,density_marginal_reindex_prod,actual_qubit_reference]
  apply density_ext
  ext r s
  simp [maximallyMixed,Density.reindex,unitBasisEquiv.symm.injective.eq_iff,
    Fintype.card_fun,Qubit,Function.comp_def,Matrix.diagonal_apply]

theorem actual_identity_fidelity : quantumBellFidelity (unitInput true) = noisyP/2 := by
  rw [unit_bell_fidelity_chart,unitInput_qubit_return]
  unfold oneBellFidelity
  rw [actual_full_matrix]
  have hh : hadamardCoefficient*hadamardCoefficient = (1/2 : ℂ) := by
    simpa only [hadamardCoefficient_star] using hadamardCoefficient_norm
  have hn : hadamardCoefficient.re^2+hadamardCoefficient.im^2=(1/2 : ℝ) := by
    have h := congrArg Complex.re hadamardCoefficient_norm
    simpa [Complex.mul_re,Complex.star_def,pow_two] using h
  norm_num [Matrix.trace,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,
    oneEncodedBell_entry,bell_density_entry,oneWordMatrix,OneGate.matrix,SingleClifford.matrix,
    zMatrix,Matrix.one_apply,Matrix.smul_apply,Matrix.add_apply,hadamardCoefficient_star,
    Complex.mul_re,Complex.add_re,Complex.sub_re,hh] <;>
    nlinarith [congrArg (fun x : ℝ => x*noisyP) hn]

theorem every_zero_depth_fidelity {cap : ℕ} (c : QuantumCode Unit Unit cap 0) :
    quantumBellFidelity (quantumCodeRun c (unitInput true)) = noisyP/2 ∨
      quantumBellFidelity (quantumCodeRun c (unitInput true)) = 1/4 := by
  rcases zero_code_outputs c (unitInput true) with h | h
  · exact Or.inl ((congrArg quantumBellFidelity h).trans actual_identity_fidelity)
  · rw [h,actual_unit_reference]
    exact Or.inr unit_fresh_output_fidelity

theorem every_zero_depth_fidelity_le {cap : ℕ} (c : QuantumCode Unit Unit cap 0) :
    quantumBellFidelity (quantumCodeRun c (unitInput true)) ≤ 1/4 := by
  rcases every_zero_depth_fidelity c with h | h
  · rw [h]
    linarith [noisy_optimum_strict_bounds.1,majority.2.2]
  · exact le_of_eq h

theorem no_zero_depth_approx_3_20 (cap : ℕ) :
    ¬QuantumApproxAt (unitInput true) cap 0 (3/20) := by
  rintro ⟨c,_,_,hf⟩
  linarith [every_zero_depth_fidelity_le c]

theorem actual_H_approx_3_20 (cap : ℕ) :
    QuantumApproxSuccess (unitInput true) (hCode cap) (3/20) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  rw [actual_H_attains]
  linarith [noisy_optimum_strict_bounds.1]

/-- The approximate predicate has an actual same-language one-gate witness
and an all-cap zero-depth exclusion, while every exact-depth grade fails. -/
theorem original_noisy_approximate_over_budget (cap : ℕ) :
    QuantumApproxSuccess (unitInput true) (hCode cap) (3/20) ∧
      ¬QuantumApproxAt (unitInput true) cap 0 (3/20) ∧
      ∀ depth, ¬QuantumExactAt (unitInput true) cap depth :=
  ⟨actual_H_approx_3_20 cap,no_zero_depth_approx_3_20 cap,no_exact_early_at_any_grade cap⟩

private theorem cap_zero_output (c : QuantumCode Unit Unit 0 0)
    (ρ : Density (Basis Unit × Basis Unit)) : quantumCodeRun c ρ = ρ := by
  rcases c with ⟨⟨a,⟨w,hw⟩,out,decode⟩,e⟩
  have hz : w=[] := List.length_eq_zero_iff.mp (Nat.le_zero.mp
    ((mem_multiBoundedWords (W:=AncillaWires Unit a.val) w 0).mp hw))
  subst w
  obtain ⟨q,hq⟩ := unit_output_singleton out e
  subst out
  rw [singleton_wire_chart_unique q e]
  fin_cases a
  cases q
  exact singleton_no_ancilla_output ρ

def zeroCode : QuantumCode Unit Unit 0 0 :=
  ⟨⟨⟨0,by omega⟩,⟨[],(mem_multiBoundedWords _ _).mpr (by simp [multiDepth])⟩,
    {()},fun _ => ()⟩,singletonWireEquiv ()⟩

theorem cap_zero_exact_zero_optimum :
    quantumBellFidelity (quantumCodeRun zeroCode (unitInput true)) = noisyP/2 ∧
      ∀ c : QuantumCode Unit Unit 0 0,
        quantumBellFidelity (quantumCodeRun c (unitInput true)) = noisyP/2 := by
  constructor
  · rw [cap_zero_output,actual_identity_fidelity]
  · intro c
    rw [cap_zero_output,actual_identity_fidelity]

/-- A real fresh-output code attains the improved zero-depth value. -/
theorem fresh_code_attains :
    quantumBellFidelity (quantumCodeRun unitFreshCode (unitInput true)) = 1/4 := by
  have h : quantumCodeRun unitFreshCode (unitInput true) =
      (maximallyMixed (Basis Unit)).tensor (basisState (zeroWord Unit)) := by
    change singletonQuantumOutput 1 unitFresh (unitInput true) = _
    rw [singleton_fresh_with_ancilla,actual_unit_reference]
  rw [h]
  exact unit_fresh_output_fidelity

theorem positive_cap_exact_zero_optimum (cap : ℕ) (hc : 1 ≤ cap) :
    ∃ c : QuantumCode Unit Unit cap 0,
      quantumBellFidelity (quantumCodeRun c (unitInput true)) = 1/4 ∧
      ∀ other : QuantumCode Unit Unit cap 0,
        quantumBellFidelity (quantumCodeRun other (unitInput true)) ≤ 1/4 := by
  refine ⟨unitFreshCode.weaken hc le_rfl,?_,every_zero_depth_fidelity_le⟩
  exact fresh_code_attains

def zeroTolerance (cap : ℕ) : ℝ := if cap=0 then 1-noisyP/2 else 3/4

theorem zero_depth_tolerance_boundary (cap : ℕ) (ε : ℝ) :
    QuantumApproxAt (unitInput true) cap 0 ε ↔
      0 ≤ ε ∧ ε ≤ 1 ∧ zeroTolerance cap ≤ ε := by
  by_cases hc : cap=0
  · subst cap
    constructor
    · rintro ⟨c,h0,h1,hf⟩
      rw [cap_zero_exact_zero_optimum.2 c] at hf
      exact ⟨h0,h1,by simpa [zeroTolerance,add_comm] using hf⟩
    · rintro ⟨h0,h1,hf⟩
      refine ⟨zeroCode,h0,h1,?_⟩
      rw [cap_zero_exact_zero_optimum.1]
      simpa [zeroTolerance,add_comm] using hf
  · have hc' : 1 ≤ cap := by omega
    constructor
    · rintro ⟨c,h0,h1,hf⟩
      refine ⟨h0,h1,?_⟩
      dsimp [zeroTolerance]
      rw [if_neg hc]
      linarith [every_zero_depth_fidelity_le c]
    · rintro ⟨h0,h1,hf⟩
      obtain ⟨c,he,_⟩ := positive_cap_exact_zero_optimum cap hc'
      refine ⟨c,h0,h1,?_⟩
      rw [he]
      simp only [zeroTolerance,if_neg hc] at hf
      linarith

/-- Complete tolerance/depth profile under the original enlarged output and
bounded-ancilla convention, including the cap-zero discontinuity. -/
theorem full_depth_tolerance_boundary (cap depth : ℕ) (ε : ℝ) :
    QuantumApproxAt (unitInput true) cap depth ε ↔
      0 ≤ ε ∧ ε ≤ 1 ∧ (if depth=0 then zeroTolerance cap ≤ ε else noisyP ≤ ε) := by
  by_cases hd : depth=0
  · subst depth
    simpa only [if_pos rfl] using zero_depth_tolerance_boundary cap ε
  · have hd' : 1 ≤ depth := by omega
    simpa only [if_neg hd] using positive_depth_tolerance_boundary cap depth hd' ε

/-- The same attaining native code is in the original gate-only language. -/
def coherentHCode (cap : ℕ) : CoherentCircuit.Code Unit Unit cap 1 :=
  ⟨hCode cap,⟨[singletonLayer (.single .h ())],rfl⟩⟩

theorem coherent_H_approx_3_20 (cap : ℕ) :
    CoherentCircuit.ApproxSuccess (coherentHCode cap) (unitInput true) (3/20) :=
  actual_H_approx_3_20 cap

theorem coherent_positive_depth_tolerance_boundary (cap depth : ℕ)
    (hd : 1 ≤ depth) (ε : ℝ) :
    (∃ c : CoherentCircuit.Code Unit Unit cap depth,
      CoherentCircuit.ApproxSuccess c (unitInput true) ε) ↔
        0 ≤ ε ∧ ε ≤ 1 ∧ noisyP ≤ ε := by
  constructor
  · rintro ⟨c,hc⟩
    exact (positive_depth_tolerance_boundary cap depth hd ε).mp ⟨c.val,hc⟩
  · rintro ⟨h0,h1,hp⟩
    let c : CoherentCircuit.Code Unit Unit cap depth :=
      ⟨(hCode cap).weaken le_rfl hd,⟨[singletonLayer (.single .h ())],rfl⟩⟩
    refine ⟨c,h0,h1,?_⟩
    change 1-ε ≤ quantumBellFidelity (quantumCodeRun (hCode cap) (unitInput true))
    rw [actual_H_attains]
    linarith [majority.2.2]

end SixBirdsBH.Decoding.Noisy.FidelityReturn
