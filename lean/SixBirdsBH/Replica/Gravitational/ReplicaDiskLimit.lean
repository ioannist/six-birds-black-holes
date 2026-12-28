import SixBirdsBH.Replica.Gravitational.ReplicaGradedWords

/-!
# Actual Dyson-Word Substitution, Multi-Simplex Disk-Overlap Contraction, and Controlled Limit

Connects the actual finite-matrix interacting Dyson expansion
`X_t = exp(-z_t (H_1 ⊗ 1 + 1 ⊗ H_2 + V_12))` (`z_t = β/2 + i t`) directly to the canonical
disk-overlap cycle sums for every integer replica order `n + 1 ≥ 1` and for `F_22(t, t')`:
1. `iteratedSimplexIntegral` and `dysonWordTerm`: exact equality
   `dysonTermAt (coupledFreeHam H₁ H₂) (productInteraction P Q) z k u = ∑ w, dysonWordTerm ...`
   and `dysonWordTerm H₁ H₂ P Q z k w u = (-z)^k • iteratedSimplexIntegral k u (fun s => W₁ ⊗ₖ W₂)`.
2. `multiSimplexIntegral` and `map_multiSimplexIntegral`: exact interchange of any continuous
   `ℝ`-multilinear contraction with `m` nested simplex integrals.
3. `dysonTrunc_replicaCycle_disk_overlap_expansion`: exact finite-truncation disk-overlap expansion
   for `Tr((physicalTFDGram K_trunc)^(n+1))` at every integer replica length `n + 1`.
4. `dysonTrunc_hopping_replicaCycle_raw_overlap_expansion`: specialization to the graded hopping
   interaction `hopping (grade p₁) T₁ T₂ lam`, cancelling `vertexPhase` and `Γ₁` identically on
   every matching-parity branch (including all-odd branches) via `heatedWord_leftFactor_overlap_eq_raw`.
5. `dysonTrunc_replicaCycle_error_and_tendsto` and `dysonTrunc_f22_error_and_tendsto`: sharp
   normalized error bounds `(1 + ε_{K,t})^(2*(n+1)) - 1 → 0` and `(1 + ε_K)^8 - 1 → 0` with the
   exact interacting denominator `Z_12` preserved throughout.
-/

noncomputable section

namespace SixBirdsBH.Replica.Gravitational.ReplicaSewing

open Matrix Finset Filter Topology MeasureTheory
open SixBirdsBH.Replica SixBirdsBH.Replica.Gravitational.JtCoupledTfdReplica
open SixBirdsBH.Replica.Gravitational.JtDysonAndEnsembleReturn
open SixBirdsBH.Replica.Gravitational.GradedTfdInteraction
open scoped BigOperators Matrix Kronecker Matrix.Norms.L2Operator

/-! ### Section 1: Iterated Simplex Integrals and Exact Dyson-Word Decomposition -/

section SimplexDyson

/-- Iterated `k`-fold simplex integral `∫_0^u ds_0 ∫_0^{s_0} ds_1 ... ∫_0^{s_{k-2}} ds_{k-1} f(s)`
valued in any real Banach space `E`. -/
def iteratedSimplexIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (k : ℕ) → ℝ → ((Fin k → ℝ) → E) → E
  | 0, _, f => f Fin.elim0
  | k + 1, u, f =>
      ∫ s in (0 : ℝ)..u, iteratedSimplexIntegral k s (fun rest => f (Fin.cons s rest))

/-- Inductive integrability predicate certifying every stage of `iteratedSimplexIntegral k u f`. -/
def IteratedSimplexIntegrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (k : ℕ) → ℝ → ((Fin k → ℝ) → E) → Prop
  | 0, _, _ => True
  | k + 1, u, f =>
      (∀ s : ℝ, IteratedSimplexIntegrable k s (fun rest => f (Fin.cons s rest))) ∧
      IntervalIntegrable
        (fun s => iteratedSimplexIntegral k s (fun rest => f (Fin.cons s rest))) volume 0 u

/-- Pulling a continuous `ℝ`-linear map `Φ` through `iteratedSimplexIntegral` preserves both
integrability and value. -/
theorem map_iteratedSimplexIntegral {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Φ : E →L[ℝ] F) :
    ∀ (k : ℕ) (u : ℝ) (f : (Fin k → ℝ) → E),
      IteratedSimplexIntegrable k u f →
      IteratedSimplexIntegrable k u (fun s => Φ (f s)) ∧
      Φ (iteratedSimplexIntegral k u f) = iteratedSimplexIntegral k u (fun s => Φ (f s))
  | 0, _, _, _ => ⟨trivial, rfl⟩
  | k + 1, u, f, ⟨hinner, hint⟩ => by
      have hsub : ∀ s : ℝ,
          IteratedSimplexIntegrable k s (fun rest => Φ (f (Fin.cons s rest))) ∧
          Φ (iteratedSimplexIntegral k s (fun rest => f (Fin.cons s rest))) =
            iteratedSimplexIntegral k s (fun rest => Φ (f (Fin.cons s rest))) :=
        fun s => map_iteratedSimplexIntegral Φ k s (fun rest => f (Fin.cons s rest)) (hinner s)
      have heq_fun :
          (fun s => Φ (iteratedSimplexIntegral k s (fun rest => f (Fin.cons s rest)))) =
          (fun s => iteratedSimplexIntegral k s (fun rest => Φ (f (Fin.cons s rest)))) :=
        funext fun s => (hsub s).2
      have hcomm := Φ.intervalIntegral_comp_comm hint
      rw [heq_fun] at hcomm
      have hintF : IntervalIntegrable
          (fun s => iteratedSimplexIntegral k s (fun rest => Φ (f (Fin.cons s rest)))) volume 0 u := by
        rw [← heq_fun]
        exact ⟨Φ.integrable_comp hint.1, Φ.integrable_comp hint.2⟩
      exact ⟨⟨fun s => (hsub s).1, hintF⟩, hcomm.symm⟩

/-- Pointwise congruence for `iteratedSimplexIntegral`. -/
theorem iteratedSimplexIntegral_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (k : ℕ) (u : ℝ) {f g : (Fin k → ℝ) → E},
      (∀ s, f s = g s) → iteratedSimplexIntegral k u f = iteratedSimplexIntegral k u g
  | 0, _, _, _, h => h Fin.elim0
  | k + 1, u, _, _, h => by
      dsimp only [iteratedSimplexIntegral]
      refine intervalIntegral.integral_congr fun s _ => ?_
      exact iteratedSimplexIntegral_congr k s fun rest => h (Fin.cons s rest)

/-- Exact Dyson word contribution at order `k`, event word `w : Fin k → α`, and parameter `u`. -/
def dysonWordTerm {A B α : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H₁ : Matrix A A ℂ) (H₂ : Matrix B B ℂ)
    (P : α → Matrix A A ℂ) (Q : α → Matrix B B ℂ) (z : ℂ) :
    (k : ℕ) → (Fin k → α) → ℝ → Matrix (A × B) (A × B) ℂ
  | 0, _, u =>
      Matrix.kroneckerMap (· * ·)
        (NormedSpace.exp (((-(u : ℂ)) * z) • H₁))
        (NormedSpace.exp (((-(u : ℂ)) * z) • H₂))
  | k + 1, w, u =>
      (-z) • ∫ s in (0 : ℝ)..u,
        Matrix.kroneckerMap (· * ·)
          (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H₁) * P (w 0))
          (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H₂) * Q (w 0)) *
        dysonWordTerm H₁ H₂ P Q z k (fun i => w i.succ) s

private theorem exp_sub_split_local {I : Type*} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (z : ℂ) (u s : ℝ) :
    NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H) =
      NormedSpace.exp (((-(u : ℂ)) * z) • H) * NormedSpace.exp (((s : ℂ) * z) • H) := by
  letI : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have hcomm : Commute (((-(u : ℂ)) * z) • H) (((s : ℂ) * z) • H) := by
    show _ * _ = _ * _; simp [smul_smul, mul_comm]
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
  congr 2; push_cast; ring

private def leftMulCLM {I : Type*} [Fintype I] [DecidableEq I] (L : Matrix I I ℂ) :
    Matrix I I ℂ →L[ℝ] Matrix I I ℂ :=
  { toLinearMap :=
      { toFun := fun X => L * X
        map_add' := fun X Y => Matrix.mul_add L X Y
        map_smul' := fun r X => by
          ext i j
          simp [Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum,
            mul_left_comm] }
    cont := continuous_const.mul continuous_id }

private def csmulCLM {I : Type*} [Fintype I] [DecidableEq I] (c : ℂ) :
    Matrix I I ℂ →L[ℝ] Matrix I I ℂ :=
  { toLinearMap :=
      { toFun := fun X => c • X
        map_add' := fun X Y => smul_add c X Y
        map_smul' := fun r X => by
          ext i j
          simp [Matrix.smul_apply, Complex.real_smul]; ring }
    cont := continuous_const.smul continuous_id }

/-- Pure-tensor heated word integrand `W₁(w, u, s) ⊗ₖ W₂(w, u, s)`. -/
def heatedWordTensor {A B α : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H₁ : Matrix A A ℂ) (H₂ : Matrix B B ℂ)
    (P : α → Matrix A A ℂ) (Q : α → Matrix B B ℂ) (z : ℂ)
    (k : ℕ) (w : Fin k → α) (u : ℝ) (s : Fin k → ℝ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.kroneckerMap (· * ·) (heatedWord H₁ P z k w u s) (heatedWord H₂ Q z k w u s)

/-- Exact simplex-integral evaluation and continuity/integrability of `heatedWordTensor`:
`dysonWordTerm H₁ H₂ P Q z k w u = (-z)^k • iteratedSimplexIntegral k u (heatedWordTensor ...)`. -/
theorem dysonWordTerm_eq_iteratedSimplexIntegral {A B α : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H₁ : Matrix A A ℂ) (H₂ : Matrix B B ℂ)
    (P : α → Matrix A A ℂ) (Q : α → Matrix B B ℂ) (z : ℂ) :
    ∀ (k : ℕ) (w : Fin k → α),
      Continuous (fun u => iteratedSimplexIntegral k u (heatedWordTensor H₁ H₂ P Q z k w u)) ∧
      (∀ u : ℝ, IteratedSimplexIntegrable k u (heatedWordTensor H₁ H₂ P Q z k w u)) ∧
      (∀ u : ℝ, dysonWordTerm H₁ H₂ P Q z k w u =
        (-z) ^ k • iteratedSimplexIntegral k u (heatedWordTensor H₁ H₂ P Q z k w u))
  | 0, w => by
      letI : NormedAlgebra ℚ (Matrix (A × B) (A × B) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
      refine ⟨?_, fun _ => trivial, fun u => by simp [dysonWordTerm, iteratedSimplexIntegral,
        heatedWordTensor, heatedWord]⟩
      have h0 : (fun u : ℝ => iteratedSimplexIntegral 0 u (heatedWordTensor H₁ H₂ P Q z 0 w u)) =
          fun u : ℝ => NormedSpace.exp (((-(u : ℂ)) * z) • coupledFreeHam H₁ H₂) := by
        funext u
        simp only [iteratedSimplexIntegral, heatedWordTensor, heatedWord]
        exact (exp_coupledFreeHam_eq_kronecker H₁ H₂ ((-(u : ℂ)) * z)).symm
      rw [h0]
      exact NormedSpace.exp_continuous.comp
        ((Complex.continuous_ofReal.neg.mul continuous_const).smul continuous_const)
  | k + 1, w => by
      letI : NormedAlgebra ℚ (Matrix (A × B) (A × B) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
      obtain ⟨hcont_k, hint_k, heq_k⟩ :=
        dysonWordTerm_eq_iteratedSimplexIntegral H₁ H₂ P Q z k (fun i => w i.succ)
      set Vw : Matrix (A × B) (A × B) ℂ := Matrix.kroneckerMap (· * ·) (P (w 0)) (Q (w 0))
      set L : ℝ → ℝ → Matrix (A × B) (A × B) ℂ := fun u s =>
        Matrix.kroneckerMap (· * ·)
          (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H₁) * P (w 0))
          (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H₂) * Q (w 0))
      have hfactor : ∀ (u s : ℝ) (rest : Fin k → ℝ),
          heatedWordTensor H₁ H₂ P Q z (k + 1) w u (Fin.cons s rest) =
            (leftMulCLM (L u s)) (heatedWordTensor H₁ H₂ P Q z k (fun i => w i.succ) s rest) := by
        intro u s rest
        simp only [heatedWordTensor, heatedWord, leftMulCLM, ContinuousLinearMap.coe_mk',
          LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Fin.cons_succ, L]
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      have hsub : ∀ u s : ℝ,
          IteratedSimplexIntegrable k s
            (fun rest => heatedWordTensor H₁ H₂ P Q z (k + 1) w u (Fin.cons s rest)) ∧
          iteratedSimplexIntegral k s
            (fun rest => heatedWordTensor H₁ H₂ P Q z (k + 1) w u (Fin.cons s rest)) =
            L u s * iteratedSimplexIntegral k s
              (heatedWordTensor H₁ H₂ P Q z k (fun i => w i.succ) s) := by
        intro u s
        have hm := map_iteratedSimplexIntegral (leftMulCLM (L u s)) k s
          (heatedWordTensor H₁ H₂ P Q z k (fun i => w i.succ) s) (hint_k s)
        have hfun :
            (fun rest => heatedWordTensor H₁ H₂ P Q z (k + 1) w u (Fin.cons s rest)) =
            (fun rest => (leftMulCLM (L u s))
              (heatedWordTensor H₁ H₂ P Q z k (fun i => w i.succ) s rest)) :=
          funext (hfactor u s)
        rw [hfun]
        exact ⟨hm.1, hm.2.symm⟩
      have hinner_cont : Continuous (fun s : ℝ =>
          NormedSpace.exp (((s : ℂ) * z) • coupledFreeHam H₁ H₂) * Vw *
            iteratedSimplexIntegral k s (heatedWordTensor H₁ H₂ P Q z k (fun i => w i.succ) s)) :=
        ((NormedSpace.exp_continuous.comp
          ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)).mul
          continuous_const).mul hcont_k
      have hL_split : ∀ u s : ℝ,
          L u s = NormedSpace.exp (((-(u : ℂ)) * z) • coupledFreeHam H₁ H₂) *
            (NormedSpace.exp (((s : ℂ) * z) • coupledFreeHam H₁ H₂) * Vw) := by
        intro u s
        dsimp only [L, Vw]
        rw [Matrix.mul_kronecker_mul, ← exp_coupledFreeHam_eq_kronecker,
          exp_sub_split_local (coupledFreeHam H₁ H₂) z u s, Matrix.mul_assoc]
      have hint_all : ∀ u : ℝ,
          IteratedSimplexIntegrable (k + 1) u (heatedWordTensor H₁ H₂ P Q z (k + 1) w u) := by
        intro u
        refine ⟨fun s => (hsub u s).1, ?_⟩
        have hrew : (fun s : ℝ => iteratedSimplexIntegral k s
              (fun rest => heatedWordTensor H₁ H₂ P Q z (k + 1) w u (Fin.cons s rest))) =
            fun s : ℝ => NormedSpace.exp (((-(u : ℂ)) * z) • coupledFreeHam H₁ H₂) *
              (NormedSpace.exp (((s : ℂ) * z) • coupledFreeHam H₁ H₂) * Vw *
                iteratedSimplexIntegral k s
                  (heatedWordTensor H₁ H₂ P Q z k (fun i => w i.succ) s)) := by
          funext s
          rw [(hsub u s).2, hL_split u s, Matrix.mul_assoc]
        rw [hrew]
        exact (continuous_const.mul hinner_cont).intervalIntegrable 0 u
      have hcont_succ : Continuous (fun u : ℝ =>
          iteratedSimplexIntegral (k + 1) u (heatedWordTensor H₁ H₂ P Q z (k + 1) w u)) := by
        have hrew : (fun u : ℝ => iteratedSimplexIntegral (k + 1) u
              (heatedWordTensor H₁ H₂ P Q z (k + 1) w u)) =
            fun u : ℝ => NormedSpace.exp (((-(u : ℂ)) * z) • coupledFreeHam H₁ H₂) *
              ∫ s in (0 : ℝ)..u,
                NormedSpace.exp (((s : ℂ) * z) • coupledFreeHam H₁ H₂) * Vw *
                  iteratedSimplexIntegral k s
                    (heatedWordTensor H₁ H₂ P Q z k (fun i => w i.succ) s) := by
          funext u
          dsimp only [iteratedSimplexIntegral]
          have hpt : (fun s : ℝ => iteratedSimplexIntegral k s
                (fun rest => heatedWordTensor H₁ H₂ P Q z (k + 1) w u (Fin.cons s rest))) =
              fun s : ℝ => (leftMulCLM (NormedSpace.exp (((-(u : ℂ)) * z) • coupledFreeHam H₁ H₂)))
                (NormedSpace.exp (((s : ℂ) * z) • coupledFreeHam H₁ H₂) * Vw *
                  iteratedSimplexIntegral k s
                    (heatedWordTensor H₁ H₂ P Q z k (fun i => w i.succ) s)) := by
            funext s
            rw [(hsub u s).2, hL_split u s, Matrix.mul_assoc]
            rfl
          rw [hpt]
          exact (leftMulCLM _).intervalIntegral_comp_comm
            (hinner_cont.intervalIntegrable (μ := volume) 0 u)
        rw [hrew]
        have hE0 : Continuous (fun u : ℝ =>
            NormedSpace.exp (((-(u : ℂ)) * z) • coupledFreeHam H₁ H₂)) :=
          NormedSpace.exp_continuous.comp
            ((Complex.continuous_ofReal.neg.mul continuous_const).smul continuous_const)
        exact hE0.mul (intervalIntegral.continuous_primitive (μ := volume)
          (fun a b => hinner_cont.intervalIntegrable a b) 0)
      have heq_succ : ∀ u : ℝ, dysonWordTerm H₁ H₂ P Q z (k + 1) w u =
          (-z) ^ (k + 1) • iteratedSimplexIntegral (k + 1) u
            (heatedWordTensor H₁ H₂ P Q z (k + 1) w u) := by
        intro u
        dsimp only [dysonWordTerm, iteratedSimplexIntegral]
        have hpt : (fun s : ℝ => L u s * dysonWordTerm H₁ H₂ P Q z k (fun i => w i.succ) s) =
            fun s : ℝ => (csmulCLM ((-z) ^ k))
              (iteratedSimplexIntegral k s
                (fun rest => heatedWordTensor H₁ H₂ P Q z (k + 1) w u (Fin.cons s rest))) := by
          funext s
          rw [heq_k s, (hsub u s).2, Matrix.mul_smul]
          rfl
        change (-z) • ∫ s in (0 : ℝ)..u, L u s * dysonWordTerm H₁ H₂ P Q z k (fun i => w i.succ) s = _
        rw [hpt]
        have hint_outer := (hint_all u).2
        have hcomm := (csmulCLM (I := A × B) ((-z) ^ k)).intervalIntegral_comp_comm hint_outer
        rw [hcomm]
        simp only [csmulCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          smul_smul, pow_succ']
      exact ⟨hcont_succ, hint_all, heq_succ⟩

/-- Continuity of `u ↦ dysonWordTerm H₁ H₂ P Q z k w u` for every `k` and word `w`. -/
theorem continuous_dysonWordTerm {A B α : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (H₁ : Matrix A A ℂ) (H₂ : Matrix B B ℂ)
    (P : α → Matrix A A ℂ) (Q : α → Matrix B B ℂ) (z : ℂ)
    (k : ℕ) (w : Fin k → α) : Continuous (dysonWordTerm H₁ H₂ P Q z k w) := by
  obtain ⟨hcont, _, heq⟩ := dysonWordTerm_eq_iteratedSimplexIntegral H₁ H₂ P Q z k w
  have hfn : dysonWordTerm H₁ H₂ P Q z k w = fun u =>
      (-z) ^ k • iteratedSimplexIntegral k u (heatedWordTensor H₁ H₂ P Q z k w u) := funext heq
  rw [hfn]
  exact continuous_const.smul hcont

/-- Exact finite-word decomposition of `dysonTermAt`:
`dysonTermAt (coupledFreeHam H₁ H₂) (productInteraction P Q) z k u = ∑ w, dysonWordTerm ... k w u`. -/
theorem dysonTermAt_eq_sum_dysonWordTerm {A B α : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype α]
    (H₁ : Matrix A A ℂ) (H₂ : Matrix B B ℂ)
    (P : α → Matrix A A ℂ) (Q : α → Matrix B B ℂ) (z : ℂ) :
    ∀ (k : ℕ) (u : ℝ),
      dysonTermAt (coupledFreeHam H₁ H₂) (productInteraction P Q) z k u =
        ∑ w : Fin k → α, dysonWordTerm H₁ H₂ P Q z k w u
  | 0, u => by
      letI : Unique (Fin 0 → α) := ⟨⟨Fin.elim0⟩, fun x => funext fun k => Fin.elim0 k⟩
      simp only [dysonTermAt, Fintype.sum_unique, dysonWordTerm]
      exact exp_coupledFreeHam_eq_kronecker H₁ H₂ ((-(u : ℂ)) * z)
  | k + 1, u => by
      dsimp only [dysonTermAt]
      rw [← (Fin.consEquiv fun _ : Fin (k + 1) => α).sum_comp, Fintype.sum_prod_type]
      simp_rw [show ∀ (a : α) (w' : Fin k → α),
          dysonWordTerm H₁ H₂ P Q z (k + 1) (Fin.consEquiv (fun _ => α) (a, w')) u =
          (-z) • ∫ s in (0 : ℝ)..u,
            Matrix.kroneckerMap (· * ·)
              (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H₁) * P a)
              (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H₂) * Q a) *
            dysonWordTerm H₁ H₂ P Q z k w' s from fun a w' => by
        simp only [dysonWordTerm, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]]
      simp_rw [← Finset.smul_sum]
      congr 1
      have hcont_term (a : α) (w' : Fin k → α) : Continuous (fun s : ℝ =>
          Matrix.kroneckerMap (· * ·)
            (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H₁) * P a)
            (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H₂) * Q a) *
          dysonWordTerm H₁ H₂ P Q z k w' s) := by
        have heq : (fun s : ℝ =>
            Matrix.kroneckerMap (· * ·)
              (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H₁) * P a)
              (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H₂) * Q a) *
            dysonWordTerm H₁ H₂ P Q z k w' s) =
          (fun s : ℝ =>
            NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • coupledFreeHam H₁ H₂) *
              Matrix.kroneckerMap (· * ·) (P a) (Q a) *
              dysonWordTerm H₁ H₂ P Q z k w' s) := by
          funext s
          rw [exp_coupledFreeHam_eq_kronecker, ← Matrix.mul_kronecker_mul]
        rw [heq]
        have hE : Continuous (fun s : ℝ =>
            NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • coupledFreeHam H₁ H₂)) := by
          letI : NormedAlgebra ℚ (Matrix (A × B) (A × B) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
          exact NormedSpace.exp_continuous.comp
            (((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).neg.mul
              continuous_const).smul continuous_const)
        exact (hE.mul continuous_const).mul (continuous_dysonWordTerm H₁ H₂ P Q z k w')
      have hpt (s : ℝ) :
          NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • coupledFreeHam H₁ H₂) *
            productInteraction P Q *
            dysonTermAt (coupledFreeHam H₁ H₂) (productInteraction P Q) z k s =
          ∑ a : α, ∑ w' : Fin k → α,
            Matrix.kroneckerMap (· * ·)
              (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H₁) * P a)
              (NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • H₂) * Q a) *
            dysonWordTerm H₁ H₂ P Q z k w' s := by
        rw [dysonTermAt_eq_sum_dysonWordTerm H₁ H₂ P Q z k s, productInteraction]
        rw [Matrix.mul_sum (M := NormedSpace.exp (((-((u - s : ℝ) : ℂ)) * z) • coupledFreeHam H₁ H₂)),
          Matrix.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [exp_coupledFreeHam_eq_kronecker, ← Matrix.mul_kronecker_mul]
      simp_rw [hpt]
      rw [intervalIntegral.integral_finset_sum]
      · refine Finset.sum_congr rfl fun a _ => ?_
        exact intervalIntegral.integral_finset_sum fun w' _ => (hcont_term a w').intervalIntegrable 0 u
      · intro a _
        exact Continuous.intervalIntegrable
          (continuous_finset_sum _ fun w' _ => hcont_term a w') 0 u

end SimplexDyson

/-! ### Section 2: Multi-Slot Simplex Interchange for Continuous Multilinear Maps -/

section MultiSimplex

/-- Nested `m`-slot simplex integral over `(s_0, ..., s_{m-1})` with per-slot degrees `k : Fin m → ℕ`. -/
def multiSimplexIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (m : ℕ) → (k : Fin m → ℕ) → ℝ → ((∀ j : Fin m, Fin (k j) → ℝ) → E) → E
  | 0, _, _, f => f (fun j => Fin.elim0 j)
  | m + 1, k, u, f =>
      iteratedSimplexIntegral (k 0) u (fun s₀ =>
        multiSimplexIntegral m (fun j => k j.succ) u (fun rest =>
          f (Fin.cases s₀ rest)))

/-- Pointwise congruence for `multiSimplexIntegral`. -/
theorem multiSimplexIntegral_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ (m : ℕ) (k : Fin m → ℕ) (u : ℝ) {f g : (∀ j : Fin m, Fin (k j) → ℝ) → E},
      (∀ s, f s = g s) → multiSimplexIntegral m k u f = multiSimplexIntegral m k u g
  | 0, _, _, _, _, h => h _
  | m + 1, k, u, _, _, h =>
      iteratedSimplexIntegral_congr (k 0) u fun s₀ =>
        multiSimplexIntegral_congr m (fun j => k j.succ) u fun rest => h (Fin.cases s₀ rest)

/-- Pulling any continuous `ℝ`-multilinear map `M` through `m` independent iterated simplex
integrals, one per slot. -/
theorem map_multiSimplexIntegral {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] :
    ∀ (m : ℕ) (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => V) W)
      (k : Fin m → ℕ) (u : ℝ) (g : ∀ j : Fin m, (Fin (k j) → ℝ) → V),
      (∀ j : Fin m, IteratedSimplexIntegrable (k j) u (g j)) →
      M (fun j => iteratedSimplexIntegral (k j) u (g j)) =
        multiSimplexIntegral m k u (fun s => M (fun j => g j (s j)))
  | 0, M, _, _, g, _ => by
      dsimp only [multiSimplexIntegral]
      congr 1
      funext j
      exact Fin.elim0 j
  | m + 1, M, k, u, g, hg => by
      dsimp only [multiSimplexIntegral]
      set v_rest : Fin m → V := fun j => iteratedSimplexIntegral (k j.succ) u (g j.succ)
      let Φ : V →L[ℝ] W := M.toContinuousLinearMap (Fin.cons 0 v_rest) 0
      have hΦ_eval : ∀ x : V, Φ x = M (Fin.cons x v_rest) := by
        intro x
        change M (Function.update (Fin.cons 0 v_rest) 0 x) = M (Fin.cons x v_rest)
        congr 1
        funext j
        refine Fin.cases ?_ ?_ j
        · simp
        · intro i; simp
      have h0 : M (fun j => iteratedSimplexIntegral (k j) u (g j)) =
          Φ (iteratedSimplexIntegral (k 0) u (g 0)) := by
        rw [hΦ_eval]
        congr 1
        funext j
        refine Fin.cases ?_ ?_ j <;> simp [v_rest]
      rw [h0, (map_iteratedSimplexIntegral Φ (k 0) u (g 0) (hg 0)).2]
      refine iteratedSimplexIntegral_congr (k 0) u fun s₀ => ?_
      rw [hΦ_eval]
      let M' : ContinuousMultilinearMap ℝ (fun _ : Fin m => V) W :=
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => V) W M) (g 0 s₀)
      have hM'_eval : ∀ y : Fin m → V, M' y = M (Fin.cons (g 0 s₀) y) := fun _ => rfl
      rw [← hM'_eval v_rest, map_multiSimplexIntegral m M' (fun j => k j.succ) u
        (fun j => g j.succ) (fun j => hg j.succ)]
      refine multiSimplexIntegral_congr m (fun j => k j.succ) u fun rest => ?_
      rw [hM'_eval]
      congr 1
      funext j
      refine Fin.cases ?_ ?_ j <;> simp

end MultiSimplex

/-! ### Section 3: Exact Truncated Dyson Disk-Overlap Contraction & Controlled Convergence -/

section TruncatedDiskLimit

/-- Finite Dyson truncation `K^{(≤K)} = ∑_{k=0}^K dysonTermAt H_0 V_12 z k 1`. -/
def dysonTrunc {I : Type*} [Fintype I] [DecidableEq I]
    (H_0 V_12 : Matrix I I ℂ) (z : ℂ) (K : ℕ) : Matrix I I ℂ :=
  ∑ k ∈ Finset.range (K + 1), dysonTermAt H_0 V_12 z k 1

/-- Interleaved degree assignment for `2 * (n + 1)` ket/bra slots (`2*r ↦ k_α r`, `2*r+1 ↦ k_γ r`). -/
def slotDegree {n K : ℕ} (k_α k_γ : Fin (n + 1) → Fin (K + 1)) (i : Fin (2 * (n + 1))) : ℕ :=
  if i.val % 2 = 0 then (k_α ⟨i.val / 2, by omega⟩).val else (k_γ ⟨i.val / 2, by omega⟩).val

theorem slotDegree_even {n K : ℕ} (k_α k_γ : Fin (n + 1) → Fin (K + 1)) (r : Fin (n + 1)) :
    slotDegree k_α k_γ (cycleEvenSlot r) = (k_α r).val := by
  simp [slotDegree, cycleEvenSlot]

theorem slotDegree_odd {n K : ℕ} (k_α k_γ : Fin (n + 1) → Fin (K + 1)) (r : Fin (n + 1)) :
    slotDegree k_α k_γ (cycleOddSlot r) = (k_γ r).val := by
  have h2 : (2 * r.val + 1) / 2 = r.val := by omega
  simp [slotDegree, cycleOddSlot, h2]

private def matrixToHsVecCLM {A B : Type*} [Fintype A] [Fintype B] :
    Matrix (A × B) (A × B) ℂ →L[ℝ] EuclideanSpace ℂ ((A × B) × (A × B)) :=
  (hsVecCLM (A × B) (A × B)).restrictScalars ℝ

private def matrixConjToHsVecCLM {A B : Type*} [Fintype A] [Fintype B] :
    Matrix (A × B) (A × B) ℂ →L[ℝ] EuclideanSpace ℂ ((A × B) × (A × B)) :=
  { toLinearMap :=
      { toFun := fun M => hsVec (matrixEntryConj M)
        map_add' := fun M N => by ext ⟨p, q⟩; simp [hsVec, matrixEntryConj]
        map_smul' := fun r M => by
          ext ⟨p, q⟩; simp [hsVec, matrixEntryConj, Complex.real_smul] }
    cont := by
      have h1 : Continuous (fun M : Matrix (A × B) (A × B) ℂ => matrixEntryConj M) :=
        continuous_matrix fun p q => continuous_star.comp ((continuous_apply q).comp (continuous_apply p))
      exact (hsVecCLM (A × B) (A × B)).continuous.comp h1 }

private lemma heatedWord_idx_congr {P_ α : Type*} [Fintype P_] [DecidableEq P_]
    (H_ : Matrix P_ P_ ℂ) (Q_ : α → Matrix P_ P_ ℂ) (z : ℂ) {n K : ℕ}
    (kk : Fin (n + 1) → Fin (K + 1)) (ww : ∀ r, Fin (kk r).val → α)
    {r₁ r₂ : Fin (n + 1)} (hr : r₁ = r₂) {d : ℕ}
    (h1 : (Fin d → ℝ) = (Fin (kk r₁).val → ℝ)) (h2 : (Fin d → ℝ) = (Fin (kk r₂).val → ℝ))
    (t : Fin d → ℝ) :
    heatedWord H_ Q_ z (kk r₁).val (ww r₁) 1 (cast h1 t) =
    heatedWord H_ Q_ z (kk r₂).val (ww r₂) 1 (cast h2 t) := by
  subst hr; rfl

/-- **Exact Truncated Dyson Disk-Overlap Expansion** for EVERY integer replica order `n + 1 ≥ 1`:
substituting `K_trunc = dysonTrunc (coupledFreeHam H₁ H₂) (productInteraction P Q) z K` into
`Tr((physicalTFDGram K_trunc)^(n+1))` yields the exact sum over ket/bra word lengths `≤ K`,
event words `w_α, w_γ`, Dyson scalar powers `(-z)^{k_α} * star((-z)^{k_γ})`, and nested
`2(n+1)`-fold simplex integrals of the pure disk-overlap product
`∏ r, Tr(W₁(γ_r)ᴴ W₁(α_{finRotate r})) * Tr(W₂(γ_r)ᴴ W₂(α_r))`. -/
theorem dysonTrunc_replicaCycle_disk_overlap_expansion
    {A B α : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Fintype α]
    (H₁ : Matrix A A ℂ) (H₂ : Matrix B B ℂ)
    (P : α → Matrix A A ℂ) (Q : α → Matrix B B ℂ) (z : ℂ) (K n : ℕ) :
    let K_trunc := dysonTrunc (coupledFreeHam H₁ H₂) (productInteraction P Q) z K
    ((physicalTFDGram K_trunc) ^ (n + 1)).trace =
      ∑ k_α : Fin (n + 1) → Fin (K + 1), ∑ k_γ : Fin (n + 1) → Fin (K + 1),
        ∑ w_α : (∀ r : Fin (n + 1), Fin (k_α r).val → α),
        ∑ w_γ : (∀ r : Fin (n + 1), Fin (k_γ r).val → α),
          (∏ r : Fin (n + 1), (-z) ^ (k_α r).val * star ((-z) ^ (k_γ r).val)) *
          multiSimplexIntegral (2 * (n + 1)) (slotDegree k_α k_γ) 1 (fun s =>
            ∏ r : Fin (n + 1),
              ((heatedWord H₁ P z (k_γ r).val (w_γ r) 1
                  (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_odd k_α k_γ r)) (s (cycleOddSlot r))))ᴴ *
                heatedWord H₁ P z (k_α (finRotate (n + 1) r)).val (w_α (finRotate (n + 1) r)) 1
                  (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_even k_α k_γ (finRotate (n + 1) r)))
                    (s (cycleEvenSlot (finRotate (n + 1) r))))).trace *
              ((heatedWord H₂ Q z (k_γ r).val (w_γ r) 1
                  (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_odd k_α k_γ r)) (s (cycleOddSlot r))))ᴴ *
                heatedWord H₂ Q z (k_α r).val (w_α r) 1
                  (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_even k_α k_γ r))
                    (s (cycleEvenSlot r)))).trace) := by
  dsimp only
  set K_trunc := dysonTrunc (coupledFreeHam H₁ H₂) (productInteraction P Q) z K
  -- Represent `K_trunc` as a finite sum over `Sigma (fun k : Fin (K + 1) => Fin k.val → α)`.
  let WordIdx := Σ k : Fin (K + 1), (Fin k.val → α)
  have hK_sum : K_trunc = ∑ idx : WordIdx, dysonWordTerm H₁ H₂ P Q z idx.1.val idx.2 1 := by
    unfold K_trunc dysonTrunc
    rw [← Fin.sum_univ_eq_sum_range (f := fun k =>
      dysonTermAt (coupledFreeHam H₁ H₂) (productInteraction P Q) z k 1) (K + 1)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact dysonTermAt_eq_sum_dysonWordTerm H₁ H₂ P Q z k.val 1
  -- Expand `replicaCycleMultilinear n` over all `2*(n+1)` slots.
  rw [← replicaCycleMultilinear_cycleAltArgs n K_trunc]
  have harg : cycleAltArgs n K_trunc =
      fun i : Fin (2 * (n + 1)) => ∑ idx : WordIdx,
        if i.val % 2 = 0 then hsVec (dysonWordTerm H₁ H₂ P Q z idx.1.val idx.2 1)
        else hsVec (matrixEntryConj (dysonWordTerm H₁ H₂ P Q z idx.1.val idx.2 1)) := by
    funext i
    unfold cycleAltArgs
    rw [hK_sum]
    split_ifs
    · exact map_sum (hsVecCLM (A × B) (A × B)) _ _
    · exact map_sum (matrixConjToHsVecCLM (A := A) (B := B)) _ _
  rw [harg]
  have hexp := (replicaCycleMultilinear (A := A) (B := B) n).toMultilinearMap.map_sum_finset
    (fun (i : Fin (2 * (n + 1))) (idx : WordIdx) =>
      if i.val % 2 = 0 then hsVec (dysonWordTerm H₁ H₂ P Q z idx.1.val idx.2 1)
      else hsVec (matrixEntryConj (dysonWordTerm H₁ H₂ P Q z idx.1.val idx.2 1)))
    (fun _ : Fin (2 * (n + 1)) => (Finset.univ : Finset WordIdx))
  change (replicaCycleMultilinear (A := A) (B := B) n).toMultilinearMap _ = _
  rw [hexp]
  -- Reindex `Fin (2 * (n + 1)) → WordIdx` into `(k_α, k_γ, w_α, w_γ)`.
  let slotEquiv :
      (Fin (2 * (n + 1)) → WordIdx) ≃
        (Σ p : (Fin (n + 1) → Fin (K + 1)) × (Fin (n + 1) → Fin (K + 1)),
          (∀ r : Fin (n + 1), Fin (p.1 r).val → α) × (∀ r : Fin (n + 1), Fin (p.2 r).val → α)) :=
    { toFun := fun f =>
        ⟨(fun r => (f (cycleEvenSlot r)).1, fun r => (f (cycleOddSlot r)).1),
          (fun r => (f (cycleEvenSlot r)).2, fun r => (f (cycleOddSlot r)).2)⟩
      invFun := fun ⟨⟨k_α, k_γ⟩, ⟨w_α, w_γ⟩⟩ i =>
        if i.val % 2 = 0 then ⟨k_α ⟨i.val / 2, by omega⟩, w_α ⟨i.val / 2, by omega⟩⟩
        else ⟨k_γ ⟨i.val / 2, by omega⟩, w_γ ⟨i.val / 2, by omega⟩⟩
      left_inv := fun f => by
        funext i
        by_cases hp : i.val % 2 = 0
        · simp only [hp, ↓reduceIte]
          have hi : cycleEvenSlot ⟨i.val / 2, by omega⟩ = i := Fin.ext (by simp [cycleEvenSlot]; omega)
          rw [hi]
        · simp only [hp, ↓reduceIte]
          have hi : cycleOddSlot ⟨i.val / 2, by omega⟩ = i := Fin.ext (by simp [cycleOddSlot]; omega)
          rw [hi]
      right_inv := fun ⟨⟨k_α, k_γ⟩, ⟨w_α, w_γ⟩⟩ => by
        have hstep : ∀ (fe fo : Fin (n + 1) → WordIdx),
            fe = (fun r => ⟨k_α r, w_α r⟩) → fo = (fun r => ⟨k_γ r, w_γ r⟩) →
            (⟨(fun r => (fe r).1, fun r => (fo r).1),
              (fun r => (fe r).2, fun r => (fo r).2)⟩ :
              Σ p : (Fin (n + 1) → Fin (K + 1)) × (Fin (n + 1) → Fin (K + 1)),
                (∀ r : Fin (n + 1), Fin (p.1 r).val → α) × (∀ r : Fin (n + 1), Fin (p.2 r).val → α)) =
            ⟨(k_α, k_γ), (w_α, w_γ)⟩ := by
          intro fe fo h1 h2; subst h1; subst h2; rfl
        dsimp only
        refine hstep _ _ (funext fun r => ?_) (funext fun r => ?_)
        · have h1 : (cycleEvenSlot r).val % 2 = 0 := by simp [cycleEvenSlot]
          have h2 : (⟨(cycleEvenSlot r).val / 2, by omega⟩ : Fin (n + 1)) = r :=
            Fin.ext (by simp [cycleEvenSlot])
          rw [if_pos h1, h2]
        · have h1 : ¬ ((cycleOddSlot r).val % 2 = 0) := by simp [cycleOddSlot]
          have h2 : (⟨(cycleOddSlot r).val / 2, by omega⟩ : Fin (n + 1)) = r :=
            Fin.ext (by simp [cycleOddSlot]; omega)
          rw [if_neg h1, h2] }
  rw [show Fintype.piFinset (fun _ : Fin (2 * (n + 1)) => (Finset.univ : Finset WordIdx)) =
      Finset.univ from by ext; simp]
  rw [← slotEquiv.symm.sum_comp, Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k_α _ => Finset.sum_congr rfl fun k_γ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w_α _ => Finset.sum_congr rfl fun w_γ _ => ?_
  have hcast_int : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂)
      (f : (Fin m₂ → ℝ) → EuclideanSpace ℂ ((A × B) × (A × B))),
      IteratedSimplexIntegrable m₂ 1 f →
      IteratedSimplexIntegrable m₁ 1 (fun s => f (cast (congrArg (fun d => Fin d → ℝ) h) s)) := by
    intro m₁ m₂ h f hf; subst h; exact hf
  have hcast_val : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂)
      (f : (Fin m₂ → ℝ) → EuclideanSpace ℂ ((A × B) × (A × B))),
      iteratedSimplexIntegral m₁ 1 (fun s => f (cast (congrArg (fun d => Fin d → ℝ) h) s)) =
        iteratedSimplexIntegral m₂ 1 f := by
    intro m₁ m₂ h f; subst h; rfl
  let M_R : ContinuousMultilinearMap ℝ
      (fun _ : Fin (2 * (n + 1)) => EuclideanSpace ℂ ((A × B) × (A × B))) ℂ :=
    (replicaCycleMultilinear (A := A) (B := B) n).restrictScalars ℝ
  let c_slot : Fin (2 * (n + 1)) → ℂ := fun i =>
    if i.val % 2 = 0 then (-z) ^ (k_α ⟨i.val / 2, by omega⟩).val
    else star ((-z) ^ (k_γ ⟨i.val / 2, by omega⟩).val)
  let g_slot : ∀ i : Fin (2 * (n + 1)), (Fin (slotDegree k_α k_γ i) → ℝ) →
      EuclideanSpace ℂ ((A × B) × (A × B)) := fun i s =>
    if hp : i.val % 2 = 0 then
      matrixToHsVecCLM (heatedWordTensor H₁ H₂ P Q z (k_α ⟨i.val / 2, by omega⟩).val
        (w_α ⟨i.val / 2, by omega⟩) 1 (cast (by simp [slotDegree, hp]) s))
    else
      matrixConjToHsVecCLM (heatedWordTensor H₁ H₂ P Q z (k_γ ⟨i.val / 2, by omega⟩).val
        (w_γ ⟨i.val / 2, by omega⟩) 1 (cast (by simp [slotDegree, hp]) s))
  have hterm_eq : ∀ i : Fin (2 * (n + 1)),
      (if i.val % 2 = 0 then
        hsVec (dysonWordTerm H₁ H₂ P Q z (slotEquiv.symm ⟨(k_α, k_γ), (w_α, w_γ)⟩ i).1.val
          (slotEquiv.symm ⟨(k_α, k_γ), (w_α, w_γ)⟩ i).2 1)
      else
        hsVec (matrixEntryConj (dysonWordTerm H₁ H₂ P Q z
          (slotEquiv.symm ⟨(k_α, k_γ), (w_α, w_γ)⟩ i).1.val
          (slotEquiv.symm ⟨(k_α, k_γ), (w_α, w_γ)⟩ i).2 1))) =
      c_slot i • iteratedSimplexIntegral (slotDegree k_α k_γ i) 1 (g_slot i) := by
    intro i
    set r : Fin (n + 1) := ⟨i.val / 2, by omega⟩
    by_cases hp : i.val % 2 = 0
    · have hdw := (dysonWordTerm_eq_iteratedSimplexIntegral H₁ H₂ P Q z (k_α r).val (w_α r)).2.2 1
      have hint := (dysonWordTerm_eq_iteratedSimplexIntegral H₁ H₂ P Q z (k_α r).val (w_α r)).2.1 1
      have hdeg : slotDegree k_α k_γ i = (k_α r).val := by simp [slotDegree, hp, r]
      have hslot : slotEquiv.symm ⟨(k_α, k_γ), (w_α, w_γ)⟩ i = ⟨k_α r, w_α r⟩ := by
        dsimp only [slotEquiv, Equiv.coe_fn_symm_mk]; rw [if_pos hp]
      have hg_eq : g_slot i = fun s =>
          matrixToHsVecCLM (heatedWordTensor H₁ H₂ P Q z (k_α r).val (w_α r) 1
            (cast (congrArg (fun d => Fin d → ℝ) hdeg) s)) := by
        funext s; simp only [g_slot, hp, ↓reduceDIte, r]
      rw [if_pos hp, hslot]
      dsimp only [c_slot]; rw [if_pos hp]
      have hhs_smul : ∀ (a : ℂ) (M : Matrix (A × B) (A × B) ℂ),
          hsVec (a • M) = a • hsVec M := fun a M => map_smul (hsVecCLM (A × B) (A × B)) a M
      rw [hdw, hhs_smul, hg_eq,
        hcast_val hdeg (fun s => matrixToHsVecCLM (heatedWordTensor H₁ H₂ P Q z (k_α r).val (w_α r) 1 s))]
      congr 1
      exact (map_iteratedSimplexIntegral (matrixToHsVecCLM (A := A) (B := B))
        (k_α r).val 1 _ hint).2
    · have hdw := (dysonWordTerm_eq_iteratedSimplexIntegral H₁ H₂ P Q z (k_γ r).val (w_γ r)).2.2 1
      have hint := (dysonWordTerm_eq_iteratedSimplexIntegral H₁ H₂ P Q z (k_γ r).val (w_γ r)).2.1 1
      have hdeg : slotDegree k_α k_γ i = (k_γ r).val := by simp [slotDegree, hp, r]
      have hslot : slotEquiv.symm ⟨(k_α, k_γ), (w_α, w_γ)⟩ i = ⟨k_γ r, w_γ r⟩ := by
        dsimp only [slotEquiv, Equiv.coe_fn_symm_mk]; rw [if_neg hp]
      have hg_eq : g_slot i = fun s =>
          matrixConjToHsVecCLM (heatedWordTensor H₁ H₂ P Q z (k_γ r).val (w_γ r) 1
            (cast (congrArg (fun d => Fin d → ℝ) hdeg) s)) := by
        funext s; simp only [g_slot, hp, ↓reduceDIte, r]
      rw [if_neg hp, hslot]
      dsimp only [c_slot]; rw [if_neg hp]
      rw [hdw]
      have hconj_smul : ∀ (a : ℂ) (M : Matrix (A × B) (A × B) ℂ),
          hsVec (matrixEntryConj (a • M)) = star a • hsVec (matrixEntryConj M) := fun a M => by
        ext ⟨p, q⟩; simp [hsVec, matrixEntryConj]
      rw [hconj_smul, hg_eq,
        hcast_val hdeg (fun s => matrixConjToHsVecCLM (heatedWordTensor H₁ H₂ P Q z (k_γ r).val (w_γ r) 1 s))]
      congr 1
      exact (map_iteratedSimplexIntegral (matrixConjToHsVecCLM (A := A) (B := B))
        (k_γ r).val 1 _ hint).2
  have hg_int : ∀ i : Fin (2 * (n + 1)), IteratedSimplexIntegrable (slotDegree k_α k_γ i) 1 (g_slot i) := by
    intro i
    set r : Fin (n + 1) := ⟨i.val / 2, by omega⟩
    by_cases hp : i.val % 2 = 0
    · have hint := (dysonWordTerm_eq_iteratedSimplexIntegral H₁ H₂ P Q z (k_α r).val (w_α r)).2.1 1
      have hdeg : slotDegree k_α k_γ i = (k_α r).val := by simp [slotDegree, hp, r]
      have hg_eq : g_slot i = fun s =>
          matrixToHsVecCLM (heatedWordTensor H₁ H₂ P Q z (k_α r).val (w_α r) 1
            (cast (congrArg (fun d => Fin d → ℝ) hdeg) s)) := by
        funext s; simp only [g_slot, hp, ↓reduceDIte, r]
      rw [hg_eq]
      exact hcast_int hdeg _ (map_iteratedSimplexIntegral (matrixToHsVecCLM (A := A) (B := B))
        (k_α r).val 1 _ hint).1
    · have hint := (dysonWordTerm_eq_iteratedSimplexIntegral H₁ H₂ P Q z (k_γ r).val (w_γ r)).2.1 1
      have hdeg : slotDegree k_α k_γ i = (k_γ r).val := by simp [slotDegree, hp, r]
      have hg_eq : g_slot i = fun s =>
          matrixConjToHsVecCLM (heatedWordTensor H₁ H₂ P Q z (k_γ r).val (w_γ r) 1
            (cast (congrArg (fun d => Fin d → ℝ) hdeg) s)) := by
        funext s; simp only [g_slot, hp, ↓reduceDIte, r]
      rw [hg_eq]
      exact hcast_int hdeg _ (map_iteratedSimplexIntegral (matrixConjToHsVecCLM (A := A) (B := B))
        (k_γ r).val 1 _ hint).1
  have hprod_c : (∏ i : Fin (2 * (n + 1)), c_slot i) =
      ∏ r : Fin (n + 1), (-z) ^ (k_α r).val * star ((-z) ^ (k_γ r).val) := by
    let e : Fin (n + 1) × Fin 2 ≃ Fin (2 * (n + 1)) :=
      { toFun := fun p => ⟨2 * p.1.val + p.2.val, by omega⟩
        invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
        left_inv := fun ⟨⟨r, hr⟩, ⟨b, hb⟩⟩ => by ext <;> dsimp <;> omega
        right_inv := fun ⟨i, hi⟩ => by ext; dsimp; omega }
    rw [← e.prod_comp, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Fin.prod_univ_two]
    have h0 : (2 * r.val + 0) % 2 = 0 := by omega
    have h1 : (2 * r.val + 1) % 2 ≠ 0 := by omega
    have hd0 : (⟨(2 * r.val + 0) / 2, by omega⟩ : Fin (n + 1)) = r := Fin.ext (by dsimp; omega)
    have hd1 : (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin (n + 1)) = r := Fin.ext (by dsimp; omega)
    simp only [e, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, c_slot, h0, h1, ↓reduceIte, hd0, hd1]
  have hfn_eq : (fun i =>
      if i.val % 2 = 0 then
        hsVec (dysonWordTerm H₁ H₂ P Q z (slotEquiv.symm ⟨(k_α, k_γ), (w_α, w_γ)⟩ i).1.val
          (slotEquiv.symm ⟨(k_α, k_γ), (w_α, w_γ)⟩ i).2 1)
      else
        hsVec (matrixEntryConj (dysonWordTerm H₁ H₂ P Q z
          (slotEquiv.symm ⟨(k_α, k_γ), (w_α, w_γ)⟩ i).1.val
          (slotEquiv.symm ⟨(k_α, k_γ), (w_α, w_γ)⟩ i).2 1))) =
      fun i => c_slot i • iteratedSimplexIntegral (slotDegree k_α k_γ i) 1 (g_slot i) :=
    funext hterm_eq
  rw [hfn_eq, (replicaCycleMultilinear (A := A) (B := B) n).toMultilinearMap.map_smul_univ,
    smul_eq_mul, hprod_c]
  congr 1
  change M_R (fun i => iteratedSimplexIntegral (slotDegree k_α k_γ i) 1 (g_slot i)) = _
  rw [map_multiSimplexIntegral (2 * (n + 1)) M_R (slotDegree k_α k_γ) 1 g_slot hg_int]
  refine multiSimplexIntegral_congr (2 * (n + 1)) (slotDegree k_α k_γ) 1 fun s => ?_
  -- Evaluate `replicaCycleMultilinear n` pointwise on the pure tensors `heatedWordTensor`.
  have heven_pt (r : Fin (n + 1)) :
      ofHsVec (g_slot (cycleEvenSlot r) (s (cycleEvenSlot r))) =
        separatedAmplitude (fun _ : Unit => (1 : ℂ))
          (fun _ => heatedWord H₁ P z (k_α r).val (w_α r) 1
            (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_even k_α k_γ r)) (s (cycleEvenSlot r))))
          (fun _ => heatedWord H₂ Q z (k_α r).val (w_α r) 1
            (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_even k_α k_γ r)) (s (cycleEvenSlot r)))) := by
    have hp : (cycleEvenSlot r).val % 2 = 0 := by simp [cycleEvenSlot]
    have hd : (⟨(cycleEvenSlot r).val / 2, by omega⟩ : Fin (n + 1)) = r :=
      Fin.ext (by simp [cycleEvenSlot])
    simp only [g_slot, hp, ↓reduceDIte, matrixToHsVecCLM, ContinuousLinearMap.coe_restrictScalars',
      separatedAmplitude, Fintype.sum_unique, one_smul]
    change heatedWordTensor H₁ H₂ P Q z (k_α _).val (w_α _) 1 _ = _
    unfold heatedWordTensor
    exact congrArg₂ (Matrix.kroneckerMap (· * ·))
      (heatedWord_idx_congr H₁ P z k_α w_α hd _ _ _) (heatedWord_idx_congr H₂ Q z k_α w_α hd _ _ _)
  have hodd_pt (r : Fin (n + 1)) :
      matrixEntryConj (ofHsVec (g_slot (cycleOddSlot r) (s (cycleOddSlot r)))) =
        separatedAmplitude (fun _ : Unit => (1 : ℂ))
          (fun _ => heatedWord H₁ P z (k_γ r).val (w_γ r) 1
            (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_odd k_α k_γ r)) (s (cycleOddSlot r))))
          (fun _ => heatedWord H₂ Q z (k_γ r).val (w_γ r) 1
            (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_odd k_α k_γ r)) (s (cycleOddSlot r)))) := by
    have hp : ¬ ((cycleOddSlot r).val % 2 = 0) := by simp [cycleOddSlot]
    have hd : (⟨(cycleOddSlot r).val / 2, by omega⟩ : Fin (n + 1)) = r :=
      Fin.ext (by simp [cycleOddSlot]; omega)
    simp only [g_slot, hp, ↓reduceDIte, matrixConjToHsVecCLM, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, separatedAmplitude, Fintype.sum_unique, one_smul]
    have hcc : ∀ M : Matrix (A × B) (A × B) ℂ,
        matrixEntryConj (ofHsVec (hsVec (matrixEntryConj M))) = M := fun M => by
      ext p q; simp [matrixEntryConj, ofHsVec, hsVec]
    rw [hcc]
    unfold heatedWordTensor
    exact congrArg₂ (Matrix.kroneckerMap (· * ·))
      (heatedWord_idx_congr H₁ P z k_γ w_γ hd _ _ _) (heatedWord_idx_congr H₂ Q z k_γ w_γ hd _ _ _)
  change replicaCycleContraction n
      (fun r => ofHsVec (g_slot (cycleEvenSlot r) (s (cycleEvenSlot r))))
      (fun r => matrixEntryConj (ofHsVec (g_slot (cycleOddSlot r) (s (cycleOddSlot r))))) = _
  simp_rw [heven_pt, hodd_pt]
  rw [separated_replicaCycleContraction_expansion]
  simp only [Fintype.sum_unique, star_one, mul_one, Finset.prod_const_one, one_mul]

/-- **Graded-Hopping Klein-to-Raw Disk-Overlap Return:** specializing
`dysonTrunc_replicaCycle_disk_overlap_expansion` to `hopping (grade p₁) T₁ T₂ lam` cancels all
vertex phases `σ_m, σ_n` and grading powers `Γ₁^m, Γ₁^n` identically on every matching-parity pair
(including all-odd branches!) and replaces every factor-1 overlap by `lam^(k_γ r + k_α(σ r))` times
the pure ungraded raw disk overlap. -/
theorem dysonTrunc_hopping_replicaCycle_raw_overlap_expansion
    {A B J : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] [Fintype J]
    (p₁ : A → Bool) (H₁ : Matrix A A ℂ) (hH₁_even : IsEvenOp (GradedTfdInteraction.grade p₁) H₁)
    (H₂ : Matrix B B ℂ)
    (T₁ : J → Matrix A A ℂ) (hodd : ∀ j, IsOddOp (GradedTfdInteraction.grade p₁) (T₁ j))
    (T₂ : J → Matrix B B ℂ) (lam : ℝ) (z : ℂ) (K n : ℕ) :
    let K_trunc := dysonTrunc (coupledFreeHam H₁ H₂)
      (hopping (GradedTfdInteraction.grade p₁) T₁ T₂ lam) z K
    ((physicalTFDGram K_trunc) ^ (n + 1)).trace =
      ∑ k_α : Fin (n + 1) → Fin (K + 1), ∑ k_γ : Fin (n + 1) → Fin (K + 1),
        ∑ w_α : (∀ r : Fin (n + 1), Fin (k_α r).val → Bool × J),
        ∑ w_γ : (∀ r : Fin (n + 1), Fin (k_γ r).val → Bool × J),
          (∏ r : Fin (n + 1), (-z) ^ (k_α r).val * star ((-z) ^ (k_γ r).val)) *
          multiSimplexIntegral (2 * (n + 1)) (slotDegree k_α k_γ) 1 (fun s =>
            ∏ r : Fin (n + 1),
              ((lam : ℂ) ^ ((k_γ r).val + (k_α (finRotate (n + 1) r)).val) *
                ((heatedWord H₁ (rawLeftEvent T₁) z (k_γ r).val (w_γ r) 1
                    (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_odd k_α k_γ r)) (s (cycleOddSlot r))))ᴴ *
                  heatedWord H₁ (rawLeftEvent T₁) z (k_α (finRotate (n + 1) r)).val
                    (w_α (finRotate (n + 1) r)) 1
                    (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_even k_α k_γ (finRotate (n + 1) r)))
                      (s (cycleEvenSlot (finRotate (n + 1) r))))).trace) *
              ((heatedWord H₂ (rightFactor T₂) z (k_γ r).val (w_γ r) 1
                  (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_odd k_α k_γ r)) (s (cycleOddSlot r))))ᴴ *
                heatedWord H₂ (rightFactor T₂) z (k_α r).val (w_α r) 1
                  (cast (congrArg (fun d => Fin d → ℝ) (slotDegree_even k_α k_γ r))
                    (s (cycleEvenSlot r)))).trace) := by
  dsimp only
  rw [← hopping_factors (GradedTfdInteraction.grade p₁) T₁ T₂ lam]
  rw [dysonTrunc_replicaCycle_disk_overlap_expansion H₁ H₂
    (leftFactor (GradedTfdInteraction.grade p₁) T₁ lam) (rightFactor T₂) z K n]
  refine Finset.sum_congr rfl fun k_α _ => Finset.sum_congr rfl fun k_γ _ =>
    Finset.sum_congr rfl fun w_α _ => Finset.sum_congr rfl fun w_γ _ => ?_
  congr 1
  refine multiSimplexIntegral_congr (2 * (n + 1)) (slotDegree k_α k_γ) 1 fun s =>
    Finset.prod_congr rfl fun r _ => ?_
  rw [heatedWord_leftFactor_overlap_eq_raw p₁ hH₁_even T₁ hodd lam z z]

private theorem factorial_pow_error_tendsto_zero (C R : ℝ) (m : ℕ) :
    Tendsto (fun K : ℕ => (1 + C * (R ^ (K + 1) / ((K + 1).factorial : ℝ))) ^ m - 1)
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun K : ℕ => R ^ (K + 1) / ((K + 1).factorial : ℝ)) atTop (𝓝 0) :=
    ((Real.summable_pow_div_factorial R).tendsto_atTop_zero).comp (Filter.tendsto_add_atTop_nat 1)
  have heps : Tendsto (fun K : ℕ => C * (R ^ (K + 1) / ((K + 1).factorial : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h0
  have h1 : Tendsto (fun K : ℕ => (1 + C * (R ^ (K + 1) / ((K + 1).factorial : ℝ))) ^ m)
      atTop (𝓝 ((1 + 0) ^ m)) :=
    (tendsto_const_nhds.add heps).pow m
  simpa using h1.sub (tendsto_const_nhds (x := (1 : ℝ)))

/-- **Controlled Integer-Replica Dyson Truncation Error & Convergence** for every `n : ℕ`:
with the exact interacting denominator `Z_12` fixed across all truncations `K`,
`‖(Z_12⁻¹)^(n+1) Tr((physicalTFDGram K_trunc)^(n+1)) - Tr(ρ_A^(n+1))‖ ≤ (1 + ε_{K,t})^(2*(n+1)) - 1 → 0`. -/
theorem dysonTrunc_replicaCycle_error_and_tendsto
    {A B α : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] [Fintype α]
    (H₁ : Matrix A A ℂ) (hH1 : H₁.IsHermitian)
    (H₂ : Matrix B B ℂ) (hH2 : H₂.IsHermitian)
    (P : α → Matrix A A ℂ) (Q : α → Matrix B B ℂ)
    (hV : (productInteraction P Q).IsHermitian)
    (β t w : ℝ) (hβ : 0 ≤ β) (hw : 0 ≤ w)
    (hbill : ∑ a : α, ‖P a‖ * ‖Q a‖ ≤ w) (n : ℕ) :
    let H₀ := coupledFreeHam H₁ H₂
    let V₁₂ := productInteraction P Q
    let H := H₀ + V₁₂
    let z_t := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
    let K_t := physicalThermalAmplitude H β t
    let hsand := productInteraction_opNorm_and_sandwich P Q w hV hbill
    let hKt := (jt_tfd_coupled_own_partition_sandwich H₁ hH1 H₂ hH2 V₁₂ hV β t w hβ hw
      hsand.2.1 hsand.2.2).2.2.2.1
    let Z₁₂ := physicalTFDNormSq K_t
    let ρ_A := physicalTFDReducedDensity K_t hKt
    let eps : ℕ → ℝ := fun K =>
      Real.exp (β * w / 2) * ((w * ‖z_t‖) ^ (K + 1) / ((K + 1).factorial : ℝ))
    let P_trunc : ℕ → ℂ := fun K =>
      ((Z₁₂ : ℂ)⁻¹) ^ (n + 1) * ((physicalTFDGram (dysonTrunc H₀ V₁₂ z_t K)) ^ (n + 1)).trace
    (∀ K : ℕ, ‖P_trunc K - ((ρ_A.matrix) ^ (n + 1)).trace‖ ≤ (1 + eps K) ^ (2 * (n + 1)) - 1) ∧
    Tendsto P_trunc atTop (𝓝 ((ρ_A.matrix) ^ (n + 1)).trace) := by
  dsimp only
  set H₀ := coupledFreeHam H₁ H₂
  set V₁₂ := productInteraction P Q
  set H := H₀ + V₁₂
  set z_t := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
  set K_t := physicalThermalAmplitude H β t
  have hsand := productInteraction_opNorm_and_sandwich P Q w hV hbill
  have hKt := (jt_tfd_coupled_own_partition_sandwich H₁ hH1 H₂ hH2 V₁₂ hV β t w hβ hw
    hsand.2.1 hsand.2.2).2.2.2.1
  set Z₁₂ := physicalTFDNormSq K_t
  set ρ_A := physicalTFDReducedDensity K_t hKt
  set eps : ℕ → ℝ := fun K =>
    Real.exp (β * w / 2) * ((w * ‖z_t‖) ^ (K + 1) / ((K + 1).factorial : ℝ))
  set P_trunc : ℕ → ℂ := fun K =>
    ((Z₁₂ : ℂ)⁻¹) ^ (n + 1) * ((physicalTFDGram (dysonTrunc H₀ V₁₂ z_t K)) ^ (n + 1)).trace
  have hbound : ∀ K : ℕ,
      ‖P_trunc K - ((ρ_A.matrix) ^ (n + 1)).trace‖ ≤ (1 + eps K) ^ (2 * (n + 1)) - 1 := by
    intro K
    have hwiring := jt_tfd_coupled_dyson_remainder_and_f22_wiring
      H₁ hH1 H₂ hH2 P Q hV β t t w hβ hw hbill K
    obtain ⟨hKt_eq, _, hRK_bd, _, _⟩ := hwiring
    have hsub : dysonTrunc H₀ V₁₂ z_t K - K_t = -(dysonRemAt H₀ V₁₂ z_t K 1) := by
      have h1 : K_t = dysonTrunc H₀ V₁₂ z_t K + dysonRemAt H₀ V₁₂ z_t K 1 := hKt_eq
      rw [h1]; abel
    have hdiff : hsNorm (dysonTrunc H₀ V₁₂ z_t K - K_t) / Real.sqrt Z₁₂ ≤ eps K := by
      rw [hsub]
      have hneg : hsNorm (-(dysonRemAt H₀ V₁₂ z_t K 1)) = hsNorm (dysonRemAt H₀ V₁₂ z_t K 1) := by
        have h := hsNorm_smul (-1 : ℂ) (dysonRemAt H₀ V₁₂ z_t K 1)
        simpa using h
      rw [hneg]
      exact hRK_bd
    have heps_nn : 0 ≤ eps K := by
      dsimp only [eps]
      positivity
    exact replicaCycle_truncation_error n K_t (dysonTrunc H₀ V₁₂ z_t K) hKt heps_nn hdiff
  refine ⟨hbound, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun K => norm_nonneg _) hbound
    (factorial_pow_error_tendsto_zero (Real.exp (β * w / 2)) (w * ‖z_t‖) (2 * (n + 1)))

/-- **Controlled Two-Time `F_22` Dyson Truncation Error & Convergence** on the same preparation
with the exact interacting denominator `Z_12^{-4}` preserved across every truncation `K`. -/
theorem dysonTrunc_f22_error_and_tendsto
    {A B α : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] [Fintype α]
    (H₁ : Matrix A A ℂ) (hH1 : H₁.IsHermitian)
    (H₂ : Matrix B B ℂ) (hH2 : H₂.IsHermitian)
    (P : α → Matrix A A ℂ) (Q : α → Matrix B B ℂ)
    (hV : (productInteraction P Q).IsHermitian)
    (β t t' w : ℝ) (hβ : 0 ≤ β) (hw : 0 ≤ w)
    (hbill : ∑ a : α, ‖P a‖ * ‖Q a‖ ≤ w) :
    let H₀ := coupledFreeHam H₁ H₂
    let V₁₂ := productInteraction P Q
    let H := H₀ + V₁₂
    let z_t := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
    let z_t' := Complex.ofReal (β / 2) + Complex.I * (t' : ℂ)
    let K_t := physicalThermalAmplitude H β t
    let K_t' := physicalThermalAmplitude H β t'
    let hsand := productInteraction_opNorm_and_sandwich P Q w hV hbill
    let hKt := (jt_tfd_coupled_own_partition_sandwich H₁ hH1 H₂ hH2 V₁₂ hV β t w hβ hw
      hsand.2.1 hsand.2.2).2.2.2.1
    let hKt' := (jt_tfd_coupled_own_partition_sandwich H₁ hH1 H₂ hH2 V₁₂ hV β t' w hβ hw
      hsand.2.1 hsand.2.2).2.2.2.1
    let Z₁₂ := physicalTFDNormSq K_t
    let F22_exact : ℂ :=
      ((physicalTFDReducedDensity K_t hKt).matrix ^ 2).trace *
      ((physicalTFDReducedDensity K_t' hKt').matrix ^ 2).trace
    let F22_trunc : ℕ → ℂ := fun K =>
      ((Z₁₂ : ℂ)⁻¹) ^ 4 *
        ((physicalTFDGram (dysonTrunc H₀ V₁₂ z_t K)) ^ 2).trace *
        ((physicalTFDGram (dysonTrunc H₀ V₁₂ z_t' K)) ^ 2).trace
    let eps : ℕ → ℝ := fun K =>
      Real.exp (β * w / 2) * ((w * max ‖z_t‖ ‖z_t'‖) ^ (K + 1) / ((K + 1).factorial : ℝ))
    (∀ K : ℕ, ‖F22_trunc K - F22_exact‖ ≤ (1 + eps K) ^ 8 - 1) ∧
    Tendsto F22_trunc atTop (𝓝 F22_exact) := by
  dsimp only
  set H₀ := coupledFreeHam H₁ H₂
  set V₁₂ := productInteraction P Q
  set H := H₀ + V₁₂
  set z_t := Complex.ofReal (β / 2) + Complex.I * (t : ℂ)
  set z_t' := Complex.ofReal (β / 2) + Complex.I * (t' : ℂ)
  set K_t := physicalThermalAmplitude H β t
  set K_t' := physicalThermalAmplitude H β t'
  have hsand := productInteraction_opNorm_and_sandwich P Q w hV hbill
  have hKt := (jt_tfd_coupled_own_partition_sandwich H₁ hH1 H₂ hH2 V₁₂ hV β t w hβ hw
    hsand.2.1 hsand.2.2).2.2.2.1
  have hKt' := (jt_tfd_coupled_own_partition_sandwich H₁ hH1 H₂ hH2 V₁₂ hV β t' w hβ hw
    hsand.2.1 hsand.2.2).2.2.2.1
  set Z₁₂ := physicalTFDNormSq K_t
  set F22_exact : ℂ :=
    ((physicalTFDReducedDensity K_t hKt).matrix ^ 2).trace *
    ((physicalTFDReducedDensity K_t' hKt').matrix ^ 2).trace
  set F22_trunc : ℕ → ℂ := fun K =>
    ((Z₁₂ : ℂ)⁻¹) ^ 4 *
      ((physicalTFDGram (dysonTrunc H₀ V₁₂ z_t K)) ^ 2).trace *
      ((physicalTFDGram (dysonTrunc H₀ V₁₂ z_t' K)) ^ 2).trace
  set eps : ℕ → ℝ := fun K =>
    Real.exp (β * w / 2) * ((w * max ‖z_t‖ ‖z_t'‖) ^ (K + 1) / ((K + 1).factorial : ℝ))
  have hbound : ∀ K : ℕ, ‖F22_trunc K - F22_exact‖ ≤ (1 + eps K) ^ 8 - 1 := by
    intro K
    have hwiring := jt_tfd_coupled_dyson_remainder_and_f22_wiring
      H₁ hH1 H₂ hH2 P Q hV β t t' w hβ hw hbill K
    have hF22_eq :
        let n1 := ((Real.sqrt Z₁₂)⁻¹ : ℝ) • dysonTrunc H₀ V₁₂ z_t K
        let n2 := ((Real.sqrt Z₁₂)⁻¹ : ℝ) • dysonTrunc H₀ V₁₂ z_t' K
        f22CycleMultilinear
          ![hsVec n1, hsVec (matrixEntryConj n1), hsVec n1, hsVec (matrixEntryConj n1),
            hsVec n2, hsVec (matrixEntryConj n2), hsVec n2, hsVec (matrixEntryConj n2)] =
        F22_trunc K := by
      intro n1 n2
      have hsingle (M : Matrix (A × B) (A × B) ℂ) :
          let nM := ((Real.sqrt Z₁₂)⁻¹ : ℝ) • M
          cycle2Contraction nM (matrixEntryConj nM) nM (matrixEntryConj nM) =
            ((Z₁₂ : ℂ)⁻¹) ^ 2 * ((physicalTFDGram M) ^ 2).trace := by
        intro nM
        have hconjT : (physicalVectorizedCut (matrixEntryConj nM))ᵀ = (physicalVectorizedCut nM)ᴴ := by
          ext u v; rfl
        have hZ12_nn : 0 ≤ Z₁₂ := hKt.le
        have hsq : (((Real.sqrt Z₁₂)⁻¹ : ℝ) : ℂ) * (((Real.sqrt Z₁₂)⁻¹ : ℝ) : ℂ) = ((Z₁₂ : ℂ)⁻¹) := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hZ12_nn, Complex.ofReal_inv]
        have hcut : physicalVectorizedCut nM * (physicalVectorizedCut nM)ᴴ =
            ((Z₁₂ : ℂ)⁻¹) • physicalTFDGram M := by
          ext u v
          simp only [Matrix.mul_apply, physicalVectorizedCut, Matrix.conjTranspose_apply,
            physicalTFDGram, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
            star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, nM]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← hsq]; ring
        unfold cycle2Contraction
        rw [hconjT, Matrix.mul_assoc (physicalVectorizedCut nM * (physicalVectorizedCut nM)ᴴ),
          hcut, ← sq, smul_pow, Matrix.trace_smul, smul_eq_mul]
      change cycle2Contraction _ _ _ _ * cycle2Contraction _ _ _ _ = F22_trunc K
      have hof : ∀ M : Matrix (A × B) (A × B) ℂ, ofHsVec (hsVec M) = M := fun _ => rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hof]
      rw [hsingle (dysonTrunc H₀ V₁₂ z_t K), hsingle (dysonTrunc H₀ V₁₂ z_t' K)]
      dsimp only [F22_trunc]; ring
    have hw := hwiring.2.2.2.2
    dsimp only at hF22_eq
    rw [← hF22_eq]
    exact hw
  refine ⟨hbound, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun K => norm_nonneg _) hbound
    (factorial_pow_error_tendsto_zero (Real.exp (β * w / 2)) (w * max ‖z_t‖ ‖z_t'‖) 8)

end TruncatedDiskLimit

end SixBirdsBH.Replica.Gravitational.ReplicaSewing
