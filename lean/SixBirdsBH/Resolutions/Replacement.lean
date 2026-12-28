/- Original A.6 resolution packet. Canonical adoption preserves the reviewed working Source body; Root owns execution and acceptance. -/
import SixBirdsBH.Dictionary.ThermalReset
import SixBirdsBH.Evaporation.PureEvolution
import SixBirdsBH.Prediction.GridKernels

/-! Source author /root/control_memory_return, 30 October 2026.
Actual E-dagger emitted-qubit replacement: discard the emitted input and
prepare one fresh maximally mixed qubit. The full external reference is kept.
Hole-local evolution may change the hidden hole; only its traced-out effect
on OLD radiation is removed by completeness. This is a nonunitary substrate,
not a stopped-emission remnant model and not a claim about thermal energy or
a minimal dilation/environment cost. No execution or compilation is claimed. -/
noncomputable section
set_option maxHeartbeats 2000000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Resolutions.Replacement
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Prediction
open SixBirdsBH.Dictionary.ThermalPackaging

/-- The existing complete discard-and-prepare channel, with uniform output. -/
def resetQ : KrausFamily Qubit Qubit (Qubit × Qubit) :=
  replacementFamily (FiniteLaw.uniform Qubit)

/-- Every reference block is returned, including off-diagonal blocks.
The input may correlate the emitted Q with old radiation, hole, Ref or E_F. -/
theorem reset_reference {R : Type*} [Fintype R] [DecidableEq R]
    (ρ : Density (R × Qubit)) :
    (resetQ.withReference R).apply ρ = ρ.marginalRight.tensor (maximallyMixed Qubit) := by
  have hh2 : (Real.sqrt (2 : ℝ) : ℂ)^2=(2 : ℂ) := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  apply density_ext
  ext ⟨r,a⟩ ⟨s,b⟩
  rw [resetQ.withReference_entry]
  fin_cases a <;> fin_cases b <;>
    norm_num [resetQ,replacementFamily,replacementOp,FiniteLaw.uniform,
      Density.marginalRight,partialTraceRight,Density.tensor,maximallyMixed,
      Matrix.diagonal_apply,Matrix.kronecker_apply,Fintype.sum_prod_type,
      Fin.sum_univ_succ,Qubit,Complex.star_def,hh2] <;>
    ring_nf <;> norm_num [hh2] <;> ring

theorem reset_all_density (ρ : Density Qubit) : resetQ.apply ρ = maximallyMixed Qubit := by
  rw [resetQ,replacement_all_density]
  apply density_ext
  ext a b
  norm_num [lawDensity,maximallyMixed,FiniteLaw.uniform,Matrix.diagonal_apply,Qubit]

/-- Two distinct physical inputs have exactly the same output density. -/
theorem reset_not_injective : ¬Function.Injective resetQ.apply := by
  intro hi
  have he : basisState (0 : Qubit)=basisState (1 : Qubit) :=
    hi ((reset_all_density _).trans (reset_all_density _).symm)
  have h := congrArg (fun σ : Density Qubit=>σ.matrix 0 0) he
  norm_num [basisState,Density.pure,Matrix.vecMulVec] at h

/-- No isometric/unitary conjugation implements this channel on all inputs. -/
theorem reset_not_unitary (U : CMatrix Qubit Qubit) (hU : IsEncoding U) :
    ¬∀ ρ : Density Qubit,resetQ.apply ρ=ρ.encode U hU := by
  intro h
  have hc (ρ : Density Qubit) : Uᴴ*(ρ.encode U hU).matrix*U=ρ.matrix := by
    change Uᴴ*(U*ρ.matrix*Uᴴ)*U=ρ.matrix
    calc
      _ = (Uᴴ*U)*ρ.matrix*(Uᴴ*U) := by noncomm_ring
      _ = _ := by rw [hU,Matrix.one_mul,Matrix.mul_one]
  have he : (basisState (0 : Qubit)).encode U hU=(basisState (1 : Qubit)).encode U hU :=
    (h _).symm.trans (((reset_all_density _).trans (reset_all_density _).symm).trans (h _))
  have hm : (basisState (0 : Qubit)).matrix=(basisState (1 : Qubit)).matrix := by
    calc
      _ = Uᴴ*((basisState (0 : Qubit)).encode U hU).matrix*U := (hc _).symm
      _ = Uᴴ*((basisState (1 : Qubit)).encode U hU).matrix*U :=
        congrArg (fun σ : Density Qubit=>Uᴴ*σ.matrix*U) he
      _ = _ := hc _
  have hz := congrFun (congrFun hm 0) 0
  norm_num [basisState,Density.pure,Matrix.vecMulVec] at hz

section Emission
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- After choosing the emitted Q, reset only it. All A and hidden B remain
physical spectators of the replacement channel. -/
def fullReset (ρ : Density (A × (B × Qubit))) : Density ((A × B) × Qubit) :=
  (resetQ.withReference (A × B)).apply (ρ.reindex (Equiv.prodAssoc A B Qubit).symm)

/-- Full post-replacement source; no old-radiation/hole independence assumed. -/
theorem full_reset_return (ρ : Density (A × (B × Qubit))) :
    fullReset ρ = ((ρ.reindex (Equiv.prodAssoc A B Qubit).symm).marginalRight).tensor
      (maximallyMixed Qubit) := reset_reference _

/-- The physical new-radiation port (A,Q), tracing only hidden B. -/
def radiationOutput (ρ : Density (A × (B × Qubit))) : Density (A × Qubit) :=
  ((fullReset ρ).reindex ((Equiv.prodAssoc A B Qubit).trans
    (emissionRegroup A B Qubit))).marginalRight

theorem radiation_output_return (ρ : Density (A × (B × Qubit))) :
    radiationOutput ρ=ρ.marginalRight.tensor (maximallyMixed Qubit) := by
  rw [radiationOutput,full_reset_return]
  apply density_ext
  ext ⟨a,q⟩ ⟨c,r⟩
  change (∑ b : B,(∑ u : Qubit,ρ.matrix (a,(b,u)) (c,(b,u)))*
      (maximallyMixed Qubit).matrix q r) =
    (∑ bu : B × Qubit,ρ.matrix (a,bu) (c,bu))*(maximallyMixed Qubit).matrix q r
  rw [← Finset.sum_mul,Fintype.sum_prod_type]

/-- Arbitrary actual hole-local evolution precedes the reset. A may include
old radiation and every untouched external Ref/E_F. Hidden B is not declared
unchanged; its trace is taken only at the returned radiation port. -/
theorem hole_step_return (ρ : Density (A × (B × Qubit)))
    (V : CMatrix (B × Qubit) (B × Qubit)) (hV : IsEncoding V) :
    radiationOutput (interiorEvolution ρ V hV)=
      ρ.marginalRight.tensor (maximallyMixed Qubit) := by
  rw [radiation_output_return,interiorEvolution_marginal]
end Emission

/-- Physical successive radiation register: empty initially, one new Q at
 each emission. This recurrence performs the actual complete reset channel. -/
def Radiation : ℕ → Type
  | 0 => Unit
  | t+1 => Radiation t × Qubit

instance radiationFintype : (t : ℕ) → Fintype (Radiation t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t+1 => letI := radiationFintype t
           inferInstanceAs (Fintype (Radiation t × Qubit))
instance radiationDecidable : (t : ℕ) → DecidableEq (Radiation t)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | t+1 => letI := radiationDecidable t
           inferInstanceAs (DecidableEq (Radiation t × Qubit))
instance radiationNonempty : (t : ℕ) → Nonempty (Radiation t)
  | 0 => inferInstanceAs (Nonempty Unit)
  | t+1 => letI := radiationNonempty t
           inferInstanceAs (Nonempty (Radiation t × Qubit))

/-- The basis-zero emitted input is an analysis representative, not an extra
physical preparation in the bill: actual_step_matches_iteration derives the
same next marginal from ANY original emitted input and hole correlations. -/
def radiation : (t : ℕ) → Density (Radiation t)
  | 0 => basisState ()
  | t+1 => (resetQ.withReference (Radiation t)).apply ((radiation t).tensor (basisState (0 : Qubit)))

theorem radiation_successor (t : ℕ) :
    radiation (t+1)=(radiation t).tensor (maximallyMixed Qubit) := by
  change (resetQ.withReference (Radiation t)).apply
    ((radiation t).tensor (basisState (0 : Qubit))) = _
  rw [reset_reference,density_tensor_marginal]

/-- The representative recursion is the marginal of EVERY original hole
step with that previous radiation, not an assumed desired next state. -/
theorem actual_step_matches_iteration (t : ℕ) {B : Type*} [Fintype B] [DecidableEq B]
    (ρ : Density (Radiation t × (B × Qubit)))
    (V : CMatrix (B × Qubit) (B × Qubit)) (hV : IsEncoding V)
    (hold : ρ.marginalRight=radiation t) :
    radiationOutput (interiorEvolution ρ V hV)=radiation (t+1) := by
  rw [hole_step_return,hold,radiation_successor]

theorem radiation_maximally_mixed (t : ℕ) : radiation t=maximallyMixed (Radiation t) := by
  induction t with
  | zero =>
    have hc0 : Fintype.card (Radiation 0)=1 := by
      exact Fintype.card_congr (show Radiation 0 ≃ Unit from Equiv.refl Unit)
    apply density_ext
    ext a b
    cases a
    cases b
    norm_num [radiation,Radiation,radiationFintype,maximallyMixed,basisState,Density.pure,Matrix.vecMulVec,hc0]
  | succ t ih =>
    rw [radiation_successor,ih,maximallyMixed_tensor]
    rfl

private theorem radiation_card (t : ℕ) : Fintype.card (Radiation t)=2^t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [Radiation,Fintype.card_prod,ih,pow_succ,Qubit]

theorem radiation_entropy (t : ℕ) : renyiTwoBits (radiation t)=(t : ℝ) := by
  rw [radiation_maximally_mixed,maximallyMixed_entropy,radiation_card,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_pow]
  have hl : Real.log (2 : ℝ)≠0 := ne_of_gt (Real.log_pos (by norm_num))
  simp [hl]

/-- The original finite absorbing clock: no extra reset is performed at n. -/
def atClock {n : ℕ} (c : EvaporationClock n) : Density (Radiation c.val) := radiation c.val

theorem at_clock_entropy {n : ℕ} (c : EvaporationClock n) :
    renyiTwoBits (atClock c)=(c.val : ℝ) := radiation_entropy c.val

def observation {n : ℕ} (c : EvaporationClock n) : GridState n :=
  (c,entropyIndex n (renyiTwoBits (atClock c)))

theorem observation_return {n : ℕ} (c : EvaporationClock n) : observation c=(c,c) := by
  change (c,entropyIndex n (renyiTwoBits (atClock c)))=(c,c)
  have he : entropyIndex n (renyiTwoBits (atClock c))=c := by
    apply Fin.ext
    change (entropyIndex n (renyiTwoBits (atClock c))).val=c.val
    rw [at_clock_entropy]
    exact entropyIndex_nat n c.val (Nat.le_of_lt_succ c.isLt)
  rw [he]

theorem hawking_point_return {n : ℕ} (c : EvaporationClock n) :
    FiniteLaw.point (observation (nextClock c))=hawkingKernel (observation c) := by
  rw [observation_return,observation_return]
  by_cases hc : c=terminalClock n
  · subst c
    simp [nextClock_terminal]
  · have he : hawkingEntropy c=nextClock c := rfl
    simp [hawkingKernel,hawkingNext,hc,he]

/-- Primitive-operation bill of this construction: one discarded emitted
input and one fresh maximally mixed preparation per active emission.
This is not an energy, gate-depth or minimum-environment assertion. -/
def discardPrepareBill : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | t+1 => ((discardPrepareBill t).1+1,(discardPrepareBill t).2+1)

theorem discard_prepare_bill (t : ℕ) : discardPrepareBill t=(t,t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [discardPrepareBill,ih]

end SixBirdsBH.Resolutions.Replacement
