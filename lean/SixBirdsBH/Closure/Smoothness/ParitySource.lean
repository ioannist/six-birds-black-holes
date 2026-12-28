import SixBirdsBH.Closure.Translation.Smoothness
import SixBirdsBH.Closure.TemporalSource
import SixBirdsBH.Decoding.NativeOutput.Run
import Mathlib.Data.Fin.Tuple.Basic

/-! Exact finite balanced occupation source and its deterministic parity
ports. The source is normalized from its own occupation amplitudes before
any factorization/readout comparison. No horizon vacuum, local acquisition,
physical pricing or source-time identification is inferred from a real
parameter. The coarse Bell instrument retains its actual quantum backaction. -/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder

namespace SixBirdsBH.Closure.Smoothness.ParitySource

open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Instruments SixBirdsBH.Decoding SixBirdsBH.Access
attribute [local instance] Classical.propDecidable

/-- Raw finite occupation Schmidt amplitudes, before normalization. -/
def raw (lambda : ℝ) (N : ℕ) (p : Fin N × Fin N) : ℂ :=
  if p.1=p.2 then ((lambda^p.1.val : ℝ) : ℂ) else 0

def normSum (lambda : ℝ) (N : ℕ) : ℝ := ∑ k : Fin N,(lambda^k.val)^2

private theorem normSum_nonneg (lambda : ℝ) (N : ℕ) : 0≤normSum lambda N :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem normSum_pos (lambda : ℝ) (N : ℕ) (hN : 0<N) : 0<normSum lambda N := by
  have hh : (lambda^(⟨0,hN⟩ : Fin N).val)^2≤normSum lambda N := by
    unfold normSum
    exact Finset.single_le_sum (fun (i : Fin N) _ => sq_nonneg (lambda^i.val))
      (Finset.mem_univ (⟨0,hN⟩ : Fin N))
  simpa using lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (by simpa using hh)

private theorem raw_norm (lambda : ℝ) (N : ℕ) :
    (∑ p : Fin N × Fin N,raw lambda N p*star (raw lambda N p))=(normSum lambda N : ℂ) := by
  simp [raw,normSum,Fintype.sum_prod_type,pow_two]

/-- Actual normalized finite source: only positivity of its independently
computed norm is used. No desired factorization is a constructor field. -/
def source (lambda : ℝ) (N : ℕ) (hN : 0<N) : Density (Fin N × Fin N) where
  matrix := (normSum lambda N)⁻¹ • Matrix.vecMulVec (raw lambda N) (star (raw lambda N))
  positive := (Matrix.posSemidef_vecMulVec_self_star (raw lambda N)).smul
    (inv_nonneg.mpr (normSum_nonneg lambda N))
  trace_one := by
    rw [Matrix.trace_smul,Matrix.trace_vecMulVec]
    change (normSum lambda N)⁻¹ • (∑ p,raw lambda N p*star (raw lambda N p))=1
    rw [raw_norm,Complex.real_smul]
    simp only [Complex.ofReal_inv]
    exact inv_mul_cancel₀ (by exact_mod_cast (normSum_pos lambda N hN).ne')

/-- Actual balanced n<2L even/odd split; inverse is the occupation number
2*k+b, not an arbitrary Hilbert-space permutation. -/
def occupationSplit (L : ℕ) : Fin (2*L) ≃ (Qubit × Fin L) :=
  (finCongr (Nat.mul_comm 2 L)).trans
    ((finProdFinEquiv (m:=L) (n:=2)).symm.trans (Equiv.prodComm _ _))

theorem occupation_inverse (L : ℕ) (b : Qubit) (k : Fin L) :
    ((occupationSplit L).symm (b,k)).val=b.val+2*k.val := rfl

theorem occupation_parity (L : ℕ) (k : Fin (2*L)) :
    ((occupationSplit L k).1).val=k.val%2 := rfl

def parityChart (L : ℕ) : (Fin (2*L) × Fin (2*L)) ≃ ((Qubit × Qubit) × (Fin L × Fin L)) where
  toFun p := (((occupationSplit L p.1).1,(occupationSplit L p.2).1),
    ((occupationSplit L p.1).2,(occupationSplit L p.2).2))
  invFun p := ((occupationSplit L).symm (p.1.1,p.2.1),(occupationSplit L).symm (p.1.2,p.2.2))
  left_inv p := by simp
  right_inv p := by simp

theorem normSum_balanced (lambda : ℝ) (L : ℕ) :
    normSum lambda (2*L)=(1+lambda^2)*normSum (lambda^2) L := by
  unfold normSum
  rw [← (occupationSplit L).symm.sum_comp]
  simp only [Fintype.sum_prod_type,occupation_inverse]
  simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Fin.sum_univ_zero,
    zero_add,add_zero,pow_add,pow_zero,pow_one,one_mul,pow_mul,mul_pow]
  simp only [Finset.mul_sum,add_mul,one_mul,Finset.sum_add_distrib]
  ring

private theorem normSum_two (lambda : ℝ) : normSum lambda 2=1+lambda^2 := by
  simp [normSum,Fin.sum_univ_succ]

private theorem raw_factor (lambda : ℝ) (L : ℕ) (b : Qubit × Qubit) (k : Fin L × Fin L) :
    raw lambda (2*L) ((parityChart L).symm (b,k)) =
      raw lambda 2 b * raw (lambda^2) L k := by
  have he : ((parityChart L).symm (b,k)).1=((parityChart L).symm (b,k)).2 ↔
      b.1=b.2 ∧ k.1=k.2 := by
    change (occupationSplit L).symm (b.1,k.1)=(occupationSplit L).symm (b.2,k.2) ↔ _
    simp only [(occupationSplit L).symm.injective.eq_iff,Prod.mk.injEq]
  by_cases hb : b.1=b.2 <;> by_cases hk : k.1=k.2 <;>
    simp [raw,he,hb,hk,parityChart,occupation_inverse,pow_add,pow_mul]

/-- The normalized ORIGINAL occupation source earns the product under the
physical parity/quotient chart. L is fixed by the balanced cutoff beforehand. -/
theorem source_factorization (lambda : ℝ) (L : ℕ) (hL : 0<L) :
    (source lambda (2*L) (by omega)).reindex (parityChart L) =
      (source lambda 2 (by decide)).tensor (source (lambda^2) L hL) := by
  apply density_ext
  ext ⟨b,k⟩ ⟨c,m⟩
  simp only [source,Density.reindex,Density.tensor,Matrix.submatrix_apply,
    Matrix.kronecker_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.star_apply,
    raw_factor,normSum_balanced,normSum_two,Complex.real_smul,star_mul,
    mul_inv_rev,Complex.ofReal_mul]
  ring

def pairState (lambda : ℝ) : Density (Qubit × Qubit) := source lambda 2 (by decide)

/-- Explicit normalized extracted qubit state: support00/11 with amplitude
ratio lambda, i.e. (|00>+lambda|11>)/sqrt(1+lambda^2). -/
theorem pair_entry (lambda : ℝ) (a b c d : Qubit) :
    (pairState lambda).matrix (a,b) (c,d) =
      if a=b ∧ c=d then (((lambda^a.val*lambda^c.val)/(1+lambda^2) : ℝ) : ℂ) else 0 := by
  by_cases hab : a=b <;> by_cases hcd : c=d <;>
    simp [pairState,source,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.star_apply,
      raw,hab,hcd,normSum_two,Complex.real_smul,
      div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem extracted_pair_exact (lambda : ℝ) (L : ℕ) (hL : 0<L) :
    ((source lambda (2*L) (by omega)).reindex (parityChart L)).marginalRight = pairState lambda := by
  rw [source_factorization lambda L hL,density_tensor_marginal]
  rfl

theorem bell_fidelity (lambda : ℝ) :
    bellOverlap (pairState lambda)=(1+lambda)^2/(2*(1+lambda^2)) := by
  have hn : (1+lambda^2 : ℝ)≠0 := ne_of_gt (by positivity)
  unfold bellOverlap
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type]
  simp_rw [pair_entry]
  norm_num [Fin.sum_univ_succ,bell_density_entry,Qubit,← Complex.ofReal_pow,
    ← Complex.ofReal_add,← Complex.ofReal_inv]
  field_simp

/-- Little-endian occupation digits; bit0 is least significant. This
recursion fixes the number encoding rather than choosing an arbitrary
finite-cardinality equivalence. -/
def digitEquiv : (d : ℕ) → Basis (Fin d) ≃ Fin (2^d)
  | 0 =>
    { toFun _ := 0
      invFun _ := fun q => Fin.elim0 q
      left_inv b := by funext q;exact Fin.elim0 q
      right_inv k := by apply Fin.ext;have := k.isLt;norm_num at this ⊢;try omega }
  | d+1 =>
    ((Fin.consEquiv (fun _ : Fin (d+1) => Qubit)).symm.trans
      (Equiv.prodCongr (Equiv.refl Qubit) (digitEquiv d))).trans
        ((Equiv.prodComm _ _).trans
          (finProdFinEquiv.trans (finCongr (by simp [Nat.pow_succ]))))

theorem digit_succ_value (d : ℕ) (b : Basis (Fin (d+1))) :
    (digitEquiv (d+1) b).val=(b 0).val+2*(digitEquiv d (Fin.tail b)).val := rfl

abbrev ModeWires (d : ℕ) := Unit ⊕ Fin d
abbrev Wires (d : ℕ) := ModeWires d ⊕ ModeWires d

def modeOccupation (d : ℕ) : Basis (ModeWires d) ≃ Fin (2*(2^d)) :=
  (sumBasisEquiv Unit (Fin d)).trans
    ((Equiv.prodCongr unitBasisEquiv (digitEquiv d)).trans ((occupationSplit (2^d)).symm))

/-- The retained parity port is the ACTUAL named .inl() bit. -/
theorem named_parity (d : ℕ) (b : Basis (ModeWires d)) :
    (occupationSplit (2^d) (modeOccupation d b)).1=b (.inl ()) ∧
    (occupationSplit (2^d) (modeOccupation d b)).2=
      digitEquiv d (fun q => b (.inr q)) := by
  simp [modeOccupation,sumBasisEquiv,unitBasisEquiv]

def wireOccupation (d : ℕ) : Basis (Wires d) ≃ (Fin (2*(2^d)) × Fin (2*(2^d))) :=
  (sumBasisEquiv (ModeWires d) (ModeWires d)).trans
    (Equiv.prodCongr (modeOccupation d) (modeOccupation d))

def wireSplit (d : ℕ) : Wires d ≃ (Bool ⊕ (Fin d ⊕ Fin d)) where
  toFun
    | .inl (.inl _) => .inl false
    | .inr (.inl _) => .inl true
    | .inl (.inr q) => .inr (.inl q)
    | .inr (.inr q) => .inr (.inr q)
  invFun
    | .inl false => .inl (.inl ())
    | .inl true => .inr (.inl ())
    | .inr (.inl q) => .inl (.inr q)
    | .inr (.inr q) => .inr (.inr q)
  left_inv p := by
    rcases p with (u | q) | (u | q)
    · cases u;rfl
    · rfl
    · cases u;rfl
    · rfl
  right_inv p := by
    rcases p with b | (q | q)
    · cases b <;> rfl
    · rfl
    · rfl

def wireParityChart (d : ℕ) :
    Basis (Wires d) ≃ ((Qubit × Qubit) × (Basis (Fin d) × Basis (Fin d))) :=
  (cutBasisEquiv (wireSplit d)).trans
    (Equiv.prodCongr twoBasisEquiv (sumBasisEquiv (Fin d) (Fin d)))

def wireSource (lambda : ℝ) (d : ℕ) : Density (Basis (Wires d)) :=
  (source lambda (2*(2^d)) (by positivity)).reindex (wireOccupation d).symm

private theorem wire_diagram (d : ℕ) :
    (wireParityChart d).trans (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (digitEquiv d) (digitEquiv d))) =
      (wireOccupation d).trans (parityChart (2^d)) := by
  apply Equiv.ext
  intro b
  simp [wireParityChart,wireOccupation,modeOccupation,parityChart,wireSplit,
    cutBasisEquiv,sumBasisEquiv,wireBasisEquiv,twoBasisEquiv,unitBasisEquiv]

private theorem wire_factorization (lambda : ℝ) (d : ℕ) :
    (wireSource lambda d).reindex (wireParityChart d) =
      (pairState lambda).tensor
        ((source (lambda^2) (2^d) (by positivity)).reindex
          (Equiv.prodCongr (digitEquiv d).symm (digitEquiv d).symm)) := by
  apply density_reindex_injective (Equiv.prodCongr (Equiv.refl (Qubit × Qubit))
    (Equiv.prodCongr (digitEquiv d) (digitEquiv d)))
  rw [density_reindex_trans,wire_diagram,wireSource,density_reindex_trans]
  rw [← Equiv.trans_assoc,Equiv.symm_trans_self,Equiv.refl_trans]
  rw [source_factorization lambda (2^d) (by positivity),tensor_reindex_pair]
  have hc := density_reindex_symm (source (lambda^2) (2^d) (by positivity))
    (Equiv.prodCongr (digitEquiv d).symm (digitEquiv d).symm)
  rw [show Equiv.prodCongr (digitEquiv d) (digitEquiv d) =
    (Equiv.prodCongr (digitEquiv d).symm (digitEquiv d).symm).symm from rfl,hc]
  rfl

def wireSelector (d : ℕ) := traceFamily (wireParityChart d)

theorem named_wire_pair_return (lambda : ℝ) (d : ℕ) :
    (wireSelector d).apply (wireSource lambda d)=pairState lambda := by
  apply density_ext
  change krausMap (traceFamily (wireParityChart d)).op (wireSource lambda d).matrix = _
  rw [traceFamily_map]
  change (((wireSource lambda d).reindex (wireParityChart d)).marginalRight).matrix = _
  rw [wire_factorization,density_tensor_marginal]

/-- Actual binary coarse Bell instrument on the TWO NAMED parity bits.
All quotient wires are preserved until a declared completed-end trace. -/
def wireBellInstrument (d : ℕ) : Instrument (Basis (Wires d)) (Basis (Wires d)) Bool Unit :=
  SixBirdsBH.Architecture.SelectiveTomography.chartInstrument
    ((wireParityChart d).trans (Equiv.prodComm _ _)).symm
    ((luders binaryBellPOVM binary_bell_projective).withReference
      (Basis (Fin d) × Basis (Fin d)))

theorem wire_bell_operator (d : ℕ) (b : Bool) :
    relocate (wireParityChart d) ((wireBellInstrument d).op b ()) =
      binaryBellPOVM.effect b ⊗ₖ
        (1 : CMatrix (Basis (Fin d) × Basis (Fin d)) _) := by
  ext ⟨p,k⟩ ⟨q,m⟩
  change (1 : CMatrix (Basis (Fin d) × Basis (Fin d)) _) k m *
      binaryBellPOVM.effect b p q =
    binaryBellPOVM.effect b p q * (1 : CMatrix (Basis (Fin d) × Basis (Fin d)) _) k m
  exact mul_comm _ _

/-- Full subnormalized quantum branch return for arbitrary complex inputs,
external Ref/E_F and quotient blocks. NO is I-Bell, not four fine branches. -/
theorem wire_bell_reference_branch {R : Type} [Fintype R] [DecidableEq R]
    (d : ℕ) (b : Bool) (X : CMatrix (R × Basis (Wires d)) _) :
    let e := Equiv.prodCongr (Equiv.refl R) (wireParityChart d)
    let K := (1 : CMatrix R R) ⊗ₖ (binaryBellPOVM.effect b ⊗ₖ
      (1 : CMatrix (Basis (Fin d) × Basis (Fin d)) _))
    relocate e (((wireBellInstrument d).withReference R).branch b X) =
      K*relocate e X*Kᴴ := by
  dsimp only
  simp only [Instrument.branch,krausMap,Fintype.sum_unique,relocate_mul,relocate_adjoint]
  change relocate (Equiv.prodCongr (Equiv.refl R) (wireParityChart d))
      ((1 : CMatrix R R) ⊗ₖ (wireBellInstrument d).op b ()) *
        relocate (Equiv.prodCongr (Equiv.refl R) (wireParityChart d)) X *
      (relocate (Equiv.prodCongr (Equiv.refl R) (wireParityChart d))
        ((1 : CMatrix R R) ⊗ₖ (wireBellInstrument d).op b ()))ᴴ = _
  rw [NativeOutput.relocate_reference,wire_bell_operator]

theorem actual_binary_bell (lambda : ℝ) :
    (luders binaryBellPOVM binary_bell_projective).probability true (pairState lambda) =
      (1+lambda)^2/(2*(1+lambda^2)) := by
  rw [luders_probability]
  change (Matrix.trace (binaryBellPOVM.effect true*(pairState lambda).matrix)).re = _
  rw [binary_bell_true_effect]
  exact bell_fidelity lambda

/-- Actual original occupation source, named parity ports and coarse Bell
instrument. Its probability is exact at every balanced power-of-two cutoff. -/
theorem wire_bell_probability (lambda : ℝ) (d : ℕ) :
    (wireBellInstrument d).probability true (wireSource lambda d) =
      (1+lambda)^2/(2*(1+lambda^2)) := by
  let q := (source (lambda^2) (2^d) (by positivity)).reindex
    (Equiv.prodCongr (digitEquiv d).symm (digitEquiv d).symm)
  have hx : relocate (wireParityChart d) (wireSource lambda d).matrix =
      (pairState lambda).matrix ⊗ₖ q.matrix :=
    congrArg Density.matrix (wire_factorization lambda d)
  unfold Instrument.probability
  rw [← relocate_trace (wireParityChart d)]
  simp only [Instrument.branch,krausMap,Fintype.sum_unique,relocate_mul,relocate_adjoint]
  rw [wire_bell_operator,hx,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,
    Matrix.trace_kronecker,q.trace_one,mul_one]
  simpa only [Instrument.probability,Instrument.branch,krausMap,Fintype.sum_unique,luders] using
    actual_binary_bell lambda

/-- A real B-local Z intervention, rather than replacement of a density by
chosen diagonal data. Its complete outcome is forgotten in this control. -/
def bZInstrument : Instrument (Qubit × Qubit) (Qubit × Qubit) Qubit Unit :=
  luders (rightPOVM (I:=Qubit) zPOVM) (rightPOVM_projective zPOVM zPOVM_projective)

def dephasedPair (lambda : ℝ) : Density (Qubit × Qubit) :=
  bZInstrument.forget.apply (pairState lambda)

private theorem dephased_entry (lambda : ℝ) (a b c d : Qubit) :
    (dephasedPair lambda).matrix (a,b) (c,d) =
      if (a,b)=(c,d) then (pairState lambda).matrix (a,b) (a,b) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [dephasedPair,bZInstrument,Instrument.forget,KrausFamily.apply,krausMap,
      luders,rightPOVM,zPOVM,basisState,Density.pure,Matrix.vecMulVec,Matrix.kronecker_apply,
      Matrix.one_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,
      pairState,source,raw,Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

/-- Same local thermal/parity marginals, different joint coherence. Both
marginal identities are EARNED from the actual B-Z intervention. -/
theorem dephased_same_marginals (lambda : ℝ) :
    (dephasedPair lambda).marginalRight=(pairState lambda).marginalRight ∧
    ((dephasedPair lambda).reindex (Equiv.prodComm _ _)).marginalRight =
      ((pairState lambda).reindex (Equiv.prodComm _ _)).marginalRight := by
  constructor
  · apply density_ext
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Density.marginalRight,partialTraceRight,dephased_entry,
        pairState,source,raw,Matrix.smul_apply,Matrix.vecMulVec_apply,Fin.sum_univ_succ,Qubit]
  · apply density_ext
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [Density.marginalRight,partialTraceRight,Density.reindex,dephased_entry,
        pairState,source,raw,Matrix.smul_apply,Matrix.vecMulVec_apply,Fin.sum_univ_succ,Qubit]

/-- The actual dephased same-marginal control has Bell probability1/2.
For positive lambda the returned gap is strictly positive; compatibility
with every B intervention is therefore not asserted. -/
theorem dephased_bell_return (lambda : ℝ) :
    bellOverlap (dephasedPair lambda)=1/2 ∧
    bellOverlap (pairState lambda)-bellOverlap (dephasedPair lambda)=lambda/(1+lambda^2) := by
  have hf : bellOverlap (dephasedPair lambda)=1/2 := by
    have hn : (1+lambda^2 : ℝ)≠0 := ne_of_gt (by positivity)
    unfold bellOverlap
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fintype.sum_prod_type]
    simp_rw [dephased_entry]
    simp_rw [pair_entry]
    norm_num [Fin.sum_univ_succ,bell_density_entry,Qubit,← Complex.ofReal_pow,
      ← Complex.ofReal_add,← Complex.ofReal_inv]
    field_simp
  refine ⟨hf,?_⟩
  rw [hf,bell_fidelity]
  have hn : (1+lambda^2 : ℝ)≠0 := ne_of_gt (by positivity)
  field_simp
  ring

#print axioms raw
#print axioms normSum
#print axioms normSum_pos
#print axioms source
#print axioms occupationSplit
#print axioms occupation_inverse
#print axioms occupation_parity
#print axioms parityChart
#print axioms normSum_balanced
#print axioms source_factorization
#print axioms pairState
#print axioms pair_entry
#print axioms extracted_pair_exact
#print axioms bell_fidelity
#print axioms digitEquiv
#print axioms digit_succ_value
#print axioms ModeWires
#print axioms Wires
#print axioms modeOccupation
#print axioms named_parity
#print axioms wireOccupation
#print axioms wireSplit
#print axioms wireParityChart
#print axioms wireSource
#print axioms wireSelector
#print axioms named_wire_pair_return
#print axioms wireBellInstrument
#print axioms wire_bell_operator
#print axioms wire_bell_reference_branch
#print axioms actual_binary_bell
#print axioms wire_bell_probability
#print axioms bZInstrument
#print axioms dephasedPair
#print axioms dephased_same_marginals
#print axioms dephased_bell_return

end SixBirdsBH.Closure.Smoothness.ParitySource


