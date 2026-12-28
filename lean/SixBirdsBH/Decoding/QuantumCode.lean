import SixBirdsBH.Decoding.TerminalCosts

noncomputable section
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Instruments.Instrument
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
variable {I J O Ω Ψ K L R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype Ω] [DecidableEq Ω] [Fintype Ψ] [DecidableEq Ψ]
  [Fintype K] [Fintype L] [Fintype R] [DecidableEq R]

theorem quantum_comp_reference (M : Instrument I J Ω K) (N : Instrument J O Ψ L)
    (ρ : Density (R × I)) :
    (((M.comp N).forget).withReference R).apply ρ=
      (N.forget.withReference R).apply ((M.forget.withReference R).apply ρ) := by
  have he : ((M.comp N).withReference R).op=((M.withReference R).comp (N.withReference R)).op := by
    funext p q
    change (1 : CMatrix R R) ⊗ₖ (N.op p.2 q.2*M.op p.1 q.1)=
      ((1 : CMatrix R R) ⊗ₖ N.op p.2 q.2)*((1 : CMatrix R R) ⊗ₖ M.op p.1 q.1)
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  apply density_ext
  change krausMap ((M.comp N).withReference R).forget.op ρ.matrix=_
  have hf : ((M.comp N).withReference R).forget.op=
      ((M.withReference R).comp (N.withReference R)).forget.op := by
    funext p
    exact congrFun (congrFun he p.1) p.2
  rw [hf]
  exact congrArg Density.matrix (comp_forget (M.withReference R) (N.withReference R) ρ)

theorem ofChannel_quantum_reference (C : KrausFamily I O K) (ρ : Density (R × I)) :
    ((ofChannel C).forget.withReference R).apply ρ=(C.withReference R).apply ρ := by
  apply density_ext
  simp only [KrausFamily.apply,krausMap,forget,ofChannel,KrausFamily.withReference,
    Fintype.sum_prod_type,Fintype.sum_unique]

end SixBirdsBH.Instruments.Instrument

namespace SixBirdsBH.Decoding
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
variable {W D R : Type*} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R]

/-- The actual unconditional quantum output: all classical outcomes and private
Kraus branches are forgotten, with an external reference left untouched. -/
def realizedQuantum (a : ℕ) (w : List (MultiInstruction (AncillaWires W a)))
    (out : Finset (AncillaWires W a)) (ρ : Density (R × Basis W)) :=
  ((realizedProgram a w out).forget.withReference R).apply ρ

theorem realized_quantum_return (a : ℕ) (w : List (MultiInstruction (AncillaWires W a)))
    (out : Finset (AncillaWires W a)) (ρ : Density (R × Basis W)) :
    realizedQuantum a w out ρ=((outputFamily out).withReference R).apply
      (((multiProgram w).forget.withReference R).apply (((ancillaPrepare a).withReference R).apply ρ)) := by
  simp only [realizedQuantum,realizedProgram,Instrument.quantum_comp_reference,
    Instrument.ofChannel_quantum_reference]

theorem zero_ancilla_reference (ρ : Density (R × Basis W)) :
    ((ancillaPrepare (W:=W) 0).withReference R).apply ρ=ρ := by
  rw [ancillaPrepare,isometryFamily_reference]
  simpa only [Matrix.one_kronecker_one] using density_encode_identity ρ _

theorem realized_quantum_zero_ancilla (w : List (MultiInstruction W)) (out : Finset W)
    (ρ : Density (R × Basis W)) :
    realizedQuantum 0 w out ρ=((outputFamily out).withReference R).apply
      (((multiProgram w).forget.withReference R).apply ρ) := by
  rw [realized_quantum_return,zero_ancilla_reference]

/-- Quantum outputs have exactly the declared logical wire set. An output
chart only renames selected wires; it is not a free arbitrary basis permutation. -/
def QuantumCode (W D : Type*) [Fintype W] [DecidableEq W] [Fintype D] (a d : ℕ) :=
  (c : MultiCode W Unit a d) × (Selected c.2.2.1 ≃ D)

instance quantumCodeFintype (a d : ℕ) : Fintype (QuantumCode W D a d) := by
  unfold QuantumCode
  exact inferInstance

def quantumCodeRun {a d : ℕ} (c : QuantumCode W D a d) (ρ : Density (Basis D × Basis W)) :
    Density (Basis D × Basis D) :=
  (realizedQuantum c.1.1.val c.1.2.1.val c.1.2.2.1 ρ).reindex
    (Equiv.prodCongr (Equiv.refl _) (wireBasisEquiv c.2))

def quantumBellFidelity (ρ : Density (Basis D × Basis D)) : ℝ :=
  (Matrix.trace ((bellDensity (Basis D)).matrix*ρ.matrix)).re

def QuantumExactSuccess {a d : ℕ} (ρ : Density (Basis D × Basis W)) (c : QuantumCode W D a d) : Prop :=
  quantumCodeRun c ρ=bellDensity (Basis D)

def QuantumApproxSuccess {a d : ℕ} (ρ : Density (Basis D × Basis W)) (c : QuantumCode W D a d)
    (ε : ℝ) : Prop := 0≤ε ∧ ε≤1 ∧ 1-ε≤quantumBellFidelity (quantumCodeRun c ρ)

def QuantumExactAt (ρ : Density (Basis D × Basis W)) (a d : ℕ) : Prop :=
  ∃ c : QuantumCode W D a d,QuantumExactSuccess ρ c

def QuantumApproxAt (ρ : Density (Basis D × Basis W)) (a d : ℕ) (ε : ℝ) : Prop :=
  ∃ c : QuantumCode W D a d,QuantumApproxSuccess ρ c ε

theorem quantum_bell_fidelity_one : quantumBellFidelity (bellDensity (Basis D))=1 := by
  unfold quantumBellFidelity
  rw [(show HasPureKet (bellDensity (Basis D)) from ⟨_,rfl⟩).idempotent,(bellDensity _).trace_one]
  rfl

theorem quantum_exact_implies_approx {a d : ℕ} (ρ : Density (Basis D × Basis W))
    (c : QuantumCode W D a d) (h : QuantumExactSuccess ρ c) {ε : ℝ}
    (hε : 0≤ε) (hε1 : ε≤1) : QuantumApproxSuccess ρ c ε := by
  refine ⟨hε,hε1,?_⟩
  rw [h,quantum_bell_fidelity_one]
  linarith

theorem quantum_approx_tolerance_monotone {a d : ℕ} (ρ : Density (Basis D × Basis W))
    (c : QuantumCode W D a d) {ε δ : ℝ} (h : QuantumApproxSuccess ρ c ε)
    (hεδ : ε≤δ) (hδ : δ≤1) : QuantumApproxSuccess ρ c δ :=
  ⟨h.1.trans hεδ,hδ,by linarith [h.2.2]⟩

end SixBirdsBH.Decoding
