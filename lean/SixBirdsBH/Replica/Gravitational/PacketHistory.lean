import SixBirdsBH.Replica.Gravitational.PacketCircuit
/-! The two checkpoints of the actual finite packet apparatus. Only the
frame-label summand swaps a bit. The other summands are retained. The
reference is never acted on or used to select a pulse. -/
noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Replica.Gravitational.PacketCircuit
open SixBirdsQGGR Evaporation EulerGaussianReceiver
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1500000

abbrev Bit := Fin 2
abbrev Bath := Bit × Bit × Bit
abbrev Active := Carrier × Bath
abbrev Full := Active × Bit

def numerical : Rows ≃ Bath :=
  (finProdFinEquiv (m:=2) (n:=4)).symm.trans
    ((Equiv.refl Bit).prodCongr (finProdFinEquiv (m:=2) (n:=2)).symm)

inductive Stage | first | second | third

def swapBit (j : Stage) (a b : Bath) : Bath × Bath :=
  match j with
  | .first => ((b.1, a.2), (a.1, b.2))
  | .second => ((a.1, b.2.1, a.2.2), (b.1, a.2.1, b.2.2))
  | .third => ((a.1, a.2.1, b.2.2), (b.1, b.2.1, a.2.2))

def visit (j : Stage) : Active → Active
  | (.inl (.inl i), b) =>
    let z := swapBit j (numerical i) b
    (.inl (.inl (numerical.symm z.1)), z.2)
  | other => other

theorem visit_twice (j : Stage) : Function.Involutive (visit j) := by
  rintro ⟨((i|d)|r), b⟩
  · simp only [visit, Equiv.apply_symm_apply]
    cases j <;> simp [swapBit]
  · rfl
  · rfl

def putDiary : Bit ↪ Active where
  toFun i := (.inl (.inr i), 0, 0, 0)
  inj' := by intro i j h; simpa using h

/-- Two precompiled native words. They are fixed throughout the receiving
experiment, including as the packet Gram and the Gaussian draw change. -/
structure Program where
  load : List Pulse
  frame : List Pulse

namespace Program

def release (p : Program) (j : Stage) : Circuit Active Active :=
  let v := (word .frame p.frame).keep Bath
  (v.adj.thenDo (.embed ⟨visit j,(visit_twice j).injective⟩)).thenDo v

def prepared (p : Program) : Circuit Bit Active :=
  (Circuit.embed putDiary).thenDo ((word .diary p.load).keep Bath)

def early (p : Program) := p.prepared.thenDo (p.release .first)

/-- Continue the entire first checkpoint. In particular there is no
re-draw, projection, trace or non-unitary restart between the two times. -/
def late (p : Program) := p.early.thenDo (p.release .second)

def joint (w : Circuit Bit Active) (X : Physical) : Density Full :=
  (bellDensity Bit).encode ((w.keep Bit).run X) ((w.keep Bit).iso X)

theorem closed (p : Program) (X : Physical) :
    (joint p.early X).matrix.trace = 1 ∧ (joint p.late X).matrix.trace = 1 :=
  ⟨(joint p.early X).trace_one,(joint p.late X).trace_one⟩

theorem joint_cont (w : Circuit Bit Active) :
    Continuous (fun X => (joint w X).matrix) :=
  ((w.keep Bit).cont.matrix_mul continuous_const).matrix_mul (w.keep Bit).cont.matrix_conjTranspose

/-- Group the early bath qubit against every discarded leg, including
the reference, the two unobserved qubits and all three carrier summands. -/
def oneCut : Full ≃ Bit × ((Bit × Bit) × Carrier × Bit) where
  toFun z := (z.1.2.1,z.1.2.2,z.1.1,z.2)
  invFun z := ((z.2.2.1,z.1,z.2.1),z.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def twoCut : Full ≃ (Bit × Bit) × (Bit × Carrier × Bit) where
  toFun z := ((z.1.2.1,z.1.2.2.1),z.1.2.2.2,z.1.1,z.2)
  invFun z := ((z.2.2.1,z.1.1,z.1.2,z.2.1),z.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

def bathAt (w : Circuit Bit Active) (e : Full ≃ I × J) (X : Physical) :=
  ((joint w X).reindex e).marginalRight

omit [DecidableEq I] in theorem observed_cont (w : Circuit Bit Active) (e : Full ≃ I × J) :
    Continuous (fun X => purity (bathAt w e X)) := by
  have hc : Continuous (fun X => (bathAt w e X).matrix) := by
    apply continuous_matrix
    intro i j
    exact continuous_finset_sum _ (fun b _ => (joint_cont w).matrix_elem
      (e.symm (i,b)) (e.symm (j,b)))
  exact Complex.continuous_re.comp (hc.matrix_mul hc).matrix_trace

/-- Any isometric motion of the *entire* unobserved carrier gives
the same matrix. It need not preserve a fixed packet subspace. -/
theorem transport {K : Type} [Fintype K] [DecidableEq J] [DecidableEq K]
    (w : Circuit Bit Active) (e : Full ≃ I × J) (X : Physical)
    (V : CMatrix K J) (hV : IsEncoding V) :
    let M := ((joint w X).reindex e).matrix
    partialTraceRight (((1 : CMatrix I I) ⊗ₖ V)*M*((1 : CMatrix I I) ⊗ₖ V)ᴴ) =
      (bathAt w e X).matrix := by
  intro M
  rw [partialTraceRight_local_isometry _ _ hV, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one]
  rfl

def score (p : Program) (X : Physical) : ℝ :=
  purity (bathAt p.early oneCut X) * purity (bathAt p.late twoCut X)

theorem complete_score (p : Program) : Continuous p.score ∧
    ∀ X, 0 < p.score X ∧ p.score X ≤ 1 := by
  refine ⟨(observed_cont p.early oneCut).mul (observed_cont p.late twoCut),fun X => ?_⟩
  exact ⟨mul_pos (purity_pos _) (purity_pos _),
    mul_le_one₀ (purity_le_one _) (purity_pos _).le (purity_le_one _)⟩

end Program

#print axioms visit_twice
#print axioms Program.release
#print axioms Program.closed
#print axioms Program.observed_cont
#print axioms Program.transport
#print axioms Program.complete_score

end SixBirdsBH.Replica.Gravitational.PacketCircuit
