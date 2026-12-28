import SixBirdsBH.Decoding.LiteralChart.Numeric
import SixBirdsBH.Decoding.LiteralNative.Product
import SixBirdsBH.Evaporation.PackedNormalizerFrames.Codec

noncomputable section
set_option maxHeartbeats 2400000
open scoped BigOperators Matrix Kronecker
namespace SixBirdsBH.Decoding.LiteralChart
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open SixBirdsBH.Evaporation.PackedNormalizerFrames

/-- A genuine low-first bit-coordinate bijection, including zero wires. -/
def lowBasis (k : ℕ) : Fin (2^k) ≃ Basis (Fin k) where
  toFun r q := finTwoEquiv.symm (r.val.testBit q.val)
  invFun a := ⟨encodeBits (fun q=>finTwoEquiv (a q)),encodeBits_bound _⟩
  left_inv r := by
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    exact encodeBits_decode_bounded r.isLt
  right_inv a := by
    funext q
    simp only [encodeBits_testBit,Equiv.symm_apply_apply]

def readBit {k : ℕ} (r : Fin (2^k)) (q : ℕ) : Qubit :=
  finTwoEquiv.symm (r.val.testBit q)

theorem lowBasis_bit (k : ℕ) (r : Fin (2^k)) (q : Fin k) :
    lowBasis k r q=readBit r q.val := rfl

variable {F : Type} {f : ℕ}

def classicalWireOrder (theta : Fin f ≃ F) : F ⊕ Fin 1 ≃ Fin (f+1) :=
  (Equiv.sumCongr theta.symm (Equiv.refl (Fin 1))).trans finSumFinEquiv

def classicalReadoutChart (theta : Fin f ≃ F) :
    Fin (2^(f+1)) ≃ Basis F × Basis (Fin 1) :=
  ((lowBasis (f+1)).trans (wireBasisEquiv (classicalWireOrder theta).symm)).trans
    (sumBasisEquiv F (Fin 1))

theorem classicalReadout_roles (theta : Fin f ≃ F) (r : Fin (2^(f+1))) :
    (classicalReadoutChart theta r).1=(fun v=>readBit r (theta.symm v).val) ∧
    (classicalReadoutChart theta r).2=(fun _=>readBit r f) := by
  refine ⟨rfl,?_⟩
  funext d
  have hd : d=0 := Subsingleton.elim _ _
  subst d
  rfl

def quantumWireOrder (theta : Fin f ≃ F) : (Fin 1 ⊕ Fin 1) ⊕ F ≃ Fin (f+2) :=
  ((Equiv.sumCongr finSumFinEquiv theta.symm).trans finSumFinEquiv).trans
    (finCongr (by omega))

def quantumReadoutChart (theta : Fin f ≃ F) :
    Fin (2^(f+2)) ≃ Basis F × (Basis (Fin 1) × Basis (Fin 1)) :=
  (((((lowBasis (f+2)).trans (wireBasisEquiv (quantumWireOrder theta).symm)).trans
    (sumBasisEquiv (Fin 1 ⊕ Fin 1) F)).trans
    (Equiv.prodCongr (sumBasisEquiv (Fin 1) (Fin 1)) (Equiv.refl (Basis F)))).trans
    (Equiv.prodComm _ _))

theorem quantumReadout_roles (theta : Fin f ≃ F) (r : Fin (2^(f+2))) :
    (quantumReadoutChart theta r).1=(fun v=>readBit r (2+(theta.symm v).val)) ∧
    (quantumReadoutChart theta r).2.1=(fun _=>readBit r 0) ∧
    (quantumReadoutChart theta r).2.2=(fun _=>readBit r 1) := by
  refine ⟨rfl,?_,?_⟩ <;> funext d <;>
    have hd : d=0 := Subsingleton.elim _ _
  · subst d; rfl
  · subst d; rfl

/-- Exact current formal EF/Ref/fresh output, read in literal [Ref,fresh,EF] order. -/
def coherentReadoutChart [Fintype F] [DecidableEq F] (theta : Fin f ≃ F) :
    Fin (2^(f+2)) ≃ (Basis (Fin 1 ⊕ F) × Basis (Fin 1)) :=
  (quantumReadoutChart theta).trans SixBirdsBH.Decoding.LiteralNative.efBellChart.symm

variable [Fintype F] [DecidableEq F]

theorem classical_readout_entry (theta : Fin f ≃ F)
    (M : CMatrix (Basis F × Basis (Fin 1)) _) (i j : Fin (2^(f+1))) :
    relocate (classicalReadoutChart theta).symm M i j=
      M ((fun v=>readBit i (theta.symm v).val),(fun _=>readBit i f))
        ((fun v=>readBit j (theta.symm v).val),(fun _=>readBit j f)) := by
  change M (classicalReadoutChart theta i) (classicalReadoutChart theta j)=_
  have h (r : Fin (2^(f+1))) : classicalReadoutChart theta r=
      ((fun v=>readBit r (theta.symm v).val),(fun _=>readBit r f)) := by
    apply Prod.ext
    · exact (classicalReadout_roles theta r).1
    · exact (classicalReadout_roles theta r).2
  rw [h i,h j]

theorem quantum_readout_entry (theta : Fin f ≃ F)
    (M : CMatrix (Basis F × (Basis (Fin 1) × Basis (Fin 1))) _)
    (i j : Fin (2^(f+2))) :
    relocate (quantumReadoutChart theta).symm M i j=
      M ((fun v=>readBit i (2+(theta.symm v).val)),
          ((fun _=>readBit i 0),(fun _=>readBit i 1)))
        ((fun v=>readBit j (2+(theta.symm v).val)),
          ((fun _=>readBit j 0),(fun _=>readBit j 1))) := by
  change M (quantumReadoutChart theta i) (quantumReadoutChart theta j)=_
  have h (r : Fin (2^(f+2))) : quantumReadoutChart theta r=
      ((fun v=>readBit r (2+(theta.symm v).val)),
        ((fun _=>readBit r 0),(fun _=>readBit r 1))) := by
    apply Prod.ext
    · exact (quantumReadout_roles theta r).1
    · apply Prod.ext
      · exact (quantumReadout_roles theta r).2.1
      · exact (quantumReadout_roles theta r).2.2
  rw [h i,h j]

theorem coherent_readout_transport (theta : Fin f ≃ F)
    (M : CMatrix (Basis (Fin 1 ⊕ F) × Basis (Fin 1)) _) :
    relocate (coherentReadoutChart theta).symm M=
      relocate (quantumReadoutChart theta).symm
        (relocate SixBirdsBH.Decoding.LiteralNative.efBellChart M) := by
  rfl

theorem classical_product_readout (theta : Fin f ≃ F)
    (E : CMatrix (Basis F) _) (O : CMatrix (Basis (Fin 1)) _)
    (i j : Fin (2^(f+1))) :
    relocate (classicalReadoutChart theta).symm (E ⊗ₖ O) i j=
      E (fun v=>readBit i (theta.symm v).val) (fun v=>readBit j (theta.symm v).val)*
        O (fun _=>readBit i f) (fun _=>readBit j f) := by
  rw [classical_readout_entry];rfl

theorem quantum_product_readout (theta : Fin f ≃ F)
    (E : CMatrix (Basis F) _) (B : CMatrix (Basis (Fin 1) × Basis (Fin 1)) _)
    (i j : Fin (2^(f+2))) :
    relocate (quantumReadoutChart theta).symm (E ⊗ₖ B) i j=
      E (fun v=>readBit i (2+(theta.symm v).val))
        (fun v=>readBit j (2+(theta.symm v).val))*
      B ((fun _=>readBit i 0),(fun _=>readBit i 1))
        ((fun _=>readBit j 0),(fun _=>readBit j 1)) := by
  rw [quantum_readout_entry];rfl

/-- The actual Bell-source return now has an explicit LOW-first numeric entry. -/
theorem coherent_bell_readout (theta : Fin f ≃ F)
    (M : CMatrix (Basis (Fin 1 ⊕ F) × Basis (Fin 1)) _)
    (E : CMatrix (Basis F) _)
    (h : relocate SixBirdsBH.Decoding.LiteralNative.efBellChart M=
      E ⊗ₖ (bellDensity (Basis (Fin 1))).matrix) (i j : Fin (2^(f+2))) :
    relocate (coherentReadoutChart theta).symm M i j=
      E (fun v=>readBit i (2+(theta.symm v).val))
        (fun v=>readBit j (2+(theta.symm v).val))*
      (bellDensity (Basis (Fin 1))).matrix
        ((fun _=>readBit i 0),(fun _=>readBit i 1))
        ((fun _=>readBit j 0),(fun _=>readBit j 1)) := by
  rw [coherent_readout_transport,h,quantum_product_readout]

#print axioms lowBasis_bit
#print axioms classicalReadout_roles
#print axioms quantumReadout_roles
#print axioms classical_readout_entry
#print axioms quantum_readout_entry
#print axioms coherent_readout_transport
#print axioms classical_product_readout
#print axioms quantum_product_readout
#print axioms coherent_bell_readout
end SixBirdsBH.Decoding.LiteralChart
