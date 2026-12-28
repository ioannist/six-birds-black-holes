import SixBirdsBH.Decoding.PartialCut.SourceKernel
import SixBirdsBH.Decoding.PartialCut.Cleaning
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.CharP.Two

noncomputable section
open scoped BigOperators Matrix CharTwo
namespace SixBirdsBH.Decoding.PartialCut
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery
open LinearMap (BilinForm)

variable {W : Type*} [Fintype W] [DecidableEq W]

def labelPairing : BilinForm (ZMod 2) (BinaryLabel W) :=
  let δ : BilinForm (ZMod 2) (W → ZMod 2) := dotProductBilin (ZMod 2) (ZMod 2)
  δ.comp (LinearMap.fst (ZMod 2) _ _) (LinearMap.snd (ZMod 2) _ _) +
    δ.comp (LinearMap.snd (ZMod 2) _ _) (LinearMap.fst (ZMod 2) _ _)

theorem labelPairing_apply (p q : BinaryLabel W) :
    labelPairing p q = p.1 ⬝ᵥ q.2 + p.2 ⬝ᵥ q.1 := rfl

def xLabel (w : W) : BinaryLabel W := (Pi.single w 1, 0)
def zLabel (w : W) : BinaryLabel W := (0, Pi.single w 1)

@[simp] theorem pairing_x_right (p : BinaryLabel W) (w : W) :
    labelPairing p (xLabel w) = p.2 w := by
  simp [labelPairing_apply, xLabel, dotProduct, Pi.single_apply, mul_ite]
@[simp] theorem pairing_z_right (p : BinaryLabel W) (w : W) :
    labelPairing p (zLabel w) = p.1 w := by
  simp [labelPairing_apply, zLabel, dotProduct, Pi.single_apply, mul_ite]

theorem pairing_symm (p q : BinaryLabel W) : labelPairing p q = labelPairing q p := by
  simp only [labelPairing_apply]
  rw [dotProduct_comm p.1 q.2, dotProduct_comm p.2 q.1, add_comm]

@[simp] theorem pairing_self (p : BinaryLabel W) : labelPairing p p = 0 := by
  simp only [labelPairing_apply]
  rw [dotProduct_comm p.2 p.1, CharTwo.add_self_eq_zero]

theorem pairing_refl : (labelPairing (W:=W)).IsRefl := by
  intro p q h
  rwa [pairing_symm]

theorem pairing_nondegenerate : (labelPairing (W:=W)).Nondegenerate := by
  have hl : (labelPairing (W:=W)).SeparatingLeft := by
    intro p hp
    apply Prod.ext
    · funext w
      simpa only [pairing_z_right] using hp (zLabel w)
    · funext w
      simpa only [pairing_x_right] using hp (xLabel w)
  exact ⟨hl, fun p hp => hl p (fun q => (pairing_symm p q).trans (hp q))⟩

def transvectionLinear (v : BinaryLabel W) : BinaryLabel W →ₗ[ZMod 2] BinaryLabel W where
  toFun p := p + labelPairing p v • v
  map_add' p q := by
    simp only [map_add, LinearMap.add_apply, add_smul]
    abel
  map_smul' c p := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_add, smul_smul, RingHom.id_apply]

@[simp] theorem transvection_apply (v p : BinaryLabel W) :
    transvectionLinear v p = p + labelPairing p v • v := rfl

theorem transvection_involutive (v : BinaryLabel W) :
    Function.Involutive (transvectionLinear v) := by
  intro p
  simp only [transvection_apply, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, pairing_self, mul_zero, add_zero, zero_smul]
  rw [add_assoc, ← add_smul, CharTwo.add_self_eq_zero, zero_smul, add_zero]

def transvection (v : BinaryLabel W) : BinaryLabel W ≃ₗ[ZMod 2] BinaryLabel W :=
  { transvectionLinear v with
    invFun := transvectionLinear v
    left_inv := transvection_involutive v
    right_inv := transvection_involutive v }

theorem transvection_pairing (v p q : BinaryLabel W) :
    labelPairing (transvection v p) (transvection v q) = labelPairing p q := by
  change labelPairing (p + labelPairing p v • v) (q + labelPairing q v • v) = _
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, pairing_self, mul_zero, add_zero]
  rw [pairing_symm v q]
  ring_nf
  simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]

@[simp] theorem transvection_z_fst (q : W) (p : BinaryLabel W) (w : W) :
    (transvection (zLabel q) p).1 w = p.1 w := by
  change p.1 w + labelPairing p (zLabel q) * (zLabel q).1 w = _
  rw [pairing_z_right]
  simp [zLabel]

@[simp] theorem transvection_z_snd (q : W) (p : BinaryLabel W) (w : W) :
    (transvection (zLabel q) p).2 w = p.2 w + if w=q then p.1 q else 0 := by
  change p.2 w + labelPairing p (zLabel q) * (zLabel q).2 w = _
  rw [pairing_z_right]
  by_cases h : w=q <;> simp [zLabel, Pi.single_apply, h]

@[simp] theorem transvection_x_fst (q : W) (p : BinaryLabel W) (w : W) :
    (transvection (xLabel q) p).1 w = p.1 w + if w=q then p.2 q else 0 := by
  change p.1 w + labelPairing p (xLabel q) * (xLabel q).1 w = _
  rw [pairing_x_right]
  by_cases h : w=q <;> simp [xLabel, Pi.single_apply, h]

@[simp] theorem transvection_x_snd (q : W) (p : BinaryLabel W) (w : W) :
    (transvection (xLabel q) p).2 w = p.2 w := by
  change p.2 w + labelPairing p (xLabel q) * (xLabel q).2 w = _
  rw [pairing_x_right]
  simp [xLabel]

@[simp] theorem transvection_zx_fst (c t : W) (p : BinaryLabel W) (w : W) :
    (transvection (zLabel c + xLabel t) p).1 w =
      p.1 w + if w=t then p.1 c + p.2 t else 0 := by
  change p.1 w + labelPairing p (zLabel c + xLabel t) * (zLabel c + xLabel t).1 w = _
  rw [LinearMap.BilinForm.add_right, pairing_z_right, pairing_x_right]
  by_cases h : w=t <;> simp [xLabel, zLabel, Pi.single_apply, h]

@[simp] theorem transvection_zx_snd (c t : W) (p : BinaryLabel W) (w : W) :
    (transvection (zLabel c + xLabel t) p).2 w =
      p.2 w + if w=c then p.1 c + p.2 t else 0 := by
  change p.2 w + labelPairing p (zLabel c + xLabel t) * (zLabel c + xLabel t).2 w = _
  rw [LinearMap.BilinForm.add_right, pairing_z_right, pairing_x_right]
  by_cases h : w=c <;> simp [xLabel, zLabel, Pi.single_apply, h]

/-- Full X/Z action of one literal native gate, constructed as a linear
equivalence; no abstract symplectic transport is assumed. -/
def gateBinary (g : CliffordGate W) : BinaryLabel W ≃ₗ[ZMod 2] BinaryLabel W :=
  match g with
  | .single .h q => ((transvection (zLabel q)).trans (transvection (xLabel q))).trans
      (transvection (zLabel q))
  | .single .s q | .single .sdg q => transvection (zLabel q)
  | .single .x _ | .single .z _ => LinearEquiv.refl _ _
  | .cx c t _ => ((transvection (zLabel c)).trans (transvection (xLabel t))).trans
      (transvection (zLabel c + xLabel t))

theorem gateBinary_pairing (g : CliffordGate W) (p q : BinaryLabel W) :
    labelPairing (gateBinary g p) (gateBinary g q) = labelPairing p q := by
  cases g with
  | single g w =>
    cases g <;> simp only [gateBinary, LinearEquiv.trans_apply,
      LinearEquiv.refl_apply, transvection_pairing]
  | cx c t h =>
    simp only [gateBinary, LinearEquiv.trans_apply, transvection_pairing]

def gateBinaryFormula : CliffordGate W → BinaryLabel W → BinaryLabel W
  | .single .h q, p =>
      (fun w => if w=q then p.2 q else p.1 w,
       fun w => if w=q then p.1 q else p.2 w)
  | .single .s q, p | .single .sdg q, p =>
      (p.1, fun w => if w=q then p.2 q + p.1 q else p.2 w)
  | .single .x _, p | .single .z _, p => p
  | .cx c t _, p =>
      (fun w => if w=t then p.1 t + p.1 c else p.1 w,
       fun w => if w=c then p.2 c + p.2 t else p.2 w)

theorem gateBinary_formula (g : CliffordGate W) (p : BinaryLabel W) :
    gateBinary g p = gateBinaryFormula g p := by
  cases g with
  | single g q =>
    cases g <;> apply Prod.ext <;> funext w <;> by_cases hw : w=q <;>
      simp [gateBinary, gateBinaryFormula, LinearEquiv.trans_apply, hw] <;> ring_nf <;>
      simp only [show (2 : ZMod 2) = 0 by decide, show (3 : ZMod 2) = 1 by decide,
        mul_zero, mul_one, add_zero, zero_add]
  | cx c t hct =>
    apply Prod.ext <;> funext w <;> by_cases hc : w=c <;> by_cases ht : w=t <;>
      simp [gateBinary, gateBinaryFormula, LinearEquiv.trans_apply,
        hc, ht, hct, Ne.symm hct] <;> ring_nf <;>
      simp only [show (2 : ZMod 2) = 0 by decide, show (3 : ZMod 2) = 1 by decide,
        mul_zero, mul_one, add_zero, zero_add]

theorem gateBinary_actual (g : CliffordGate W) (p : Pauli W) :
    gateBinary g p.binary = (g.updatePauli p).binary := by
  rw [gateBinary_formula, g.updatePauli_eq_updateBits]
  cases g with
  | single g q =>
    cases g <;> apply Prod.ext <;> funext w <;> by_cases hw : w=q <;>
      simp [gateBinaryFormula, CliffordGate.updateBits, SingleClifford.update,
        Pauli.binary, bitValue_xor, hw]
  | cx c t hct =>
    apply Prod.ext <;> funext w <;> by_cases hc : w=c <;> by_cases ht : w=t <;>
      simp [gateBinaryFormula, CliffordGate.updateBits, Pauli.binary,
        bitValue_xor, hc, ht, hct, Ne.symm hct]

def wordBinary : List (CliffordGate W) → BinaryLabel W ≃ₗ[ZMod 2] BinaryLabel W
  | [] => LinearEquiv.refl _ _
  | g::gs => (gateBinary g).trans (wordBinary gs)

theorem wordBinary_actual (word : List (CliffordGate W)) (p : Pauli W) :
    wordBinary word p.binary = (pauliAfter word p).binary := by
  induction word generalizing p with
  | nil => rfl
  | cons g gs ih =>
    change wordBinary gs (gateBinary g p.binary) = _
    rw [gateBinary_actual, ih]
    rfl

theorem wordBinary_pairing (word : List (CliffordGate W)) (p q : BinaryLabel W) :
    labelPairing (wordBinary word p) (wordBinary word q) = labelPairing p q := by
  induction word generalizing p q with
  | nil => rfl
  | cons g gs ih =>
    change labelPairing (wordBinary gs (gateBinary g p)) (wordBinary gs (gateBinary g q)) = _
    rw [ih, gateBinary_pairing]

end SixBirdsBH.Decoding.PartialCut

#print axioms SixBirdsBH.Decoding.PartialCut.pairing_nondegenerate
#print axioms SixBirdsBH.Decoding.PartialCut.gateBinary_actual
#print axioms SixBirdsBH.Decoding.PartialCut.wordBinary_actual
#print axioms SixBirdsBH.Decoding.PartialCut.wordBinary_pairing
