import SixBirdsBH.Closure.Smoothness.FourDHistoryReadouts
import SixBirdsQGGR.Foundation.BasisEncoding

/-! The finite part of the protected transfer at the raw and replay cuts.
The selected phase rows exchange P and M, with the same orientation of both
canonical entries. The old material rows are retained in the replay arm.
A and its flag stay on the holder. A separate continuum comparison controls
the manufacture of the input and the detached export. -/
noncomputable section
set_option synthInstance.maxSize 512
open scoped Matrix Kronecker
namespace SixBirdsBH.Closure.Smoothness.ProtectedSlots
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling FourDReadouts

/-- The extra slot is D. The remaining slots form F. The two rows of
the holder are A and flagA. Other records are carried with the reference. -/
abbrev Holder := Qubit × Qubit
abbrev Word (F : Type) := Option F → Qubit
abbrev Rails (F : Type) (n : ℕ) := Option F → Qubit → Fin (n+2)
abbrev Input (F : Type) (n : ℕ) := Holder × Word F × Rails F n
abbrev Cut (F : Type) (n : ℕ) := Holder × Rails F n × Rails F n

variable {F : Type} {n : ℕ}

def occupy (x : Word F) : Rails F n :=
  fun i r => if r = x i then 1 else 0

theorem single_excitation (x : Word F) (i : Option F) :
    ∑ r : Qubit, ((occupy (n:=n) x i r).val) = 1 := by
  simp [occupy, apply_ite Fin.val]

theorem occupy_injective : Function.Injective (occupy (F:=F) (n:=n)) := by
  intro x y he
  funext i
  have h := congrFun (congrFun he i) (x i)
  by_contra hn
  simp [occupy, hn] at h

def raw (x : Input F n) : Cut F n := (x.1, occupy x.2.1, x.2.2)
def held (x : Input F n) : Cut F n := (x.1, x.2.2, occupy x.2.1)
def exchange : Cut F n ≃ Cut F n :=
  Equiv.prodCongr (Equiv.refl Holder) (Equiv.prodComm _ _)

theorem exchange_raw (x : Input F n) : exchange (raw x) = held x := rfl

theorem raw_injective : Function.Injective (raw (F:=F) (n:=n)) := by
  rintro ⟨a,x,m⟩ ⟨b,y,l⟩ h
  simp only [raw, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext (occupy_injective h.2.1) h.2.2)

variable [Fintype F] [DecidableEq F]

/-- Load, transfer and retained replay as actual matrices on each
finite occupation block. There is no input isometry field. -/
def path (F : Type) [Fintype F] [DecidableEq F] (n : ℕ) :
    CMatrix (Cut F n) (Input F n) :=
  basisEncoding exchange * basisEncoding raw

theorem path_entry (i : Cut F n) (x : Input F n) :
    path F n i x = if i = held x then 1 else 0 := by
  rw [path, mul_basisEncoding]
  rfl

theorem path_isometry : (path F n)ᴴ * path F n = 1 := by
  have he : path F n = basisEncoding held := by
    ext i x
    exact path_entry i x
  rw [he]
  exact basisEncoding_isometry _ (exchange.injective.comp raw_injective)

theorem preserved_labels (x : Input F n) (i : Option F) :
    (held x).1 = x.1 ∧ (held x).2.1 = x.2.2 ∧
    (held x).2.2 i (x.2.1 i) = 1 ∧
    ∀ r, r ≠ x.2.1 i → (held x).2.2 i r = 0 := by
  simp [held, occupy]

variable {R : Type} [Fintype R] [DecidableEq R]

def transfer (R F : Type) [Fintype R] [DecidableEq R] [Fintype F] [DecidableEq F] (n : ℕ) :=
  (1 : CMatrix R R) ⊗ₖ path F n

/-- All records and both original references can be included in R.
The cut convention follows the common complement evolution. The identity
is on every complex block, including coherences between distinct words. -/
theorem retrieve (ρ σ E : CMatrix (R × Input F n) (R × Input F n)) :
    let W := transfer R F n
    Wᴴ * W = 1 ∧ Wᴴ * (W * ρ * Wᴴ) * W = ρ ∧
    traceNorm (W * (ρ - σ) * Wᴴ) = traceNorm (ρ - σ) ∧
    partialTraceProtected (W * ρ * Wᴴ) = partialTraceProtected ρ ∧
    Matrix.trace ((W * E * Wᴴ) * (W * ρ * Wᴴ)) = Matrix.trace (E * ρ) :=
  fourD_protected_isometric_retrieval_with_refs _ path_isometry ρ σ E

/-- No dimension restriction on the space of complementary probes or
the set of visible records. For each probe use the common pullback of that
probe on both sides. Retaining those coefficients tests the joint state. -/
theorem protected_records {Probe Observer Record : Type*}
    (c : Observer ≃ Probe)
    (ρ : Probe → Record → CMatrix (R × Input F n) (R × Input F n))
    (E : Record → CMatrix (R × Input F n) (R × Input F n))
    (b : Probe) (j : Record) :
    let W := transfer R F n
    let out := fun a k => W * ρ (c a) k * Wᴴ
    Wᴴ * out (c.symm b) j * W = ρ b j ∧
    Matrix.trace ((W * E j * Wᴴ) * out (c.symm b) j) = Matrix.trace (E j * ρ b j) := by
  dsimp only
  rw [c.apply_symm_apply]
  have h := retrieve (ρ b j) (ρ b j) (E j)
  exact ⟨h.2.1,h.2.2.2.2⟩

#print axioms single_excitation
#print axioms path_entry
#print axioms path_isometry
#print axioms preserved_labels
#print axioms retrieve
#print axioms protected_records
end SixBirdsBH.Closure.Smoothness.ProtectedSlots
