import SixBirdsBH.Limits.Hiddenness.NativeRows
import SixBirdsBH.Limits.NativeCliffordFixed
import SixBirdsBH.Prediction.EntropyAmbiguity.Source.Words

/-! Actual original n=3,m=1,k=1 preparations, not an entropy-path source.
The four retained histories have eight initial native letters and empty typed
hole suffixes. Padding is proved to be matrix identity. No compiler receipt
or claim about the unconditioned iid source is made in this source-only leaf.
-/
noncomputable section
open scoped BigOperators Matrix Kronecker ComplexOrder
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace SixBirdsBH.Replica.Wedge
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Decoding SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsBH.Limits.NativeWordSource SixBirdsBH.Limits.NativeCliffordFixed
open SixBirdsBH.Limits.NativeMomentNorms SixBirdsBH.Limits.NativeSaturationTime
open SixBirdsBH.Limits.Hiddenness

abbrev D := Fin 1
abbrev F := Fin 1
abbrev Z := Fin 1
abbrev W := ClassicalWires D F Z

def hWire : W := .inl 0
def aWire : W := .inr (.inl 0)
def bWire : W := .inr (.inr 0)

theorem wire_cases (w : W) : w = hWire ∨ w = aWire ∨ w = bWire := by
  rcases w with d | (f | z)
  · fin_cases d; exact Or.inl rfl
  · fin_cases f; exact Or.inr (Or.inl rfl)
  · fin_cases z; exact Or.inr (Or.inr rfl)

/-- Emission chart; the physical H,A,B naming chart is different. -/
def order : W ≃ Fin 3 where
  toFun w := match w with
    | .inl _ => 2 | .inr (.inl _) => 0 | .inr (.inr _) => 1
  invFun q := if q = 0 then aWire else if q = 1 then bWire else hWire
  left_inv w := by rcases wire_cases w with rfl | rfl | rfl <;> decide
  right_inv q := by fin_cases q <;> decide

@[simp] theorem order_hWire : order hWire = 2 := rfl
@[simp] theorem order_aWire : order aWire = 0 := rfl
@[simp] theorem order_bWire : order bWire = 1 := rfl

def zeroDepth : Fin 2 → ℕ := fun _ => 0

/-- Literal chronological Clifford preparations on the original named wires. -/
def coreWord : Fin 4 → List (CliffordGate W)
  | 0 => []
  | 1 => [.single .h hWire, .cx hWire aWire (by decide), .cx hWire bWire (by decide)]
  | 2 => [.single .h aWire, .cx aWire bWire (by decide)]
  | _ => [.single .h bWire, .cx bWire hWire (by decide)]

def coreMatrix (v : Fin 4) : CMatrix (Basis W) (Basis W) :=
  cliffordCircuitMatrix (coreWord v)

/-- Identity padding uses only the original native alphabet, without an I letter. -/
def padding : Fin 4 → List (NativeLetter W)
  | 0 => List.replicate 8 (.single .t hWire)
  | 1 => [.single .t hWire, .single .t hWire,
      .single .s hWire, .single .s hWire, .single .s hWire]
  | _ => List.replicate 6 (.single .h hWire)

/-- The four explicit eight-letter words; vector indices are execution order. -/
def prepWord : Fin 4 → NativeWord W 8
  | 0 => ![.single .t hWire, .single .t hWire, .single .t hWire, .single .t hWire,
      .single .t hWire, .single .t hWire, .single .t hWire, .single .t hWire]
  | 1 => ![.single .h hWire, .cx ⟨(hWire,aWire),by decide⟩,
      .cx ⟨(hWire,bWire),by decide⟩, .single .t hWire, .single .t hWire,
      .single .s hWire, .single .s hWire, .single .s hWire]
  | 2 => ![.single .h aWire, .cx ⟨(aWire,bWire),by decide⟩,
      .single .h hWire, .single .h hWire, .single .h hWire,
      .single .h hWire, .single .h hWire, .single .h hWire]
  | _ => ![.single .h bWire, .cx ⟨(bWire,hWire),by decide⟩,
      .single .h hWire, .single .h hWire, .single .h hWire,
      .single .h hWire, .single .h hWire, .single .h hWire]

theorem prepWord_list (v : Fin 4) :
    List.ofFn (prepWord v) = nativeCliffordWord (coreWord v) ++ padding v := by
  fin_cases v <;>
    norm_num [prepWord, coreWord, padding, List.ofFn_succ,
      nativeCliffordWord, nativeCliffordGateWord, nativeSingleCliffordWord,
      List.replicate_succ, List.replicate_zero]

theorem padding_matrix (v : Fin 4) : nativeListMatrix (padding v) = 1 := by
  have ht : nativeListMatrix (List.replicate 8 (NativeLetter.single .t hWire)) = 1 := by
    rw [native_replicate_matrix]
    change (singleLift hWire OneGate.t.matrix)^8 = 1
    rw [← map_pow, native_t_eight, map_one]
  have hh : nativeListMatrix (List.replicate 6 (NativeLetter.single .h hWire)) = 1 := by
    rw [native_replicate_matrix]
    change (singleLift hWire OneGate.h.matrix)^6 = 1
    rw [← map_pow]
    have he : (OneGate.h.matrix)^6 = 1 := by
      calc
        _ = ((OneGate.h.matrix)^2)^3 := by rw [← pow_mul]
        _ = 1 := by rw [native_h_square, one_pow]
    rw [he, map_one]
  have hs : nativeListMatrix
      ([.single .t hWire, .single .t hWire,
        .single .s hWire, .single .s hWire, .single .s hWire] : List (NativeLetter W)) = 1 := by
    have hlist : ([.single .t hWire, .single .t hWire,
        .single .s hWire, .single .s hWire, .single .s hWire] : List (NativeLetter W)) =
        List.replicate 2 (.single .t hWire) ++ List.replicate 3 (.single .s hWire) := rfl
    rw [hlist]
    rw [native_list_append, native_replicate_matrix, native_replicate_matrix]
    change (singleLift hWire OneGate.s.matrix)^3 * (singleLift hWire OneGate.t.matrix)^2 = 1
    rw [← map_pow, ← map_pow, native_t_square, ← map_mul]
    have he : (OneGate.s.matrix)^3 * OneGate.s.matrix = 1 := by
      simpa only [pow_succ] using native_s_four
    rw [he, map_one]
  fin_cases v
  · exact ht
  · exact hs
  · exact hh
  · exact hh

theorem prepWord_matrix (v : Fin 4) : nativeWordMatrix (prepWord v) = coreMatrix v := by
  unfold nativeWordMatrix
  rw [prepWord_list, native_list_append, padding_matrix,
    native_clifford_word_matrix, Matrix.one_mul]
  rfl

def history (v : Fin 4) : NativeHistory order 8 zeroDepth :=
  (prepWord v, fun _ i => Fin.elim0 i)

theorem history_suffix_empty (v : Fin 4) (c : Fin 2) :
    (nativeSampledSchedule order (history v)).suffix c = [] := by
  simp [nativeSampledSchedule, history, zeroDepth]

theorem history_tail_empty (v : Fin 4) (t : ℕ) :
    (nativeSampledSchedule order (history v)).suffixPrefixWord t = [] := by
  simp [NativeSchedule.suffixPrefixWord, NativeSchedule.fullSuffixBlock,
    history_suffix_empty]

/-- Both observations retain exactly the same actual prefix matrix. -/
theorem history_positive_prefix (v : Fin 4) (t : ℕ) (ht : t ≠ 0) :
    (nativeSampledSchedule order (history v)).prefixMatrix t = coreMatrix v := by
  simp only [NativeSchedule.prefixMatrix, NativeSchedule.prefixWord, if_neg ht,
    history_tail_empty, List.append_nil]
  change nativeWordMatrix (prepWord v) = _
  exact prepWord_matrix v

def initial (flags : NativeRows.ClassicalCatalog D F) :
    Density (Basis W × Basis (Fin 0)) :=
  classicalScheduleInitial (Z := Z) flags.1 flags.2

theorem initial_physical (flags : NativeRows.ClassicalCatalog D F) :
    (initial flags).marginalRight = classicalConditioned (Z := Z) flags.1 flags.2 := by
  exact density_tensor_marginal _ _

def nativeState (v : Fin 4) (flags : NativeRows.ClassicalCatalog D F) (t : ℕ) :
    Density (Basis W) :=
  nativePrefixDensity order (history v) t (initial flags).marginalRight

theorem nativeState_return (v : Fin 4) (flags : NativeRows.ClassicalCatalog D F)
    (t : ℕ) (ht : t ≠ 0) :
    nativeState v flags t =
      (classicalConditioned (Z := Z) flags.1 flags.2).encode
        (coreMatrix v) (cliffordCircuit_isClifford (coreWord v)).1 := by
  apply density_ext
  simp only [nativeState, nativePrefixDensity, Density.encode]
  rw [history_positive_prefix v t ht, initial_physical]

theorem native_cut_return (v : Fin 4) (flags : NativeRows.ClassicalCatalog D F)
    (t : ℕ) (ht : t ≠ 0) :
    (nativeState v flags t).reindex (cutBasisEquiv (physicalCut order t)) =
      evolvedAtCut (physicalCut order t) (coreWord v)
        (classicalConditioned (Z := Z) flags.1 flags.2) := by
  rw [nativeState_return v flags t ht]
  rfl

/-- Actual original nearest-up grid; no desired entropy path occurs in this definition. -/
def readout (v : Fin 4) (clock : EvaporationClock 3)
    (flags : NativeRows.ClassicalCatalog D F) : Fin 4 :=
  NativeRows.classicalIndex 1 (by decide) order (history v) clock flags

#print axioms D
#print axioms F
#print axioms Z
#print axioms W
#print axioms hWire
#print axioms aWire
#print axioms bWire
#print axioms wire_cases
#print axioms order
#print axioms order_hWire
#print axioms order_aWire
#print axioms order_bWire
#print axioms zeroDepth
#print axioms coreWord
#print axioms coreMatrix
#print axioms padding
#print axioms prepWord
#print axioms prepWord_list
#print axioms padding_matrix
#print axioms prepWord_matrix
#print axioms history
#print axioms history_suffix_empty
#print axioms history_tail_empty
#print axioms history_positive_prefix
#print axioms initial
#print axioms initial_physical
#print axioms nativeState
#print axioms nativeState_return
#print axioms native_cut_return
#print axioms readout

end SixBirdsBH.Replica.Wedge
