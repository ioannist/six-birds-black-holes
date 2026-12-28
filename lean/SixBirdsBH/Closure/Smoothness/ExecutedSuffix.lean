import SixBirdsBH.Closure.Smoothness.AppendedHandler
import SixBirdsBH.Closure.Smoothness.SelectedFullContacts
import SixBirdsBH.Closure.Smoothness.OccupiedGateInputs
import SixBirdsBH.Recovery.PhysicalChannels

/-! Prepend a physical channel to the full subsequent instrument.
At every cut the hidden labels remain through all later actions. -/
noncomputable section
open scoped Matrix Kronecker Matrix.Norms.L2Operator
namespace SixBirdsBH.Closure.Smoothness.Executed
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Instruments
open CompleteSuffix CalibratedCommands JointWordErrors NormalRecordPrices ReadoutReplacements
  CalibratedPulses CompletedFlaggedBell GroupedBellRecords WholeRadiationChart
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1700000

variable {I J R G C O K L : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G] [Fintype C]
    [Fintype O] [DecidableEq O] [Fintype K] [Fintype L]

def prepend (E : KrausFamily I J L) (M : Instrument J O C K) :
    Instrument I O C (L × K) where
  op c i := M.op c i.2 * E.op i.1
  complete := by
    simp only [Fintype.sum_prod_type,Matrix.conjTranspose_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ l, (E.op l)ᴴ * (∑ c, ∑ k, (M.op c k)ᴴ * M.op c k) * E.op l := by
        simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = 1 := by rw [M.complete]; simpa only [Matrix.mul_one] using E.complete

omit [DecidableEq O] in
theorem run_prepend (E : KrausFamily I J L) (M : Instrument J O C K) (σ : Density I) :
    deliver (prepend E M) σ.matrix = deliver M (E.apply σ).matrix := by
  funext c
  simp only [deliver,prepend,Instrument.branch,KrausFamily.apply,krausMap,Fintype.sum_prod_type,
    Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
  exact Finset.sum_comm

def via (A : Frame I J) (M : Instrument J O C K) : Instrument I O C K where
  op c k := M.op c k * A.V
  complete := by
    have hh : A.Vᴴ * A.V = 1 := A.iso
    calc
      _ = A.Vᴴ * (∑ c, ∑ k, (M.op c k)ᴴ * M.op c k) * A.V := by
        simp only [Matrix.conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
      _ = 1 := by rw [M.complete,Matrix.mul_one,hh]

omit [DecidableEq O] in
theorem run_via (A : Frame I J) (M : Instrument J O C K) (X : CMatrix I I) :
    deliver (via A M) X = deliver M (A.V * X * A.Vᴴ) := by
  funext c
  simp only [deliver,via,Instrument.branch,krausMap,Matrix.conjTranspose_mul,Matrix.mul_assoc]

def newBit (I : Type) [Fintype I] [DecidableEq I] (v : Qubit) : Frame I (I × Qubit) :=
  ⟨basisEncoding (fun i => (i,v)),basisEncoding_isometry _ (fun _ _ h => congrArg Prod.fst h)⟩

def weight (p : Accuracy) : Qubit → ℝ := ![1-CalibratedPulses.flip p.b,CalibratedPulses.flip p.b]

theorem normalized (p : Accuracy) (i : Qubit) :
    star (Real.sqrt (weight p i) : ℂ) * (Real.sqrt (weight p i) : ℂ) = (weight p i : ℂ) := by
  obtain ⟨hp,hu,_⟩ := CalibratedPulses.thermal p.pos p.cap
  have hh : 0 ≤ weight p i := by
    fin_cases i <;> simp [weight] <;> linarith
  simp [← sq,← Complex.ofReal_pow,Real.sq_sqrt hh]

def prepare (I : Type) [Fintype I] [DecidableEq I] (p : Accuracy) :
    KrausFamily I (I × Qubit) Qubit where
  op i := (Real.sqrt (weight p i) : ℂ) • (newBit I i).V
  complete := by
    have h (i : Qubit) : (newBit I i).Vᴴ * (newBit I i).V = 1 := (newBit I i).iso
    simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      h,Fin.sum_univ_two,← add_smul]
    rw [mul_comm _ (star _),normalized,mul_comm _ (star _),normalized]
    simp [weight]

theorem prepared (p : Accuracy) (ρ : Density I) :
    ((prepare I p).apply ρ).matrix =
    mix (CalibratedPulses.flip p.b) (ρ.tensor (basisState (0:Qubit)))
      (ρ.tensor (basisState (1:Qubit))) := by
  rw [← OccupiedGateInputs.faithful_bit]
  have h (i : Qubit) : ((prepare I p).op i) * ρ.matrix * ((prepare I p).op i)ᴴ =
      (weight p i : ℂ) • ((newBit I i).V * ρ.matrix * (newBit I i).Vᴴ) := by
    simp only [prepare,Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    rw [normalized]
  have b (v : Qubit) (i j : I) (s t : Qubit) :
      ((newBit I v).V * ρ.matrix * (newBit I v).Vᴴ) (i,s) (j,t) =
        if s = v ∧ t = v then ρ.matrix i j else 0 := by
    by_cases hs : s = v <;> by_cases ht : t = v <;>
      simp [Matrix.mul_apply,Matrix.conjTranspose_apply,newBit,basisEncoding,ite_mul,mul_ite,
        hs,ht]
  change krausMap (prepare I p).op ρ.matrix = _
  unfold krausMap
  simp_rw [h]
  ext ⟨i,s⟩ ⟨j,t⟩
  fin_cases s <;> fin_cases t <;>
    simp [Fin.sum_univ_two,b,weight,PhysicalProcessor.thermalBit,mul_comm]

#print axioms run_prepend
#print axioms run_via
#print axioms normalized
#print axioms prepare
#print axioms prepared

end SixBirdsBH.Closure.Smoothness.Executed
