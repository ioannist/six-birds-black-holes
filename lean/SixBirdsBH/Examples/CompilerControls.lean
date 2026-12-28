import SixBirdsBH.Prediction.ScheduleCatalogs
import SixBirdsBH.Examples.CliffordRecognition
import SixBirdsBH.Examples.MarkovControls

noncomputable section
open scoped BigOperators Matrix Kronecker ENNReal

namespace SixBirdsBH.Examples
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction SixBirdsBH.Information

def boolOrder : Bool ≃ Fin 2 := finTwoEquiv.symm

def bellSchedule : LegalSchedule boolOrder where
  word t := if h : t.val=0 then
    [.single .h ⟨false,by simp [boolOrder,finTwoEquiv,h]⟩,
     .cx ⟨false,by simp [boolOrder,finTwoEquiv,h]⟩
       ⟨true,by simp [boolOrder,finTwoEquiv,h]⟩
         (by intro he; have hh : false=true := congrArg Subtype.val he; cases hh)] else []

theorem bellSchedule_compiled_one : bellSchedule.compiled 1 = bellWord := by
  simp [LegalSchedule.compiled,LegalSchedule.compiledStep,bellSchedule,bellWord,CliffordGate.map]

theorem bellSchedule_compiled_two : bellSchedule.compiled 2 = bellWord := by
  simp [LegalSchedule.compiled,LegalSchedule.compiledStep,bellSchedule,bellWord,CliffordGate.map]

def bellScheduleInitial : Density (Basis Bool × Basis (Fin 0)) :=
  (basisState (zeroWord Bool)).tensor (basisState (zeroWord (Fin 0)))

def bellScheduleEntropy : ℕ → ℝ := bellSchedule.entropy bellScheduleInitial

def boolRadiationQubit : Basis (Radiation boolOrder 1) ≃ Qubit where
  toFun a := a ⟨false,by decide⟩
  invFun q := fun _ => q
  left_inv a := by
    funext r
    have h : r.val=false := by
      rcases r with ⟨r,hr⟩
      cases r
      · rfl
      · norm_num [boolOrder,finTwoEquiv] at hr
    exact congrArg a (Subtype.ext h.symm)
  right_inv _ := rfl

def boolHoleQubit : Basis (Hole boolOrder 1) ≃ Qubit where
  toFun a := a ⟨true,by decide⟩
  invFun q := fun _ => q
  left_inv a := by
    funext r
    have h : r.val=true := by
      rcases r with ⟨r,hr⟩
      cases r
      · norm_num [boolOrder,finTwoEquiv] at hr
      · rfl
    exact congrArg a (Subtype.ext h.symm)
  right_inv _ := rfl

theorem bool_one_cut : (cutBasisEquiv (physicalCut boolOrder 1)).trans
    (Equiv.prodCongr boolRadiationQubit boolHoleQubit) = twoBasisEquiv := by
  apply Equiv.ext
  intro a
  rfl

theorem bellSchedule_one_entropy : bellScheduleEntropy 1 = 1 := by
  unfold bellScheduleEntropy
  rw [LegalSchedule.entropy_of_le _ _ _ (by omega),bellScheduleInitial,
    LegalSchedule.product_radiation_marginal]
  have hm : bellSchedule.cumulative 1 = cliffordCircuitMatrix bellWord := by
    rw [← LegalSchedule.compiled_matrix,bellSchedule_compiled_one]
  let ρ := (basisState (zeroWord Bool)).encode (bellSchedule.cumulative 1)
    (bellSchedule.cumulative_isClifford 1).1
  have hcut := density_marginal_reindex_prod
    (ρ.reindex (cutBasisEquiv (physicalCut boolOrder 1))) boolRadiationQubit boolHoleQubit
  rw [density_reindex_trans,bool_one_cut] at hcut
  have hρ : ρ.reindex twoBasisEquiv = bellCircuitDensity := by
    unfold ρ
    rw [density_reindex_encode,basisState_reindex]
    apply density_ext
    change relocate twoBasisEquiv (bellSchedule.cumulative 1) * _ *
      (relocate twoBasisEquiv (bellSchedule.cumulative 1))ᴴ = _
    rw [hm]
    rfl
  have he := renyiTwoBits_reindex
    (ρ.reindex (cutBasisEquiv (physicalCut boolOrder 1))).marginalRight boolRadiationQubit
  rw [← hcut,hρ,bellCircuit_entropy_one] at he
  exact he.symm

theorem bellSchedule_zero_entropy : bellScheduleEntropy 0 = 0 :=
  bellSchedule.entropy_initial_zero _

theorem bellSchedule_terminal_entropy : bellScheduleEntropy 2 = 0 := by
  unfold bellScheduleEntropy
  rw [LegalSchedule.entropy_terminal,bellScheduleInitial,density_tensor_marginal]
  exact (basisState_hasPureKet _).entropy_zero

theorem bellSchedule_absorbing_entropy : bellScheduleEntropy 3 = 0 :=
  (bellSchedule.entropy_absorbing _ 3 (by omega)).trans bellSchedule_terminal_entropy

/-- Dropping the clock can destroy closure even for one fixed legal Clifford
schedule and the actual entropy-only lens. Clock 0 and terminal clock 2 have
equal current entropy but different next entropy. -/
def clockBlindTime : Bool → EvaporationClock 2
  | false => ⟨0,by decide⟩
  | true => ⟨2,by decide⟩

def clockBlindCurrent (b : Bool) : Bool := by
  classical
  exact decide (bellScheduleEntropy (clockBlindTime b).val = 1)
def clockBlindFuture (b : Bool) : Bool := by
  classical
  exact decide (bellScheduleEntropy (nextClock (clockBlindTime b)).val = 1)

theorem clock_blind_positive_deficit :
    0 < intrinsicDeficit fairBit clockBlindCurrent (fun b => FiniteLaw.point (clockBlindFuture b)) := by
  apply (deterministic_deficit_pos_iff_split_pair fairBit clockBlindCurrent clockBlindFuture).mpr
  refine ⟨false,true,by norm_num [fairBit],by norm_num [fairBit],?_,?_⟩
  · simp [clockBlindCurrent,clockBlindTime,bellSchedule_zero_entropy,bellSchedule_terminal_entropy]
  · simp [clockBlindFuture,clockBlindTime,nextClock,bellSchedule_one_entropy,
      bellSchedule_terminal_entropy]

end SixBirdsBH.Examples
