import SixBirdsBH.Prediction.EntropyGrid
import SixBirdsBH.Information.ClockRegularization

noncomputable section
namespace SixBirdsBH.Prediction
open SixBirdsBH.Evaporation SixBirdsBH.Information

def hawkingEntropy {n : ℕ} (s : EntropyGrid n) : EntropyGrid n := ⟨min (s.val+1) n,by omega⟩

def islandEntropy (n m : ℕ) (t : EvaporationClock n) : EntropyGrid n :=
  ⟨min n (min (t.val+1) (n-(t.val+1)+m)),by omega⟩

def hawkingNext {n : ℕ} (y : GridState n) : GridState n :=
  if y.1=terminalClock n then y else (nextClock y.1,hawkingEntropy y.2)

def islandNext {n : ℕ} (m : ℕ) (y : GridState n) : GridState n :=
  if y.1=terminalClock n then y else (nextClock y.1,islandEntropy n m y.1)

def remnantNext {n : ℕ} (r : ℕ) (y : GridState n) : GridState n :=
  if y.1=terminalClock n then y else
    (nextClock y.1,if y.1.val<n-r then hawkingEntropy y.2 else y.2)

def hawkingKernel {n : ℕ} (y : GridState n) : FiniteLaw (GridState n) := FiniteLaw.point (hawkingNext y)
def islandKernel {n : ℕ} (m : ℕ) (y : GridState n) : FiniteLaw (GridState n) := FiniteLaw.point (islandNext m y)
def remnantKernel {n : ℕ} (r : ℕ) (y : GridState n) : FiniteLaw (GridState n) := FiniteLaw.point (remnantNext r y)

def regularizedHawkingKernel {n : ℕ} (η : ℝ) (hη : 0<η) (hη1 : η<1)
    (y : GridState n) : FiniteLaw (GridState n) :=
  if y.1=terminalClock n then FiniteLaw.point y else
    clockRegularized (nextClock y.1) (hawkingEntropy y.2) η hη hη1

@[simp] theorem hawking_terminal (n : ℕ) (s : EntropyGrid n) :
    hawkingKernel (terminalClock n,s)=FiniteLaw.point (terminalClock n,s) := by simp [hawkingKernel,hawkingNext]

@[simp] theorem island_terminal (n m : ℕ) (s : EntropyGrid n) :
    islandKernel m (terminalClock n,s)=FiniteLaw.point (terminalClock n,s) := by simp [islandKernel,islandNext]

@[simp] theorem remnant_terminal (n r : ℕ) (s : EntropyGrid n) :
    remnantKernel r (terminalClock n,s)=FiniteLaw.point (terminalClock n,s) := by simp [remnantKernel,remnantNext]

@[simp] theorem regularizedHawking_terminal (n : ℕ) (η : ℝ) (hη : 0<η) (hη1 : η<1) (s : EntropyGrid n) :
    regularizedHawkingKernel η hη hη1 (terminalClock n,s)=FiniteLaw.point (terminalClock n,s) := by
  simp [regularizedHawkingKernel]

theorem island_emission_value {n m : ℕ} (t : EvaporationClock n) (ht : t.val<n) :
    (islandEntropy n m t).val=min (t.val+1) (n-(t.val+1)+m) := by
  exact Nat.min_eq_right (by omega)

theorem remnant_before_cut {n : ℕ} (r : ℕ) (y : GridState n) (ht : y.1.val<n-r) :
    remnantKernel r y=hawkingKernel y := by simp [remnantKernel,hawkingKernel,remnantNext,hawkingNext,ht]

theorem regularizedHawking_emission {n : ℕ} (η : ℝ) (hη : 0<η) (hη1 : η<1)
    (y : GridState n) (ht : y.1≠terminalClock n) :
    regularizedHawkingKernel η hη hη1 y=
      clockRegularized (nextClock y.1) (hawkingEntropy y.2) η hη hη1 := by
  simp [regularizedHawkingKernel,ht]

end SixBirdsBH.Prediction
