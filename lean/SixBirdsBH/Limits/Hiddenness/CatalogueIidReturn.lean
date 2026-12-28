import SixBirdsBH.Limits.Hiddenness.AdjacentHaarComparison
import SixBirdsBH.Limits.Hiddenness.CatalogueWindowBudget
import SixBirdsBH.Limits.Hiddenness.CriticalRates
/-! Close the catalogue and cut quantifiers on the selected iid layout. -/
noncomputable section
namespace SixBirdsBH.Limits.Hiddenness.CatalogueIidReturn
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Prediction
open SixBirdsBH.Closure.Approximate.MeckesConcentration
open NativeWordSource NativeMomentPurity NativeBinReturn NativeWindowReturn NativeRows
open HaarPurityConcentration NativeGapMomentReturn CatalogueWindowBudget AdjacentHaarComparison
open EarlyClassical (eventMass)

def mean (N ell t : ℕ) := invariantPurity ((2:ℝ)^t) ((2:ℝ)^(N-t)) ((2:ℝ)^ell)
def radius (j N ell t : ℕ) := delta j/(2*(2:ℝ)^tropicalCeiling N ell t)
def perCell (N : ℕ) := 4*(1/(N:ℝ))^N+1/(2:ℝ)^(4*N)
def width (j N m : ℕ) := Nat.clog 2 N + offset ((2:ℝ)^m) j
def gamma (k : ℝ) (N h : ℕ) := k / denominator 2 N h
def tolerance (j N : ℕ) := (1/(2:ℝ)^(4*N))*(delta j/(4*((2:ℝ)^N)^2))^(2*N)
def depthBound (k : ℝ) (j N : ℕ) :=
  ⌈(4*((N*(N+2):ℕ):ℝ)^2/gamma k N (4*N))*Real.log (1/tolerance j N)⌉₊

theorem mean_bounds {N : ℕ} (hN : 0 < N) (ell t : ℕ) (ht : t ≤ N) :
    |mean N ell t| ≤ 1 ∧ (t=0 → mean N ell t=1) := by
  let a := (2:ℝ)^t
  let b := (2:ℝ)^(N-t)
  let r := (2:ℝ)^ell
  have ha : 1 ≤ a := one_le_pow₀ (by norm_num)
  have hb : 1 ≤ b := one_le_pow₀ (by norm_num)
  have hr : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hD : 1 < a*b := by
    have e : t+(N-t)=N := by omega
    dsimp [a,b]; rw [← pow_add,e]; exact one_lt_pow₀ (by norm_num) hN.ne'
  have hab : 0 < a^2*b^2-1 := by nlinarith [sq_nonneg (a*b-1)]
  have hab2 : 0 ≤ a^2-1 := by nlinarith
  have hbb2 : 0 ≤ b^2-1 := by nlinarith
  constructor
  · change |(a*(b^2-1)+(b/r)*(a^2-1))/(a^2*b^2-1)| ≤ 1
    rw [abs_of_nonneg (by positivity), div_le_one hab]
    have hbr := div_le_self (by linarith : 0 ≤ b) hr
    nlinarith [mul_le_mul_of_nonneg_right hbr hab2,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)) (sub_nonneg.mpr hD.le)]
  · rintro rfl
    simp [mean,invariantPurity]
    dsimp [a,b] at hD
    simp only [pow_zero, one_mul] at hD
    have hn : (2^N:ℝ)^2-1 ≠ 0 := by nlinarith
    simp [hn]

theorem gamma_pos {k : ℝ} (hk : 0 < k) {N h : ℕ} (hN : 0 < N) (hh : 0 < h) :
    0 < gamma k N h := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hlog : 0 < Real.logb 2 (4*(h:ℝ)) := Real.logb_pos (by norm_num) (by linarith)
  have hp : (0:ℝ) < ⌈Real.logb 2 (4*(h:ℝ))⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr hlog
  unfold gamma denominator
  positivity

theorem gamma_order {k : ℝ} (hk : 0 < k) {N h H : ℕ} (hN : 0 < N) (hh : 0 < h) (hle : h ≤ H) :
    gamma k N H ≤ gamma k N h := by
  have hden : 0 < denominator 2 N h := by
    by_contra! hbad
    exact (not_le_of_gt (gamma_pos hk hN hh)) (div_nonpos_of_nonneg_of_nonpos hk.le hbad)
  apply div_le_div_of_nonneg_left hk.le hden
  rw [qubit_constant _ _ hh, qubit_constant _ _ (hh.trans_le hle)]
  have ha : 0 ≤ (5+(31/10:ℝ)/Real.log 2) := by positivity
  gcongr <;> norm_num

def SelectedGap (k : ℝ) : Prop := ∀ (W : Type) [Fintype W] [DecidableEq W] (n h : ℕ)
    (order : W ≃ Fin (n+2)), 0 < h → ∀ v ∈ (haarInvariant (W:=W) h)ᗮ,
      gamma k (n+2) h*‖v‖^2 ≤
        inner ℝ v (v-∑ p : Fin (n+1) × LetterIndex, (FiniteLaw.uniform _).mass p •
          kComparisonAction h (edgeGate order p.1 (localGate p.2)) v)

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

/-- The order-four transport uses the very same length as the order-4N
transport. Monotonicity of the published denominator supplies the comparison. -/
theorem critical_design {j N L : ℕ} (hj : 0 < j) (hN : 0 < N) {k : ℝ} (hk : 0 < k)
    (hL : depthBound k j N ≤ L) :
    Real.exp (-gamma k N 4*(L:ℝ)/(4*((N*(N+2):ℕ):ℝ)^2)) ≤ 1/((2:ℝ)^N)^8 := by
  let D := (2:ℝ)^N
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hD0 : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have hδ := (delta_bounds j hj).1
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hδ1 : delta j ≤ 1 := by
    unfold delta
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ))
      (show 1/(4*(j:ℝ)) ≤ 1 by apply (div_le_one (by positivity)).mpr; linarith)
    rw [Real.rpow_one] at h; linarith
  have hγ := gamma_order hk hN (by decide : 0<4) (by omega : 4≤4*N)
  have hr := design_length_error hN (gamma_pos hk hN (show 0<4*N by omega))
    (show 0 < tolerance j N by unfold tolerance; positivity) hL
  apply le_trans _ (hr.trans ?_)
  · apply Real.exp_le_exp.mpr
    gcongr
  · have hb : delta j/(4*D^2) ≤ 1/D^2 := by
      field_simp; linarith [sq_pos_of_pos hD0]
    have hi : 1/D^2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hD)
    have hpow := (pow_le_pow_left₀ (by positivity : 0 ≤ delta j/(4*D^2)) hb (2*N)).trans
      (pow_le_pow_of_le_one (by positivity) hi (by omega : 2≤2*N))
    change (1 / (2:ℝ)^(4*N)) * (delta j/(4*D^2))^(2*N) ≤ _
    have hx : (2:ℝ)^(4*N) = D^4 := by rw [Nat.mul_comm, pow_mul]
    rw [hx]
    apply (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 1/D^4)).trans_eq
    change 1/D^4*(1/D^2)^2=1/D^8
    ring_nf

theorem critical_cell {D d r q M E : ℝ} (hD : 1 ≤ D) (hd : 0 < d) (hr : 1 ≤ r)
    (hrD : r ≤ D) (hq : 0 < q) (hsize : d^2 ≤ D*r) (hm : M ≤ 12/(r^2*D^2))
    (hE : E ≤ 1/D^8) :
    M+(2*D)^2*E ≤ (16/(D*q^2))*(q/d)^2 := by
  have hD0 := lt_of_lt_of_le zero_lt_one hD
  have hr0 := lt_of_lt_of_le zero_lt_one hr
  have hr2 : r^2 ≤ D^4 := (pow_le_pow_left₀ hr0.le hrD 2).trans
    (pow_le_pow_right₀ hD (by decide : 2≤4))
  have he : (2*D)^2*E ≤ 4/(r^2*D^2) := by
    apply (mul_le_mul_of_nonneg_left hE (sq_nonneg _)).trans
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hr2) (pow_nonneg hD0.le 4)]
  have hs : d^2 ≤ D*r^2 := by nlinarith [mul_nonneg (mul_nonneg hD0.le hr0.le) (sub_nonneg.mpr hr)]
  have hh : 16/(r^2*D^2) ≤ (16/(D*q^2))*(q/d)^2 := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (mul_nonneg hD0.le (sq_nonneg q))]
  have hadd := add_le_add hm he
  apply hadd.trans
  convert hh using 1
  ring

section Catalogue
variable {D F Z : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype Z] [DecidableEq Z] [Nonempty (ClassicalWires D F Z)] {n : ℕ}
abbrev Wires (D F Z : Type) := ClassicalWires D F Z

/-- Each physical cut, on one and the same finite history, gets its own
true Haar mean and its two appropriately scaled deviation radii. -/
theorem selected_far_return (pub : MeckesMeckesCor17) (j : ℕ) (hj : 0 < j)
    (order : Wires D F Z ≃ Fin (n+2)) (L : ℕ) (depth : Fin (n+1) → ℕ)
    (k : ℝ) (hk : 0 < k) (hL : depthBound k j (n+2) ≤ L)
    (hgap : SelectedGap k) :
    eventMass (nativeHistoryLaw order L depth) (PositiveOutside j hj order (width j (n+2) (Fintype.card D))) ≤
      8*(n+2+1:ℝ)*(2/(n+2:ℝ))^(n+2)+2*(n+2+1:ℝ)/(2:ℝ)^(3*(n+2)) := by
  let N := n+2
  let m := Fintype.card D
  let W := Wires D F Z
  have hN : 0 < N := by dsimp [N]; omega
  have cardW : Fintype.card (Wires D F Z) = N := (Fintype.card_congr order).trans (Fintype.card_fin _)
  have hγ := gamma_pos hk hN (show 0<4*N by omega)
  have he : 0 ≤ perCell N := by dsimp [perCell]; positivity
  let g (p : Fin (n+1) × LetterIndex) := edgeGate order p.1 (localGate p.2)
  have hlocal (ell : ℕ) (hle : ell ≤ m) (c : EvaporationClock N)
      (hf : FarCut N ell (width j N m) c) :
      0 < radius j N ell c.val ∧ |mean N ell c.val| ≤ 1 ∧ (c.val=0 → mean N ell c.val=1) ∧
        mean N ell c.val+radius j N ell c.val ≤ purityThreshold j (tropicalCeiling N ell c.val) := by
    have ht : c.val ≤ N := by have := c.isLt; omega
    obtain ⟨hb,hz⟩ := mean_bounds hN ell c.val ht
    refine ⟨div_pos (delta_bounds j hj).1 (by positivity), hb,hz,?_⟩
    exact (far_mean_threshold hN hj ((2:ℝ)^m) c hf).trans
      (div_le_div_of_nonneg_right (add_le_add_right (delta_bounds j hj).2 1) (by positivity))
  have hraw := positive_outside_from_comparison_gap (D:=D) (F:=F) (Z:=Z) j hj order L depth
    (width j N m) N hN (perCell N) he (fun c _ => mean N 0 c.val) (fun c _ => radius j N 0 c.val)
    (fun c _ => mean N m c.val) (fun c _ => radius j N m c.val)
    (FiniteLaw.uniform _) g (fun _ => 1) (fun _ => norm_one (α:=ℂ)) (gamma k N (4*N)) hγ.le
    (by simpa [kComparisonAction,g] using hgap (Wires D F Z) n (4*N) order (by omega))
  have hdims (c : EvaporationClock N) : c.val ≤ n+2 := by have := c.isLt; change c.val < N+1 at this; dsimp [N] at this; omega
  have hC (c : EvaporationClock N) (l : ClassicalCatalog D F) := (catalogue_haar_moments (Z:=Z) pub
      (physicalCut order c.val) l.1 l.2 hN).1
  have hQ (c : EvaporationClock N) (f : F → Bool) := (catalogue_haar_moments (Z:=Z) pub
      (physicalCut order c.val) (fun _ : D => false) f hN).2
  have hh := hraw (by
    intro c l hf
    obtain ⟨hp,hm,hz,ht⟩ := hlocal 0 (Nat.zero_le _) c hf
    refine ⟨hp,hm,hz,ht,fun _ => ?_⟩
    have hb := far_cell hN hj ((2:ℝ)^m) (show (2:ℝ)^0 ≤ 2^m by simp [one_le_pow₀]) c hf hγ
      (M:=haarCenteredPurityMoment (physicalCut order c.val)
        (classicalScheduleInitial (Z:=Z) l.1 l.2).marginalRight (mean N 0 c.val) N)
      (by simpa [Basis,Qubit,radiation_card order _ (hdims c),hole_card,cardW,mean,N] using hC c l) hL
    simpa [Basis,Qubit,cardW,radius,perCell,N] using hb) (by
    intro c f hf
    obtain ⟨hp,hm,hz,ht⟩ := hlocal m le_rfl c hf
    refine ⟨hp,hm,hz,ht,fun _ => ?_⟩
    have hb := far_cell hN hj ((2:ℝ)^m) le_rfl c hf hγ
      (M:=haarCenteredPurityMoment (physicalCut order c.val)
        (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight (mean N m c.val) N)
      (by simpa [Basis,Qubit,radiation_card order _ (hdims c),hole_card,cardW,mean,N,m] using hQ c f) hL
    simpa [Basis,Qubit,cardW,radius,perCell,N] using hb)
  have hsize : Fintype.card D + Fintype.card F ≤ N := by
    dsimp [Wires,ClassicalWires] at cardW
    simp only [Fintype.card_sum] at cardW
    omega
  have hsize' : Fintype.card F ≤ N := by omega
  apply hh.trans
  have hcount : (2:ℝ)^(Fintype.card D+Fintype.card F)+2^Fintype.card F ≤ 2*2^N := by
    linarith [pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hsize,
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hsize']
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ (N+1:ℝ))) he
  simpa [N,perCell,full_union, Nat.cast_add, Nat.cast_mul, add_assoc, show (2+1:ℝ)=3 by norm_num] using
    (hu.trans_eq (full_union N))
/-- The order-four transport price on the actual cut, with the Haar
variance and bin separation supplied by the two exact symbolic verifiers. -/
theorem critical_cut_budget {N ell j L : ℕ} (hj : 0 < j) (hN : 0 < N) (hell : ell ≤ N)
    (c : EvaporationClock N) {q k M : ℝ} (hq : 0 < q) (hk : 0 < k)
    (hL : depthBound k j N ≤ L) (hm : M ≤ 12/(((2:ℝ)^ell)^2*((2:ℝ)^N)^2)) :
    let D := (2:ℝ)^N
    let d := (2:ℝ)^tropicalCeiling N ell c.val
    M+(2*D)^2*Real.exp (-gamma k N 4*(L:ℝ)/(4*((N*(N+2):ℕ):ℝ)^2)) ≤
      (16/(D*q^2))*(q/d)^2 := by
  have hf : FarCut N ell 0 c := by unfold FarCut; omega
  have hd := far_dimension c hf
  simp only [pow_zero,mul_one] at hd
  exact critical_cell (one_le_pow₀ (by norm_num)) (by positivity)
    (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) hell)
    hq hd hm (critical_design hj hN hk hL)

theorem width_as_written (j N m : ℕ) :
    width j N m = ⌈Real.log (N:ℝ)/Real.log 2⌉₊+offset ((2:ℝ)^m) j := by
  unfold width
  rw [← Real.natCeil_logb_natCast]
  norm_num [Real.logb]

/-- The selected target is the nearest-up entropy bin of the actual Haar mean. -/
def target (j N ell t : ℕ) : Fin (N*j+1) :=
  ⟨min (NativeNearestGrid.nearestGridIndex j (-Real.log (mean N ell t)/Real.log 2)) (N*j), by omega⟩

def binRadius (q : ℝ) (N ell t : ℕ) := q/(2:ℝ)^tropicalCeiling N ell t

/-- Apply the exact variance and precision certificates to the same history
and word length as the far-window result. The two failure masses together cost
at most the vanishing failureBill. -/
theorem selected_all_clocks (j : ℕ) (hj : 0 < j) (order : Wires D F Z ≃ Fin (n+2))
    (L : ℕ) (depth : Fin (n+1) → ℕ) (k q : ℝ) (hk : 0 < k) (hq : 0 < q)
    (hN4 : 4 ≤ n+2) (hL : depthBound k j (n+2) ≤ L) (hgap : SelectedGap k)
    (hbinC : ∀ c l (h : NativeHistory order L depth),
      classicalIndex j hj order h c l ≠ target j (n+2) 0 c.val →
      binRadius q (n+2) 0 c.val ≤ |classicalPurity order h c l-mean (n+2) 0 c.val|)
    (hbinQ : ∀ c f (h : NativeHistory order L depth),
      quantumIndex j hj order h c f ≠ target j (n+2) (Fintype.card D) c.val →
      binRadius q (n+2) (Fintype.card D) c.val ≤ |quantumPurity order h c f-mean (n+2) (Fintype.card D) c.val|)
    (hvarC : ∀ (c : EvaporationClock (n+2)) (l : ClassicalCatalog D F),
      haarCenteredPurityMoment (physicalCut order c.val)
        (classicalScheduleInitial (Z:=Z) l.1 l.2).marginalRight (mean (n+2) 0 c.val) 1 ≤ 12/((2:ℝ)^(n+2))^2)
    (hvarQ : ∀ (c : EvaporationClock (n+2)) (f : F → Bool),
      haarCenteredPurityMoment (physicalCut order c.val)
        (quantumScheduleInitial (D:=D) (Z:=Z) f).marginalRight (mean (n+2) (Fintype.card D) c.val) 1 ≤
        12/(((2:ℝ)^Fintype.card D)^2*((2:ℝ)^(n+2))^2)) :
    let N := n+2
    let bad := ENNReal.ofReal (CriticalRates.entropyBill j N)
    eventMass (nativeHistoryLaw order L depth) (fun h => ∃ c, bad < classicalCD j hj order h c) +
      eventMass (nativeHistoryLaw order L depth) (fun h => ∃ c, bad < quantumCD j hj order h c) ≤
      CriticalRates.failureBill (16/q^2) N := by
  let N := n+2
  let m := Fintype.card D
  have hn : 0 < N := by dsimp [N]; omega
  have cardW : Fintype.card (Wires D F Z) = N := (Fintype.card_congr order).trans (Fintype.card_fin _)
  have hm : m ≤ N := by
    dsimp [Wires,ClassicalWires] at cardW
    simp only [Fintype.card_sum] at cardW
    dsimp [m]; omega
  have ht (c : EvaporationClock N) : c.val ≤ N := by have := c.isLt; omega
  let g (p : Fin (n+1) × LetterIndex) := edgeGate order p.1 (localGate p.2)
  have hh := all_clock_magnitude_from_comparison_gap j hj order L depth
    (fun c => target j N 0 c.val) (fun c => target j N m c.val)
    (fun c => mean N 0 c.val) (fun c => binRadius q N 0 c.val)
    (fun c => mean N m c.val) (fun c => binRadius q N m c.val) (16/((2:ℝ)^N*q^2))
    (by positivity) (fun _ => div_pos hq (by positivity)) (fun _ => div_pos hq (by positivity))
    (fun c => (mean_bounds hn 0 c.val (ht c)).1) (fun c => (mean_bounds hn m c.val (ht c)).1)
    (fun c => (mean_bounds hn 0 c.val (ht c)).2) (fun c => (mean_bounds hn m c.val (ht c)).2)
    hbinC hbinQ (FiniteLaw.uniform _) g (fun _ => 1) (fun _ => norm_one (α:=ℂ))
    (gamma k N 4) (gamma_pos hk hn (by decide)).le
    (by simpa [kComparisonAction,g] using hgap (Wires D F Z) n 4 order (by decide))
    (by
      intro c l _
      have hv := critical_cut_budget hj hn (Nat.zero_le N) c hq hk hL
        (by simpa using hvarC c l)
      simpa [Basis,Qubit,cardW,binRadius,N] using hv)
    (by
      intro c f _
      have hv := critical_cut_budget hj hn hm c hq hk hL (hvarQ c f)
      simpa [Basis,Qubit,cardW,binRadius,N] using hv)
    (CriticalRates.eta N) (CriticalRates.eta_pos N) (CriticalRates.eta_le_half N hN4)
  apply (add_le_add hh.1 hh.2).trans_eq
  unfold CriticalRates.failureBill
  push_cast
  dsimp [N]
  ring

end Catalogue
#print axioms mean_bounds
#print axioms gamma_pos
#print axioms gamma_order
#print axioms critical_cell
#print axioms critical_design
#print axioms critical_cut_budget
#print axioms width_as_written
#print axioms selected_all_clocks
#print axioms selected_far_return
end SixBirdsBH.Limits.Hiddenness.CatalogueIidReturn
