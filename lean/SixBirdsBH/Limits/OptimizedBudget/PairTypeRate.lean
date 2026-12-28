import SixBirdsBH.Limits.OptimizedBudget.PairTypeEntropy
import SixBirdsBH.Limits.OptimizedBudget.VolumeRate

/-! Log-cardinality rates of the ACTUAL pair target and its FULL projection
images. Exact WordType products, earned nonemptiness and finite entropy bounds
pay the polynomial errors. The only limiting inputs specify actual sizes and
ratios; no cardinality, entropy, growth or probability limit is supplied. -/
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SixBirdsBH.Limits.OptimizedBudget.PairType
attribute [local instance] Classical.propDecidable
open SixBirdsBH.Evaporation SixBirdsBH.Decoding.PartialCut

private theorem word_type_log_bounds {T A : Type*} [Fintype T] [DecidableEq T]
    [Fintype A] [DecidableEq A] (c : A → ℕ) (hc : (∑ a,c a)=Fintype.card T) :
    (Fintype.card T : ℝ)*compositionEntropy c (Fintype.card T)-
        (Fintype.card A : ℝ)*Real.log ((Fintype.card T : ℝ)+1) ≤
      Real.log (Fintype.card (WordType T c) : ℝ) ∧
    Real.log (Fintype.card (WordType T c) : ℝ) ≤
      (Fintype.card T : ℝ)*compositionEntropy c (Fintype.card T) := by
  have hpos : (0 : ℝ)<Fintype.card (WordType T c) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (word_type_nonempty (T:=T) c hc)
  have hd : (0 : ℝ)<(Fintype.card T : ℝ)+1 := by positivity
  have hs := word_type_entropy_bounds (T:=T) c hc
  have hl := Real.log_le_log (div_pos (Real.exp_pos _) (pow_pos hd _)) hs.1
  have hu := Real.log_le_log hpos hs.2
  rw [Real.log_div (Real.exp_ne_zero _) (pow_ne_zero _ (ne_of_gt hd)),
    Real.log_exp,Real.log_pow] at hl
  rw [Real.log_exp] at hu
  exact ⟨hl,hu⟩

private theorem product_log_bounds {T U A : Type*} [Fintype T] [DecidableEq T]
    [Fintype U] [DecidableEq U] [Fintype A] [DecidableEq A]
    (c d : A → ℕ) (hc : (∑ a,c a)=Fintype.card T) (hd : (∑ a,d a)=Fintype.card U) :
    (Fintype.card T : ℝ)*compositionEntropy c (Fintype.card T)+
      (Fintype.card U : ℝ)*compositionEntropy d (Fintype.card U)-
      (Fintype.card A : ℝ)*(Real.log ((Fintype.card T : ℝ)+1)+
        Real.log ((Fintype.card U : ℝ)+1)) ≤
      Real.log ((Fintype.card (WordType T c)*Fintype.card (WordType U d) : ℕ) : ℝ) ∧
    Real.log ((Fintype.card (WordType T c)*Fintype.card (WordType U d) : ℕ) : ℝ) ≤
      (Fintype.card T : ℝ)*compositionEntropy c (Fintype.card T)+
        (Fintype.card U : ℝ)*compositionEntropy d (Fintype.card U) := by
  have h1 := word_type_log_bounds (T:=T) c hc
  have h2 := word_type_log_bounds (T:=U) d hd
  have hp : (0 : ℝ)<Fintype.card (WordType T c) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (word_type_nonempty (T:=T) c hc)
  have hq : (0 : ℝ)<Fintype.card (WordType U d) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (word_type_nonempty (T:=U) d hd)
  rw [Nat.cast_mul,Real.log_mul (ne_of_gt hp) (ne_of_gt hq)]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

private def jointMain {W : Type*} [Fintype W] [DecidableEq W]
    (N : ℕ) (I : Finset W) (b : ℕ) : ℝ :=
  (I.card : ℝ)/N*compositionEntropy (interiorCounts I.card b) I.card+
    (Iᶜ.card : ℝ)/N*compositionEntropy (radiationCounts Iᶜ.card) Iᶜ.card

private def projectionMain {W : Type*} [Fintype W] [DecidableEq W]
    (N : ℕ) (I : Finset W) (b : ℕ) (a : Fin 3) : ℝ :=
  (I.card : ℝ)/N*compositionEntropy (projectedCounts a (interiorCounts I.card b)) I.card+
    (Iᶜ.card : ℝ)/N*compositionEntropy (projectedCounts a (radiationCounts Iᶜ.card)) Iᶜ.card

private def logError {W : Type*} [Fintype W] [DecidableEq W]
    (q N : ℕ) (I : Finset W) : ℝ :=
  (q : ℝ)*(Real.log ((I.card : ℝ)+1)/N+Real.log ((Iᶜ.card : ℝ)+1)/N)

private theorem target_log_sandwich {W : Type*} [Fintype W] [DecidableEq W]
    (N : ℕ) (I : Finset W) (b : ℕ) (hb : 15≤b) (hbh : b≤I.card) :
    jointMain N I b-logError 16 N I ≤ Real.log ((target I b).card : ℝ)/(N : ℝ) ∧
      Real.log ((target I b).card : ℝ)/(N : ℝ) ≤ jointMain N I b := by
  have hs := product_log_bounds (T:=I) (U:=↥(Iᶜ : Finset W))
    (interiorCounts I.card b) (radiationCounts Iᶜ.card)
    (by simpa only [Fintype.card_coe] using (interior_totals I.card b hb hbh).1)
    (by simpa only [Fintype.card_coe] using radiation_total Iᶜ.card)
  rw [←target_card_return I b hb hbh] at hs
  simp only [Fintype.card_coe] at hs
  have ha : Fintype.card Letter=16 := by simp [Letter,Fintype.card_prod,ZMod.card]
  rw [ha] at hs
  have hl := div_le_div_of_nonneg_right hs.1 (Nat.cast_nonneg (α:=ℝ) N)
  have hu := div_le_div_of_nonneg_right hs.2 (Nat.cast_nonneg (α:=ℝ) N)
  constructor
  · convert hl using 1 <;> unfold jointMain logError <;> push_cast <;> ring
  · convert hu using 1 <;> unfold jointMain <;> ring

private theorem image_log_sandwich {W : Type*} [Fintype W] [DecidableEq W]
    (N : ℕ) (I : Finset W) (b : ℕ) (hb : 15≤b) (hbh : b≤I.card) (a : Fin 3) :
    projectionMain N I b a-logError 4 N I ≤ Real.log ((projectedImage I b a).card : ℝ)/(N : ℝ) ∧
      Real.log ((projectedImage I b a).card : ℝ)/(N : ℝ) ≤ projectionMain N I b a := by
  have hi : (∑ v,projectedCounts a (interiorCounts I.card b) v)=Fintype.card I := by
    rw [projected_counts_total,Fintype.card_coe]
    exact (interior_totals I.card b hb hbh).1
  have hr : (∑ v,projectedCounts a (radiationCounts Iᶜ.card) v)=
      Fintype.card ↥(Iᶜ : Finset W) := by
    rw [projected_counts_total,Fintype.card_coe]
    exact radiation_total Iᶜ.card
  have hs := product_log_bounds (T:=I) (U:=↥(Iᶜ : Finset W))
    (projectedCounts a (interiorCounts I.card b)) (projectedCounts a (radiationCounts Iᶜ.card)) hi hr
  rw [←projectedImage_card_return I b hb hbh a] at hs
  simp only [Fintype.card_coe] at hs
  have ha : Fintype.card MarginalLetter=4 := by simp [MarginalLetter,Fintype.card_prod,ZMod.card]
  rw [ha] at hs
  have hl := div_le_div_of_nonneg_right hs.1 (Nat.cast_nonneg (α:=ℝ) N)
  have hu := div_le_div_of_nonneg_right hs.2 (Nat.cast_nonneg (α:=ℝ) N)
  constructor
  · convert hl using 1 <;> unfold projectionMain logError <;> push_cast <;> ring
  · convert hu using 1 <;> unfold projectionMain <;> ring

universe u
variable {W : ℕ → Type u} [∀j,Fintype (W j)] [∀j,DecidableEq (W j)]

private theorem geometry_finite (I : (j : ℕ) → Finset (W j)) (b : ℕ → ℕ)
    (hN : Tendsto (fun j => Fintype.card (W j)) atTop atTop) (tau beta : ℝ) (htau : tau<1)
    (ht : Tendsto (fun j => (((I j)ᶜ.card : ℕ) : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 tau))
    (hb : Tendsto (fun j => (b j : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 beta))
    (hbeta : 0<beta) (hbetaTop : beta<15*(1-tau)/16) :
    Tendsto (fun j => ((I j).card : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 (1-tau)) ∧
      ∀ᶠ j in atTop,15≤b j ∧ b j≤(I j).card := by
  let N := fun j => Fintype.card (W j)
  let t := fun j => (I j)ᶜ.card
  let h := fun j => (I j).card
  have ha : 0<1-tau := sub_pos.mpr htau
  have hnat (j : ℕ) : N j-t j=h j := by
    dsimp only [N,t,h]
    rw [Finset.card_compl,Nat.sub_sub_self (Finset.card_le_univ (I j))]
  have hh : Tendsto (fun j => (h j : ℝ)/(N j : ℝ)) atTop (𝓝 (1-tau)) := by
    have hx := hole_fraction_limit N t hN (fun j => Finset.card_le_univ ((I j)ᶜ)) tau ht
    simpa only [hnat] using hx
  have hNpos : ∀ᶠ j in atTop,0<N j := by
    filter_upwards [hN.eventually (eventually_ge_atTop 1)] with j hj
    change 0<Fintype.card (W j)
    omega
  have hhp : ∀ᶠ j in atTop,0<h j := by
    filter_upwards [hh.eventually (lt_mem_nhds ha)] with j hj
    by_contra hn
    have hz : h j=0 := Nat.eq_zero_of_not_pos hn
    simp [hz] at hj
  have hfracTop : beta/(1-tau)<1 := by
    apply (div_lt_iff₀ ha).mpr
    linarith
  have hratio : Tendsto (fun j => (b j : ℝ)/(h j : ℝ)) atTop (𝓝 (beta/(1-tau))) := by
    have hx := hb.div hh (ne_of_gt ha)
    apply hx.congr'
    filter_upwards [hNpos,hhp] with j hj hhj
    have hn : (N j : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hj
    have hhR : (h j : ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hhj
    change ((b j : ℝ)/(N j : ℝ))/((h j : ℝ)/(N j : ℝ))=(b j : ℝ)/(h j : ℝ)
    field_simp [hn,hhR]
  have hupper : ∀ᶠ j in atTop,b j≤h j := by
    filter_upwards [hhp,hratio.eventually (gt_mem_nhds hfracTop)] with j hhj hj
    have hhR : (0 : ℝ)<h j := by exact_mod_cast hhj
    have hbR : (b j : ℝ)<h j := (div_lt_one hhR).mp hj
    exact_mod_cast hbR.le
  have hreal : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hlower : ∀ᶠ j in atTop,15≤b j := by
    filter_upwards [hNpos,hreal.eventually (eventually_ge_atTop (32/beta)),
      hb.eventually (lt_mem_nhds (show beta/2<beta by linarith))] with j hj hlarge hbj
    have hnR : (0 : ℝ)<N j := by exact_mod_cast hj
    have hprod : beta/2*(N j : ℝ)<b j := (lt_div_iff₀ hnR).mp hbj
    have hlarge' : (32 : ℝ)≤(N j : ℝ)*beta := (div_le_iff₀ hbeta).mp hlarge
    have hb15 : (15 : ℝ)≤b j := by nlinarith
    exact_mod_cast hb15
  exact ⟨hh,hlower.and hupper⟩

private theorem log_error_limit (I : (j : ℕ) → Finset (W j)) (q : ℕ)
    (hN : Tendsto (fun j => Fintype.card (W j)) atTop atTop) :
    Tendsto (fun j => logError q (Fintype.card (W j)) (I j)) atTop (𝓝 0) := by
  have hi := polynomial_log_rate (fun j => Fintype.card (W j)) (fun j => (I j).card)
    hN (fun j => Finset.card_le_univ (I j))
  have hr := polynomial_log_rate (fun j => Fintype.card (W j)) (fun j => (I j)ᶜ.card)
    hN (fun j => Finset.card_le_univ ((I j)ᶜ))
  simpa only [logError,zero_add,mul_zero] using (hi.add hr).const_mul (q : ℝ)

/-- Actual global anti-target rate, for arbitrary varying finite wire carriers. -/
theorem target_log_rate (I : (j : ℕ) → Finset (W j)) (b : ℕ → ℕ)
    (hN : Tendsto (fun j => Fintype.card (W j)) atTop atTop) (tau beta : ℝ) (htau : tau<1)
    (ht : Tendsto (fun j => (((I j)ᶜ.card : ℕ) : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 tau))
    (hb : Tendsto (fun j => (b j : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 beta))
    (hbeta : 0<beta) (hbetaTop : beta<15*(1-tau)/16) :
    Tendsto (fun j => Real.log ((target (I j) (b j)).card : ℝ)/(Fintype.card (W j) : ℝ))
      atTop (𝓝 (4*tau*Real.log 2+(1-tau)*Real.qaryEntropy 16 (beta/(1-tau)))) := by
  have hg := geometry_finite I b hN tau beta htau ht hb hbeta hbetaTop
  have ha : 0<1-tau := sub_pos.mpr htau
  have hf : beta/(1-tau)<15/16 := (div_lt_iff₀ ha).mpr (by linarith)
  have hi := interior_entropy_rate (fun j => Fintype.card (W j)) (fun j => (I j).card)
    b tau beta hN hg.1 hb htau (div_pos hbeta ha) hf
  have hr := radiation_entropy_rate (fun j => Fintype.card (W j)) (fun j => (I j)ᶜ.card) tau hN ht
  have hmain : Tendsto (fun j => jointMain (Fintype.card (W j)) (I j) (b j)) atTop
      (𝓝 (4*tau*Real.log 2+(1-tau)*Real.qaryEntropy 16 (beta/(1-tau)))) := by
    simpa only [jointMain,add_comm] using hi.add hr
  have he := log_error_limit I 16 hN
  have hs : ∀ᶠ j in atTop,
      jointMain (Fintype.card (W j)) (I j) (b j)-logError 16 (Fintype.card (W j)) (I j) ≤
        Real.log ((target (I j) (b j)).card : ℝ)/(Fintype.card (W j) : ℝ) ∧
      Real.log ((target (I j) (b j)).card : ℝ)/(Fintype.card (W j) : ℝ) ≤
        jointMain (Fintype.card (W j)) (I j) (b j) := by
    filter_upwards [hg.2] with j hj
    exact target_log_sandwich _ _ _ hj.1 hj.2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hmain.sub he) hmain
    (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)

/-- The same actual joint rate after forgetting only the earned anti-pair proof. -/
theorem pairSet_log_rate (I : (j : ℕ) → Finset (W j)) (b : ℕ → ℕ)
    (hN : Tendsto (fun j => Fintype.card (W j)) atTop atTop) (tau beta : ℝ) (htau : tau<1)
    (ht : Tendsto (fun j => (((I j)ᶜ.card : ℕ) : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 tau))
    (hb : Tendsto (fun j => (b j : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 beta))
    (hbeta : 0<beta) (hbetaTop : beta<15*(1-tau)/16) :
    Tendsto (fun j => Real.log ((pairSet (I j) (b j)).card : ℝ)/(Fintype.card (W j) : ℝ))
      atTop (𝓝 (4*tau*Real.log 2+(1-tau)*Real.qaryEntropy 16 (beta/(1-tau)))) := by
  have h := target_log_rate I b hN tau beta htau ht hb hbeta hbetaTop
  apply h.congr
  intro j
  rw [pairSet,Finset.card_image_of_injective _ Subtype.val_injective]

/-- FULL X/Z/X+Z image rate from actual image fullness and exact type-card products. -/
theorem projectedImage_log_rate (I : (j : ℕ) → Finset (W j)) (b : ℕ → ℕ)
    (hN : Tendsto (fun j => Fintype.card (W j)) atTop atTop) (tau beta : ℝ) (htau : tau<1)
    (ht : Tendsto (fun j => (((I j)ᶜ.card : ℕ) : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 tau))
    (hb : Tendsto (fun j => (b j : ℝ)/(Fintype.card (W j) : ℝ)) atTop (𝓝 beta))
    (hbeta : 0<beta) (hbetaTop : beta<15*(1-tau)/16) (a : Fin 3) :
    Tendsto (fun j => Real.log ((projectedImage (I j) (b j) a).card : ℝ)/(Fintype.card (W j) : ℝ))
      atTop (𝓝 (2*tau*Real.log 2+(1-tau)*Real.qaryEntropy 4 (4*beta/(5*(1-tau))))) := by
  have hg := geometry_finite I b hN tau beta htau ht hb hbeta hbetaTop
  have ha : 0<1-tau := sub_pos.mpr htau
  have hf : beta/(1-tau)<15/16 := (div_lt_iff₀ ha).mpr (by linarith)
  have hi := projected_interior_entropy_rate a (fun j => Fintype.card (W j)) (fun j => (I j).card)
    b tau beta hN hg.1 hb htau (div_pos hbeta ha) hf
  have hr := projected_radiation_entropy_rate a (fun j => Fintype.card (W j))
    (fun j => (I j)ᶜ.card) tau hN ht
  have hmain : Tendsto (fun j => projectionMain (Fintype.card (W j)) (I j) (b j) a) atTop
      (𝓝 (2*tau*Real.log 2+(1-tau)*Real.qaryEntropy 4 (4*beta/(5*(1-tau))))) := by
    simpa only [projectionMain,add_comm] using hi.add hr
  have he := log_error_limit I 4 hN
  have hs : ∀ᶠ j in atTop,
      projectionMain (Fintype.card (W j)) (I j) (b j) a-logError 4 (Fintype.card (W j)) (I j) ≤
        Real.log ((projectedImage (I j) (b j) a).card : ℝ)/(Fintype.card (W j) : ℝ) ∧
      Real.log ((projectedImage (I j) (b j) a).card : ℝ)/(Fintype.card (W j) : ℝ) ≤
        projectionMain (Fintype.card (W j)) (I j) (b j) a := by
    filter_upwards [hg.2] with j hj
    exact image_log_sandwich _ _ _ hj.1 hj.2 a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hmain.sub he) hmain
    (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)

end SixBirdsBH.Limits.OptimizedBudget.PairType
