import SixBirdsBH.Recovery.QuantumChannel

/-! Shared original finite site/route geometry. Each depth has K=2^j
contiguous two-site cells. All route vectors below are actual finite source
vectors; their norm, localization and span returns are separate theorems. -/
noncomputable section
open scoped BigOperators
namespace SixBirdsBH.Singularity.Localization
open SixBirdsQGGR SixBirdsBH.Evaporation

def cellCount (j : Nat) : Nat := 2^j
theorem cellCount_pos (j : Nat) : 0<cellCount j := by unfold cellCount;positivity
instance cellCount_neZero (j : Nat) : NeZero (cellCount j) := ⟨ne_of_gt (cellCount_pos j)⟩
abbrev Sites (j : Nat) := Fin (cellCount j) × Fin 2
def siteChart (j : Nat) : Sites j≃Fin (cellCount j*2) := finProdFinEquiv
theorem site_chart_value (j : Nat) (p : Sites j) : (siteChart j p).val=2*p.1.val+p.2.val := by
  simp [siteChart,finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

def broad {K : Nat} (_p : Fin K × Fin 2) : ℝ := 1
def needle {K : Nat} (p : Fin K × Fin 2) : ℝ :=
  if p.1.val=0 then (if p.2=0 then 1 else -1) else 0
def delta (j : Nat) : ℝ := (cellCount j : ℝ)⁻¹
def routeNormSq (j : Nat) : ℝ := 2*(cellCount j : ℝ)+2*(delta j)^2
def rawRoute (j : Nat) (plus : Bool) (p : Sites j) : ℝ :=
  broad p+(if plus then 1 else -1)*delta j*needle p
def normalizedRoute (j : Nat) (plus : Bool) (p : Sites j) : ℝ :=
  rawRoute j plus p/Real.sqrt (routeNormSq j)

theorem delta_pos (j : Nat) : 0<delta j := by
  exact inv_pos.mpr (by exact_mod_cast cellCount_pos j)
theorem route_norm_sq_pos (j : Nat) : 0<routeNormSq j := by
  unfold routeNormSq
  have h : (0 : ℝ)<cellCount j := by exact_mod_cast cellCount_pos j
  positivity

/-- Exact coherent difference with its necessary nonzero gate. This is a
linear combination in a route SPAN, not an operation available by selection. -/
theorem raw_route_difference (j : Nat) :
    (fun p => rawRoute j true p-rawRoute j false p)=
      (fun p => 2*delta j*needle p) := by
  funext p
  simp [rawRoute]
  ring

theorem needle_sum (j : Nat) : (∑p : Sites j,needle p)=0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro r _
  by_cases hr : r.val=0 <;> simp [needle,hr,Fin.sum_univ_succ]

theorem needle_sq_sum (j : Nat) : (∑p : Sites j,(needle p)^2)=2 := by
  rw [Fintype.sum_prod_type]
  have he (r : Fin (cellCount j)) :
      (∑s : Fin 2,(needle (r,s))^2)=if r=0 then 2 else 0 := by
    by_cases hr : r=0
    · subst r;simp [needle,Fin.sum_univ_succ]
    · have hv : r.val≠0 := fun h => hr (Fin.ext h)
      simp [needle,hv,hr]
  simp_rw [he]
  simp

theorem raw_route_norm_sq (j : Nat) (plus : Bool) :
    (∑p : Sites j,(rawRoute j plus p)^2)=routeNormSq j := by
  have he (p : Sites j) : (rawRoute j plus p)^2=
      1+2*(if plus then 1 else -1)*delta j*needle p+(delta j)^2*(needle p)^2 := by
    cases plus <;> simp [rawRoute,broad] <;> ring
  simp_rw [he]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,needle_sum,needle_sq_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
  simp [routeNormSq]
  ring

theorem normalized_route_unit_norm (j : Nat) (plus : Bool) :
    (∑p : Sites j,(normalizedRoute j plus p)^2)=1 := by
  unfold normalizedRoute
  simp_rw [div_pow]
  rw [← Finset.sum_div,raw_route_norm_sq,Real.sq_sqrt (le_of_lt (route_norm_sq_pos j))]
  exact div_self (ne_of_gt (route_norm_sq_pos j))

theorem first_cell_contrast (j : Nat) (plus : Bool) :
    Real.sqrt (routeNormSq j)/(2*delta j)*
      (normalizedRoute j plus (0,0)-normalizedRoute j plus (0,1))=
      if plus then 1 else -1 := by
  have hd := ne_of_gt (delta_pos j)
  have hs := ne_of_gt (Real.sqrt_pos.mpr (route_norm_sq_pos j))
  cases plus <;>
    simp [normalizedRoute,rawRoute,broad,needle] <;> field_simp [hd,hs] <;> ring

/-- Gauge-invariant target: the expectation of the declared diagonal
population-contrast operator. Its known coefficient grows with j; no uniform
bounded observable or exact finite-shot discrimination is asserted. -/
theorem first_cell_population_contrast (j : Nat) (plus : Bool) :
    routeNormSq j/(4*delta j)*
      ((normalizedRoute j plus (0,0))^2-(normalizedRoute j plus (0,1))^2)=
      if plus then 1 else -1 := by
  have hd := ne_of_gt (delta_pos j)
  have hn := ne_of_gt (route_norm_sq_pos j)
  have hs := Real.sq_sqrt (le_of_lt (route_norm_sq_pos j))
  unfold normalizedRoute
  rw [div_pow,div_pow,hs]
  cases plus <;> simp [rawRoute,broad,needle] <;> field_simp [hd,hn] <;> ring

end SixBirdsBH.Singularity.Localization
