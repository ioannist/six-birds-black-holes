import SixBirdsBH.Access.MonogamyMarginals

/-! A general right inverse for compatible PAIR Hermitian marginals on the
actual A×(B×R) three-qubit carrier. No positivity is assumed or concluded.
All input matrix coefficients are arbitrary complex numbers. The finite
basis calculations below prove operator identities, not a source table.
The original T5 nonzero-H1 physical adapter is still a separate obligation. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Access.CechLinearGluing
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Access SixBirdsBH.Recovery

abbrev Pair := Qubit × Qubit
abbrev PMatrix := CMatrix Pair Pair
abbrev TMatrix := CMatrix ThreeQubits ThreeQubits
abbrev QMatrix := CMatrix Qubit Qubit

def left (X : PMatrix) : QMatrix := partialTraceRight X
def right (X : PMatrix) : QMatrix := fun b d => ∑a,X (a,b) (a,d)
def takeAB (T : TMatrix) : PMatrix := fun a b => ∑r,T (a.1,a.2,r) (b.1,b.2,r)
def takeBR (T : TMatrix) : PMatrix := fun b d => ∑a,T (a,b.1,b.2) (a,d.1,d.2)
def takeAR (T : TMatrix) : PMatrix := fun a c => ∑b,T (a.1,b,a.2) (c.1,b,c.2)

def unit (a b : Qubit) : ℂ := if a=b then 1/2 else 0

/-- Inclusion-exclusion: lift pairs with maximally mixed missing wire,
subtract all three duplicated one-body terms, restore the common trace. -/
def extension (X Y Z : PMatrix) : TMatrix := fun a b =>
    X (a.1,a.2.1) (b.1,b.2.1)*unit a.2.2 b.2.2 +
    unit a.1 b.1*Y a.2 b.2 +
    Z (a.1,a.2.2) (b.1,b.2.2)*unit a.2.1 b.2.1 -
    left X a.1 b.1*unit a.2.1 b.2.1*unit a.2.2 b.2.2 -
    unit a.1 b.1*left Y a.2.1 b.2.1*unit a.2.2 b.2.2 -
    unit a.1 b.1*unit a.2.1 b.2.1*right Y a.2.2 b.2.2 +
    Matrix.trace X*unit a.1 b.1*unit a.2.1 b.2.1*unit a.2.2 b.2.2

structure Compatible (X Y Z : PMatrix) : Prop where
  atA : left X=left Z
  atB : right X=left Y
  atR : right Y=right Z

theorem trace_left (X : PMatrix) : Matrix.trace (left X)=Matrix.trace X :=
  trace_partialTraceRight X
theorem trace_right (X : PMatrix) : Matrix.trace (right X)=Matrix.trace X := by
  simp only [right,Matrix.trace,Matrix.diag,Fintype.sum_prod_type]
  exact Finset.sum_comm
theorem compatible_traces (X Y Z : PMatrix) (h : Compatible X Y Z) :
    Matrix.trace X=Matrix.trace Y := by
  rw [← trace_right X,h.atB,trace_left]

theorem extension_AB_entry (X Y Z : PMatrix) (a b c d : Qubit) :
    takeAB (extension X Y Z) (a,b) (c,d)=X (a,b) (c,d)+
      (left Z a c-left X a c)*unit b d+
      (Matrix.trace X-Matrix.trace Y)*unit a c*unit b d := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [takeAB,extension,left,right,partialTraceRight,unit,Matrix.trace,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit] <;> ring

theorem extension_BR_entry (X Y Z : PMatrix) (b r d s : Qubit) :
    takeBR (extension X Y Z) (b,r) (d,s)=Y (b,r) (d,s)+
      (right X b d-left Y b d)*unit r s+
      (right Z r s-right Y r s)*unit b d := by
  fin_cases b <;> fin_cases r <;> fin_cases d <;> fin_cases s <;>
    norm_num [takeBR,extension,left,right,partialTraceRight,unit,Matrix.trace,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit] <;> ring

theorem extension_AR_entry (X Y Z : PMatrix) (a r c s : Qubit) :
    takeAR (extension X Y Z) (a,r) (c,s)=Z (a,r) (c,s)+
      (Matrix.trace X-Matrix.trace Y)*unit a c*unit r s := by
  fin_cases a <;> fin_cases r <;> fin_cases c <;> fin_cases s <;>
    norm_num [takeAR,extension,left,right,partialTraceRight,unit,Matrix.trace,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit] <;> ring

/-- General all-compatible right-inverse return, not just Bell data. -/
theorem compatible_extension_return (X Y Z : PMatrix) (h : Compatible X Y Z) :
    takeAB (extension X Y Z)=X ∧ takeBR (extension X Y Z)=Y ∧ takeAR (extension X Y Z)=Z := by
  have ht := compatible_traces X Y Z h
  refine ⟨?_,?_,?_⟩
  · ext ⟨a,b⟩ ⟨c,d⟩
    rw [extension_AB_entry,h.atA,ht]
    ring
  · ext ⟨b,r⟩ ⟨d,s⟩
    rw [extension_BR_entry,h.atB,h.atR]
    ring
  · ext ⟨a,r⟩ ⟨c,s⟩
    rw [extension_AR_entry,ht]
    ring

theorem trace_takeAB (T : TMatrix) : Matrix.trace (takeAB T)=Matrix.trace T := by
  simp [takeAB,Matrix.trace,Matrix.diag,Fintype.sum_prod_type]

theorem compatible_extension_trace (X Y Z : PMatrix) (h : Compatible X Y Z) :
    Matrix.trace (extension X Y Z)=Matrix.trace X := by
  rw [← trace_takeAB,(compatible_extension_return X Y Z h).1]

theorem unit_adjoint (a b : Qubit) : star (unit b a)=unit a b := by
  by_cases h : a=b
  · subst b;simp [unit]
  · simp [unit,h,Ne.symm h]

theorem extension_adjoint (X Y Z : PMatrix) :
    (extension X Y Z)ᴴ=extension Xᴴ Yᴴ Zᴴ := by
  ext ⟨a,b,r⟩ ⟨c,d,s⟩
  simp only [extension,Matrix.conjTranspose_apply,left,right,partialTraceRight,
    Matrix.trace,Matrix.diag,Fintype.sum_prod_type,star_add,star_sub,star_mul,star_sum,unit_adjoint]
  ring

theorem compatible_hermitian_extension (X Y Z : PMatrix)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hZ : Z.IsHermitian) :
    (extension X Y Z).IsHermitian := by
  change (extension X Y Z)ᴴ=extension X Y Z
  rw [extension_adjoint,hX,hY,hZ]

theorem normalized_hermitian_gluing (X Y Z : PMatrix)
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hZ : Z.IsHermitian)
    (h : Compatible X Y Z) (ht : Matrix.trace X=1) :
    ∃T : TMatrix,T.IsHermitian ∧ Matrix.trace T=1 ∧
      takeAB T=X ∧ takeBR T=Y ∧ takeAR T=Z := by
  exact ⟨extension X Y Z,compatible_hermitian_extension X Y Z hX hY hZ,
    (compatible_extension_trace X Y Z h).trans ht,compatible_extension_return X Y Z h⟩

/-- The same maps are the actual owned Monogamy marginal matrices on every
physical density. The extension theorem itself never needs positivity. -/
theorem actual_infall_chart (ρ : Density ThreeQubits) :
    takeAB ρ.matrix=(infallView ρ).matrix := by rfl
theorem actual_exterior_chart (ρ : Density ThreeQubits) :
    takeBR ρ.matrix=(exteriorView ρ).matrix := by rfl

def bell : PMatrix := (bellDensity Qubit).matrix
def mixed : PMatrix := (1/4 : ℂ) • (1 : PMatrix)
def bellExtension : TMatrix := extension bell bell mixed

theorem bell_family_compatible : Compatible bell bell mixed := by
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [left,right,partialTraceRight,bell,mixed,bell_density_entry,
      Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_succ,Qubit]

theorem bell_extension_marginals :
    takeAB bellExtension=bell ∧ takeBR bellExtension=bell ∧ takeAR bellExtension=mixed :=
  compatible_extension_return _ _ _ bell_family_compatible

theorem bell_extension_trace_one : Matrix.trace bellExtension=1 :=
  (compatible_extension_trace _ _ _ bell_family_compatible).trans (bellDensity Qubit).trace_one

theorem bell_extension_hermitian : bellExtension.IsHermitian := by
  have hb : bell.IsHermitian := (bellDensity Qubit).positive.isHermitian
  have hm : mixed.IsHermitian := by change mixedᴴ=mixed;simp [mixed]
  exact compatible_hermitian_extension _ _ _ hb hb hm

/-- Explicit witness that the general extension need not be positive. -/
theorem bell_extension_negative_diagonal :
    bellExtension (0,1,0) (0,1,0)=(-1/8 : ℂ) := by
  norm_num [bellExtension,extension,left,right,partialTraceRight,unit,bell,mixed,
    bell_density_entry,Matrix.trace,Matrix.smul_apply,Matrix.one_apply,
    Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

theorem bell_extension_not_positive : ¬bellExtension.PosSemidef := by
  intro h
  have hd := h.diag_nonneg (i:=(0,1,0))
  rw [bell_extension_negative_diagonal] at hd
  norm_num [Complex.le_def] at hd

set_option maxHeartbeats 2000000 in
theorem bell_extension_exact_rational_formula :
    relocate tripleIndex bellExtension=(1/2 : ℂ) • bellSum-(1/8 : ℂ) • (1 : CMatrix (Fin 8) (Fin 8)) := by
  rw [bell_sum_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [relocate,tripleIndex,finProdFinEquiv,Fin.divNat,Fin.modNat,bellExtension,
      extension,left,right,partialTraceRight,unit,bell,mixed,bell_density_entry,
      Matrix.smul_apply,Matrix.one_apply,Matrix.sub_apply,Matrix.trace,Matrix.cons_val,
      Fintype.sum_prod_type,Fin.sum_univ_succ,Qubit]

/-- A SINGLE negative extension would not rule out another positive one.
This universal return uses the actual owned all-density monogamy theorem,
whose PSD-gap Gram certificate excludes EVERY positive Bell/Bell extension. -/
theorem no_positive_bell_pair_extension (T : TMatrix)
    (hT : T.PosSemidef) (ht : Matrix.trace T=1)
    (hAB : takeAB T=bell) (hBR : takeBR T=bell) : False := by
  let ρ : Density ThreeQubits := ⟨T,hT,ht⟩
  have hi : infallView ρ=bellDensity Qubit := by
    apply density_ext
    rw [← actual_infall_chart]
    exact hAB
  have he : exteriorView ρ=bellDensity Qubit := by
    apply density_ext
    rw [← actual_exterior_chart]
    exact hBR
  have hp := (show HasPureKet (bellDensity Qubit) from ⟨_,rfl⟩).idempotent
  have hb : bellOverlap (bellDensity Qubit)=1 := by
    simp only [bellOverlap,hp,(bellDensity Qubit).trace_one,Complex.one_re]
  have hm := marginal_monogamy ρ
  rw [hi,he,hb] at hm
  norm_num at hm

end SixBirdsBH.Access.CechLinearGluing
