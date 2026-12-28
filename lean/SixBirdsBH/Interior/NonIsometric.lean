import SixBirdsBH.Recovery.QuantumChannel
import SixBirdsQGGR.Foundation.States
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Finite non-isometric code and complete-channel collision. Generic vector claims
are separated from the explicitly constructed normalized-density collision.
The actual quantum channel is a COMPLETE rational two-Kraus family, not V.
Its rational Kraus pair is an environment Hadamard rotation of [I,±R]/sqrt2.
No physical evaporation/native Clifford synthesis is claimed. -/
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SixBirdsBH.Interior.NonIsometric
open SixBirdsQGGR SixBirdsBH.Recovery SixBirdsBH.Evaporation

section RankNullity
variable {𝕜 E F : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

theorem nullity_lower_bound (V : E →ₗ[𝕜] F) :
    Module.finrank 𝕜 E-Module.finrank 𝕜 F≤Module.finrank 𝕜 V.ker := by
  have hn := V.finrank_range_add_finrank_ker
  have hr := V.range.finrank_le
  omega

/-- VECTOR statement: h+k is not asserted normalized merely from k in ker V. -/
theorem vector_kernel_collision (V : E →ₗ[𝕜] F) (h k : E)
    (hk : k∈V.ker) (hne : k≠0) : h≠h+k ∧ V h=V (h+k) := by
  constructor
  · intro he
    apply hne
    exact (add_left_cancel (he.symm.trans (add_zero h).symm))
  · rw [map_add,show V k=0 from hk,add_zero]

theorem dimension_drop_has_nonzero_kernel (V : E →ₗ[𝕜] F)
    (hd : Module.finrank 𝕜 F<Module.finrank 𝕜 E) : ∃ k,k∈V.ker ∧ k≠0 :=
  Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hd)
end RankNullity

section RestrictedTransport
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Observable transport is earned on the restricted isometric carrier. -/
theorem restricted_isometry_transport (W : CMatrix J I) (hW : IsEncoding W)
    (O A : CMatrix I I) :
    Matrix.trace ((W*O*Wᴴ)*(W*A*Wᴴ))=Matrix.trace (O*A) := by
  rw [trace_encoded_pairing]
  have hp : Wᴴ*(W*O*Wᴴ)*W=O := by
    calc
      Wᴴ*(W*O*Wᴴ)*W=(Wᴴ*W)*O*(Wᴴ*W) := by simp [Matrix.mul_assoc]
      _=O := by rw [hW,Matrix.one_mul,Matrix.mul_one]
  rw [hp]
end RestrictedTransport

/-- Rectangular complex encoding isometries cannot reduce Hilbert dimension.
This dimension is unrelated to any six-lane classical record capacity. -/
theorem rectangular_not_isometry {m n : ℕ} (V : CMatrix (Fin m) (Fin n))
    (hd : m<n) : ¬IsEncoding V := by
  intro hV
  have hleft : Function.LeftInverse (fun y => Vᴴ*ᵥy) (fun x => V*ᵥx) := by
    intro x
    change Vᴴ*ᵥ(V*ᵥx)=x
    rw [Matrix.mulVec_mulVec,hV,Matrix.one_mulVec]
  have hker : V.mulVecLin.ker=⊥ := LinearMap.ker_eq_bot.mpr hleft.injective
  have hdrop : Module.finrank ℂ (Fin m → ℂ)<Module.finrank ℂ (Fin n → ℂ) := by
    simpa using hd
  exact (LinearMap.ker_ne_bot_of_finrank_lt (f:=V.mulVecLin) hdrop) hker

def V : CMatrix (Fin 2) (Fin 4) :=
  ![![1,0,3/5,4/5],![0,1,4/5,-3/5]]
def R : CMatrix (Fin 2) (Fin 2) := ![![3/5,4/5],![4/5,-3/5]]
def u : Fin 4 → ℂ := ![1/5,-2/5,4/5,2/5]
def v : Fin 4 → ℂ := ![4/5,2/5,-1/5,2/5]
def O : CMatrix (Fin 4) (Fin 4) := Matrix.diagonal ![1,0,0,0]

def lowInclusion : CMatrix (Fin 4) (Fin 2) := ![![1,0],![0,1],![0,0],![0,0]]
def lowW : CMatrix (Fin 2) (Fin 2) := V*lowInclusion

theorem u_normalized : ∑ i,u i*star (u i)=1 := by
  norm_num [u,Fin.sum_univ_succ,map_ofNat]
theorem v_normalized : ∑ i,v i*star (v i)=1 := by
  norm_num [v,Fin.sum_univ_succ,map_ofNat]
theorem u_v_orthogonal : ∑ i,u i*star (v i)=0 := by
  norm_num [u,v,Fin.sum_univ_succ,map_ofNat]

def rhoU : Density (Fin 4) := Density.pure u u_normalized
def rhoV : Density (Fin 4) := Density.pure v v_normalized

theorem raw_source_collision : V*ᵥu=![1,0] ∧ V*ᵥv=![1,0] := by
  constructor <;> ext i <;> fin_cases i <;> norm_num [V,u,v,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem rawV_not_isometry : ¬IsEncoding V :=
  rectangular_not_isometry V (by decide)

theorem witness_surjective : Function.Surjective V.mulVecLin := by
  intro y
  refine ⟨![y 0,y 1,0,0],?_⟩
  ext i
  fin_cases i <;> simp [V,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]

theorem witness_nullity_two : Module.finrank ℂ V.mulVecLin.ker=2 := by
  have hn := V.mulVecLin.finrank_range_add_finrank_ker
  have hr : Module.finrank ℂ V.mulVecLin.range=2 := by
    rw [LinearMap.range_eq_top.mpr witness_surjective]
    simp
  rw [hr] at hn
  norm_num at hn
  omega

theorem low_restriction_isometry : IsEncoding lowW := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [lowW,lowInclusion,V,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ]

theorem wrong_global_identity : V*(1 : CMatrix (Fin 4) (Fin 4))*Vᴴ=2•(1 : CMatrix (Fin 2) (Fin 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [V,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,map_ofNat]

/-- Rational CPTP completion: erase the block flag after rotating only the right
block by R. This is a separate map from the non-isometric V. -/
def channelOp : Bool → CMatrix (Fin 2) (Fin 4)
  | false => ![![1,0,0,0],![0,1,0,0]]
  | true => ![![0,0,3/5,4/5],![0,0,4/5,-3/5]]

theorem channel_complete : ∑ k,(channelOp k)ᴴ*channelOp k=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [channelOp,Fintype.sum_bool,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,map_ofNat]

def collisionFamily : KrausFamily (Fin 4) (Fin 2) Bool := ⟨channelOp,channel_complete⟩
def collidedMatrix : CMatrix (Fin 2) (Fin 2) := ![![17/25,6/25],![6/25,8/25]]

theorem channel_u_actual_return : (collisionFamily.apply rhoU).matrix=collidedMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [KrausFamily.apply,krausMap,collisionFamily,channelOp,rhoU,Density.pure,u,
      collidedMatrix,Matrix.vecMulVec,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,
      Fintype.sum_bool,Fin.sum_univ_succ,map_ofNat]

theorem channel_v_actual_return : (collisionFamily.apply rhoV).matrix=collidedMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [KrausFamily.apply,krausMap,collisionFamily,channelOp,rhoV,Density.pure,v,
      collidedMatrix,Matrix.vecMulVec,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply,
      Fintype.sum_bool,Fin.sum_univ_succ,map_ofNat]

theorem normalized_density_collision : collisionFamily.apply rhoU=collisionFamily.apply rhoV := by
  apply density_ext
  exact channel_u_actual_return.trans channel_v_actual_return.symm

theorem actual_readout_distinguishes :
    Matrix.trace (rhoU.matrix*O)=1/25 ∧ Matrix.trace (rhoV.matrix*O)=16/25 := by
  constructor <;>
    norm_num [rhoU,rhoV,Density.pure,u,v,O,Matrix.trace,Matrix.vecMulVec,Matrix.mul_apply,Fin.sum_univ_succ,map_ofNat,Matrix.diagonal_apply,Matrix.cons_val]

theorem actual_sources_distinct : rhoU≠rhoV := by
  intro he
  have hh := congrArg (fun ρ : Density (Fin 4) => Matrix.trace (ρ.matrix*O)) he
  change Matrix.trace (rhoU.matrix*O)=Matrix.trace (rhoV.matrix*O) at hh
  rw [actual_readout_distinguishes.1,actual_readout_distinguishes.2] at hh
  norm_num at hh

end SixBirdsBH.Interior.NonIsometric
