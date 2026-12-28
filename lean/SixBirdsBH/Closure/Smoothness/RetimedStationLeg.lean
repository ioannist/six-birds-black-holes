import SixBirdsBH.Closure.Smoothness.RetimedTransportedChart

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
open scoped Matrix Kronecker Topology ComplexOrder
open SixBirdsQGGR SixBirdsBH.Evaporation SixBirdsBH.Replica.Scrambling
open SixBirdsBH.Access SixBirdsBH.Recovery SixBirdsBH.Instruments
open ProtectedReader ProtectedReader.Narrow Retimed
open Source Source.Live
open Filter Set
set_option synthInstance.maxSize 2300
set_option maxHeartbeats 2100000
variable {F R J C I Z : Type} [Fintype F] [DecidableEq F] [Fintype R] [DecidableEq R]
    [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Fintype I] [DecidableEq I]
    [Fintype Z] [DecidableEq Z]

open WholeRadiationChart TaggedRadiationContact OccupiedContact
attribute [local instance] Source.Live.Stroke.finite Source.Live.Stroke.decidable Menu.finite
  Sheet.finite Sheet.dec
variable {S D P : Type} {c : Cauchy S D I} {w v : List (Command S)} {x y z : Sheet D}
    {b d : List ℂ} {l l' : List Balance} {f : List (P × Menu)} {a : List (P × ℝ)}
open SixBirdsBH.Decoding PhysicalProcessor NormalProgramme NormalProgramme.Console
namespace Spine

theorem dual (e : F ≃ J) :
    (basisEncoding e)ᴴ = basisEncoding e.symm := by
  ext i j
  simp [basisEncoding,Matrix.conjTranspose_apply,Equiv.eq_symm_apply,eq_comm,apply_ite]

theorem onto (e : F ≃ J) : basisEncoding e * (basisEncoding e)ᴴ = 1 := by
  rw [dual e,← Matrix.conjTranspose_conjTranspose (basisEncoding e),dual e]
  exact basisEncoding_isometry _ e.symm.injective

def charted (x : Sheet D) (e : x.basis ≃ J) := move x (basisEncoding e)

def enter (x : Sheet D) (e : x.basis ≃ J) : Trip c P x (charted x e) :=
  rotate x _ (basisEncoding_isometry _ e.injective) (onto e)

theorem in_chart (x : Sheet D) (e : x.basis ≃ J) (σ : Density (R × x.basis)) :
    ((enter (c:=c) (P:=P) x e).run σ).matrix =
      (σ.reindex (Equiv.prodCongr (Equiv.refl R) e)).matrix := by
  unfold enter
  rw [rotated,enlarge,rev_extend,dual]
  ext ⟨i,u⟩ ⟨j,v⟩
  simp [extend,Matrix.kroneckerMap_apply,Matrix.one_apply,
    Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite,basisEncoding,← Equiv.symm_apply_eq]
  simp [← Equiv.eq_symm_apply]
  rfl

variable {B : Type} [Fintype B] [DecidableEq B]

def U (C B J : Type) [DecidableEq C] [DecidableEq B] [DecidableEq J] :=
  extend C (change (both B J))

theorem exchange_unit : (U C B J)ᴴ * U C B J = 1 :=
  extend_iso C (unit (both B J)).1

def station (ρ : Square (C × Trains B J)) (X : D → Square (C × Trains B J)) :
    Trip c P (record ρ X) (move (record ρ X) (U C B J)) :=
  rotate _ _ exchange_unit (mul_eq_one_comm.mp exchange_unit)

theorem station_run (ρ : Square (C × Trains B J)) (X : D → Square (C × Trains B J))
    (σ : Density (R × C × Trains B J)) :
    let V := foldFull (Ref:=R) (inbound C B J)
    ((station (c:=c) (P:=P) ρ X).run σ).matrix = V * σ.matrix * Vᴴ := by
  intro V
  unfold station
  rw [rotated]
  simp only [V,foldFull,inbound,capture,Matrix.one_mul]
  rfl
end Spine

#print axioms Spine.dual
#print axioms Spine.onto
#print axioms Spine.enter
#print axioms Spine.in_chart
#print axioms Spine.exchange_unit
#print axioms Spine.station_run
end SixBirdsBH.Closure.Smoothness.NarrowStation.OnMember
