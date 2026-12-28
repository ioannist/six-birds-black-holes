import SixBirdsBH.Singularity.Localization.Routes

/-! The actual rank-one frame of each normalized route earns its original
symmetric capacity. Scalar estimates act on the computed diagonal dispersion,
not on an assumed localization budget. -/
noncomputable section
open scoped BigOperators Matrix Topology
namespace SixBirdsBH.Singularity.Localization
open SixBirdsQGGR Filter
open SixBirdsBH.Singularity.Localization.ScalarBounds

def routeFrame (j : Nat) (plus : Bool) : CMatrix (Sites j) Unit := fun p _ => routeVector j plus p

theorem route_frame_orthonormal (j : Nat) (plus : Bool) :
    (routeFrame j plus)ᴴ*routeFrame j plus=1 := by
  ext a b
  cases a
  cases b
  change (∑ p, star (normalizedRoute j plus p : ℂ)*(normalizedRoute j plus p : ℂ))=1
  simp only [Complex.star_def,Complex.conj_ofReal,←pow_two]
  exact_mod_cast normalized_route_unit_norm j plus

theorem route_frame_space (j : Nat) (plus : Bool) :
    frameSpace (routeFrame j plus)=routeSpace j plus := by
  simp only [frameSpace,Matrix.range_mulVecLin,routeSpace]
  congr 1
  ext v
  change (∃ u : Unit,routeVector j plus=v) ↔ v=routeVector j plus
  simp [eq_comm]

theorem route_frame_diagonal (j : Nat) (plus : Bool) (p : Sites j) :
    (frameProjector (routeFrame j plus) p p).re=(normalizedRoute j plus p)^2 := by
  simp [frameProjector,routeFrame,routeVector,Matrix.mul_apply,Matrix.conjTranspose_apply,
    ←Complex.ofReal_mul,pow_two]

theorem route_actual_symmetric_capacity (j : Nat) (plus : Bool) :
    symmetricCapacity (routeFrame j plus) (cellCount j)=
      1/(cellCount j : ℝ)+Real.sqrt 2*Real.sqrt (routeDispersionSquared j plus) := by
  have hk : (cellCount j : ℝ)≠0 := by exact_mod_cast ne_of_gt (cellCount_pos j)
  have hs : ((cellCount j : ℝ)*2)/(cellCount j : ℝ)=2 := by field_simp [hk]
  simp only [symmetricCapacity,Fintype.card_unique,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,route_frame_diagonal]
  rw [hs]
  congr 2
  congr 1
  unfold routeDispersionSquared
  congr 1
  funext p
  congr 2
  ring

theorem route_capacity_strict (j : Nat) (plus : Bool) (hK : 4≤cellCount j) :
    symmetricCapacity (routeFrame j plus) (cellCount j)≤7/16 := by
  rw [route_actual_symmetric_capacity,actual_route_dispersion_scalar]
  exact route_capacity_strict_bound _ (by exact_mod_cast hK)

theorem route_capacity_vanishing_upper (j : Nat) (plus : Bool) (hK : 4≤cellCount j) :
    symmetricCapacity (routeFrame j plus) (cellCount j)≤4/(cellCount j : ℝ) := by
  rw [route_actual_symmetric_capacity,actual_route_dispersion_scalar]
  exact route_capacity_vanishing_bound _ (by exact_mod_cast hK)

theorem route_cell_card (j : Nat) (r : Fin (cellCount j)) : (routeCell j r).card=2 := by
  simp [routeCell]

theorem route_actual_clipped_capacity (j : Nat) (plus : Bool) :
    localizationIndex (routeSpace j plus) (routeCell j)≤
      min 1 (symmetricCapacity (routeFrame j plus) (cellCount j)) := by
  have hK : 0<Fintype.card (Fin (cellCount j)) := by simpa using cellCount_pos j
  have hN : 0<Fintype.card (Sites j) := by simpa [Sites] using Nat.mul_pos (cellCount_pos j) (by decide : 0<2)
  have hs : Fintype.card (Fin (cellCount j))*2=Fintype.card (Sites j) := by simp [Sites]
  simpa only [Fintype.card_fin,route_frame_space] using
    actual_localization_clipped_capacity (routeFrame j plus) (route_frame_orthonormal j plus)
      (routeCell j) 2 hK hN (route_cell_card j) hs

theorem route_strict_no_needle (j : Nat) (plus : Bool) (hK : 4≤cellCount j)
    (v : Sites j → ℂ) (hv : v∈routeSpace j plus) (hne : v≠0) (r : Fin (cellCount j)) :
    cellEnergy (routeCell j r) v<energy v := by
  have h := (ratio_le_localization _ _ v hv hne r).trans
    ((route_actual_clipped_capacity j plus).trans (min_le_right _ _))
  have hs := route_capacity_strict j plus hK
  exact (div_lt_one (energy_pos hne)).mp (by linarith : cellRatio (routeCell j r) v<1)

end SixBirdsBH.Singularity.Localization
