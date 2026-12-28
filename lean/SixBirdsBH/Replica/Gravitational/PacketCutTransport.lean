import SixBirdsBH.Replica.Gravitational.PacketOccupiedFrame

/-! Transport of the two receiving times from the finite program on
the actual energy-list carrier, including unused basis directions. -/
noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Replica.Gravitational.PacketCircuit
open SixBirdsQGGR Evaporation EulerGaussianReceiver
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1500000

open CanonicalFormationBall CanonicalPacketFrame EulerRayJets Matrix
namespace Realized

abbrev Rack (J : Type) := Body J × Bath
variable {J : Type} [Fintype J] [DecidableEq J]

def seen (j : Stage) : Rack J → Rack J
  | (.inl (.inl i), b) =>
    let z := swapBit j (numerical i) b
    (.inl (.inl (numerical.symm z.1)), z.2)
  | other => other

omit [Fintype J] [DecidableEq J] in
theorem seen_twice (j : Stage) : Function.Involutive (seen (J:=J) j) := by
  rintro ⟨((i|d)|r), b⟩
  · simp only [seen, Equiv.apply_symm_apply]
    cases j <;> simp [swapBit]
  · rfl
  · rfl

def lift (V : CMatrix J Rows) : CMatrix (Rack J) Active :=
  chart V ⊗ₖ (1 : CMatrix Bath Bath)

theorem swap_transport (j : Stage) (V : CMatrix J Rows) :
    basisEncoding (seen (J:=J) j) * lift V = lift V * basisEncoding (visit j) := by
  ext i k
  obtain ⟨t,rfl⟩ := (seen_twice (J:=J) j).surjective i
  rw [basisEncoding_mul_at _ (seen_twice (J:=J) j).injective, mul_basisEncoding]
  rcases t with ⟨((i|d)|u), b⟩ <;> rcases k with ⟨((l|c)|v), z⟩
  · have he : (i = l ∧ b = z) ↔
        (numerical.symm (swapBit j (numerical i) b).1 =
          numerical.symm (swapBit j (numerical l) z).1 ∧
          (swapBit j (numerical i) b).2 = (swapBit j (numerical l) z).2) := by
      have h := (seen_twice (J:=J) j).injective.eq_iff
        (a:=(.inl (.inl i),b)) (b:=(.inl (.inl l),z))
      simpa [seen] using h.symm
    simp [lift,chart,seen,visit,Matrix.one_apply,mul_ite,← ite_and]
    simp only [Equiv.apply_eq_iff_eq] at he
    simp only [and_comm.trans (he.trans and_comm)]
  all_goals simp [lift,chart,seen,visit,Matrix.one_apply]

def fresh (J : Type) (d : Bit) : Rack J := (.inl (.inr d),0,0,0)

omit [Fintype J] in theorem fresh_transport (V : CMatrix J Rows) :
    basisEncoding (fresh J) = lift V * basisEncoding putDiary := by
  ext i j
  rw [mul_basisEncoding]
  rcases i with ⟨a|u,b⟩ <;>
    simp [basisEncoding, fresh, lift,chart,putDiary,Matrix.one_apply,mul_ite,
      ← ite_and,and_comm]

def wide (F : CMatrix J Rows) (x : Draw) (s : Side) (l : List Pulse) :=
  physical s F x l ⊗ₖ (1 : CMatrix Bath Bath)

def openStage (F : CMatrix J Rows) (x : Draw) (p : Program) (j : Stage) :=
  let v := wide F x .frame p.frame
  v * (basisEncoding (seen (J:=J) j) * vᴴ)

def live (F : CMatrix J Rows) (x : Draw) (p : Program) : Bool → CMatrix (Rack J) Bit
  | false => openStage F x p .first * (wide F x .diary p.load * basisEncoding (fresh J))
  | true => openStage F x p .second *
      (openStage F x p .first * (wide F x .diary p.load * basisEncoding (fresh J)))

variable {F V : CMatrix J Rows} {r : R} (hV : IsEncoding V)
    (h : V * squareFrame r = F)
include hV h

theorem wide_transport (s : Side) (x : Draw) (l : List Pulse) :
    wide F x s l * lift V = lift V * ((word s l).keep Bath).run (weighted r x) ∧
    (wide F x s l)ᴴ * lift V = lift V * (((word s l).keep Bath).run (weighted r x))ᴴ := by
  simp only [wide,lift,Circuit.keep,conjTranspose_kronecker,← mul_kronecker_mul,
    word_transport hV h,back_transport hV h,conjTranspose_one,and_self]

theorem stage_transport (x : Draw) (p : Program) (j : Stage) :
    openStage F x p j * lift V = lift V * (p.release j).run (weighted r x) := by
  have hw := wide_transport hV h .frame x p.frame
  unfold openStage
  dsimp only
  rw [Matrix.mul_assoc,Matrix.mul_assoc,hw.2,← Matrix.mul_assoc (basisEncoding _),
    swap_transport,Matrix.mul_assoc (lift V),← Matrix.mul_assoc,hw.1,Matrix.mul_assoc]
  rfl

theorem live_transport (x : Draw) (p : Program) (b : Bool) :
    live F x p b = lift V * (if b then p.late else p.early).run (weighted r x) := by
  have he : live F x p false = lift V * p.early.run (weighted r x) := by
    rw [live,fresh_transport V,← Matrix.mul_assoc (wide _ _ _ _),
      (wide_transport hV h .diary x p.load).1, Matrix.mul_assoc (lift V),
      ← Matrix.mul_assoc, stage_transport hV h, Matrix.mul_assoc]
    rfl
  cases b
  · exact he
  · change openStage F x p .second * live F x p false = lift V * p.late.run (weighted r x)
    rw [he,← Matrix.mul_assoc, stage_transport hV h,Matrix.mul_assoc]
    rfl

#print axioms seen_twice
#print axioms swap_transport
#print axioms fresh_transport
#print axioms wide_transport
#print axioms stage_transport
#print axioms live_transport

end Realized
end SixBirdsBH.Replica.Gravitational.PacketCircuit
