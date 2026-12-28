import SixBirdsBH.Replica.Gravitational.PacketSlot
/-! Genuine finite-duration schedules. Each constructor consumes a whole
slot, with the physical Schrödinger derivative, shared endpoints and
a uniform price for the scalar drive. -/
noncomputable section
open scoped Matrix Kronecker
namespace SixBirdsBH.Replica.Gravitational.PacketCircuit
open SixBirdsQGGR Evaporation EulerGaussianReceiver
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1500000


open CanonicalFormationBall CanonicalPacketFrame EulerRayJets Matrix
open scoped Matrix.Norms.L2Operator
namespace Realized

variable {J : Type} [Fintype J] [DecidableEq J]

structure Stroke (J : Type) where
  K : CMatrix J J
  herm : K.IsHermitian
  area : ℝ

def strokeProduct : List (Stroke J) → CMatrix J J
  | [] => 1
  | e :: l => strokeProduct l * evolve e.K e.area

def Stroke.back (e : Stroke J) : Stroke J := ⟨e.K,e.herm,-e.area⟩
def invert (l : List (Stroke J)) := l.reverse.map Stroke.back

theorem then_product (u v : List (Stroke J)) :
    strokeProduct (u ++ v) = strokeProduct v * strokeProduct u := by
  induction u with
  | nil => simp [strokeProduct]
  | cons e u ih => simp only [List.cons_append,strokeProduct,ih,Matrix.mul_assoc]

theorem back_product (l : List (Stroke J)) :
    strokeProduct (invert l) = (strokeProduct l)ᴴ := by
  induction l with
  | nil => simp [invert,strokeProduct]
  | cons e l ih =>
    have he : evolve e.K (-e.area) = (evolve e.K e.area)ᴴ := by
      simp [evolve,← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,e.herm.eq]
    rw [show invert (e::l) = invert l ++ [e.back] by simp [invert],then_product,ih]
    simp only [strokeProduct,Matrix.one_mul,Stroke.back,he,Matrix.conjTranspose_mul]

def Tracked (H : CMatrix J J) (e : Stroke J) (s h B : ℝ) (A : CMatrix J J) : Prop :=
  ∃ W : ℝ → CMatrix J J, ∃ a : ℝ → ℝ,
    W s = 1 ∧ W (s+h) = A ∧ ContDiff ℝ (⊤ : ℕ∞) a ∧ a s = 0 ∧ a (s+h) = e.area ∧
    ∀ t : ℝ, ((t ≤ s ∨ s+h ≤ t) → deriv a t = 0) ∧
      |deriv a t| ≤ B * |e.area| / h ∧
      HasDerivAt W ((gen H + evolve H t * (deriv a t • gen e.K) *
        (evolve H t)ᴴ) * W t) t

inductive Runs (H : CMatrix J J) (h B : ℝ) :
    ℝ → List (Stroke J) → ℝ → CMatrix J J → Prop
  | done (s) : Runs H h B s [] s 1
  | next {s t e l A D} : Tracked H e s h B A →
      Runs H h B (s+h) l t D → Runs H h B s (e::l) t (D*A)

def Rate (B : ℝ) := ∀ (s a t h : ℝ), 0 < h →
    |deriv (ramp s h a) t| ≤ B * |a| / h

theorem forward_unitary (H : CMatrix J J) (hH : H.IsHermitian) (s : ℝ) :
    evolve H s * (evolve H s)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp
    (Matrix.mem_unitaryGroup_iff'.mpr (evolve_unitary H hH s))

theorem tracked_slot {h B : ℝ} (hh : 0 < h) (hB : Rate B)
    (H : CMatrix J J) (hH : H.IsHermitian) (e : Stroke J) (s : ℝ) :
    Tracked H e s h B
      (evolve H (s+h) * evolve e.K e.area * (evolve H s)ᴴ) := by
  let a := ramp s h e.area
  have ⟨hf,hl⟩ := endpoints hh s e.area
  refine ⟨fun t => evolve H t * evolve e.K (a t) * (evolve H s)ᴴ,a,
    ?_,?_,shape _ _ _,hf,hl,fun t => ⟨off_slot hh s _ t,hB _ _ _ _ hh,?_⟩⟩
  · have h0 : evolve e.K 0 = 1 := by simp [evolve]
    dsimp only [a]
    rw [hf,h0,mul_one,forward_unitary H hH]
  · dsimp only [a]
    rw [hl]
  · exact driven H e.K hH a s t _ ((rise s h e.area t).differentiableAt.hasDerivAt)

theorem run_slots {h B : ℝ} (hh : 0 < h) (hB : Rate B)
    (H : CMatrix J J) (hH : H.IsHermitian) (l : List (Stroke J)) (s : ℝ) :
    Runs H h B s l (s+l.length*h)
      (evolve H (s+l.length*h) * strokeProduct l * (evolve H s)ᴴ) := by
  induction l generalizing s with
  | nil =>
    simp only [List.length_nil,Nat.cast_zero,zero_mul,add_zero,strokeProduct,Matrix.mul_one,
      forward_unitary H hH]
    exact .done _
  | cons e l ih =>
    have ht : s + ((e::l).length : ℝ)*h = (s+h) + l.length*h := by
      rw [List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
    rw [ht,strokeProduct,← splice H hH _ _ s (s+h)]
    exact .next (tracked_slot hh hB H hH e s) (ih (s+h))

def waitSlot (J : Type) : Stroke J := ⟨0,by simp [Matrix.IsHermitian],0⟩
def width (δ : ℝ) (n : ℕ) := δ / (n+1 : ℝ)

def Fits (H : CMatrix J J) (B s δ : ℝ) (l : List (Stroke J)) (A : CMatrix J J) :=
  0 < width δ l.length ∧ Runs H (width δ l.length) B s (waitSlot J::l) (s+δ) A

theorem within {B δ : ℝ} (hB : Rate B) (hd : 0 < δ)
    (H : CMatrix J J) (hH : H.IsHermitian) (s : ℝ) (l : List (Stroke J)) :
    Fits H B s δ l (evolve H (s+δ) * strokeProduct l * (evolve H s)ᴴ) := by
  have hh : 0 < width δ l.length := by unfold width; positivity
  have hu := run_slots hh hB H hH (waitSlot J::l) s
  have he : ((waitSlot J::l).length : ℝ)*width δ l.length = δ := by
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,width,mul_div_cancel₀ _ (by positivity)]
  have hw : evolve (waitSlot J).K (waitSlot J).area = 1 := by simp [waitSlot,evolve]
  rw [he,strokeProduct,hw,Matrix.mul_one] at hu
  exact ⟨hh,hu⟩

#print axioms then_product
#print axioms back_product
#print axioms forward_unitary
#print axioms tracked_slot
#print axioms run_slots
#print axioms within

end Realized
end SixBirdsBH.Replica.Gravitational.PacketCircuit
