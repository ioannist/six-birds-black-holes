import SixBirdsBH.Closure.Smoothness.RetimedExchange

noncomputable section
namespace SixBirdsBH.Closure.Smoothness.NarrowStation
set_option maxHeartbeats 1100000
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (skew : ∀ x y, B x y = -B y x)
variable {x y v w t z : E} {r : ℝ} {S : Submodule ℝ E}

variable {Q P q p : E}

/-- Use both signed strengths of magnitude at most one. -/
def execute (Q P : E) : List (Move E) → E → E
  | [], x => x
  | a::l, x => execute Q P l (loop B Q P a.1 1 (a.2/2) x)

def mounted (Q P q p : E) (l : List (Move E)) (x : E) :=
  exchange B Q P q p (execute B Q P l x)

include skew in
theorem faithful (hm : B Q P = 1) (hu : ∀ z ∈ S, B z Q = 0)
    (hd : ∀ z ∈ S, B z P = 0) (l : List (Move E)) (h : ∀ a ∈ l, localMove S a) :
    execute B Q P l = play B l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hz := (h a (by simp)).1
    have hh := closed B skew hm (show B Q a.1 = 0 by rw [skew,hu _ hz,neg_zero])
      (show B P a.1 = 0 by rw [skew,hd _ hz,neg_zero])
    funext x
    rw [execute,play,hh,show 2*1*(a.2/2) = a.2 by ring,
      ih (fun q hq => h q (List.mem_cons_of_mem _ hq))]

include skew in
theorem literal (hv : v ∈ S) (hw : w ∈ S) (hq : q ∈ S) (hp : p ∈ S)
    (hu : ∀ z ∈ S, B z Q = 0) (hd : ∀ z ∈ S, B z P = 0)
    (hm : B Q P = 1) (ha : B v w = 1) (hb : B q p = 1) :
    ∃ l : List (Move E), 4*l.length ≤ 16 ∧
      (∀ a ∈ l, a.1 ∈ S ∧ |a.2/2| ≤ 1) ∧
      mounted B Q P q p l v = Q ∧ mounted B Q P q p l w = P ∧
      mounted B Q P q p l Q = q ∧ mounted B Q P q p l P = p ∧
      Set.image (mounted B Q P q p l) {x | remote B v w Q P x} =
        {x | remote B q p Q P x} := by
  have hh : Station B Q P q p := ⟨hm,hb,by rw [skew,hu _ hq,neg_zero],
    by rw [skew,hu _ hp,neg_zero],by rw [skew,hd _ hq,neg_zero],by rw [skew,hd _ hp,neg_zero]⟩
  obtain ⟨l,hl,hr,hf,hg⟩ := align B skew hv hw hq hp ha hb
  have he (x : E) : mounted B Q P q p l x = exchange B Q P q p (play B l x) := by
    rw [mounted,faithful B skew hm hu hd l hr]
  obtain ⟨a,b,c,d⟩ := exchanges B skew hh
  refine ⟨l,hl,?_,by rw [he,hf,c],by rw [he,hg,d],
    by rw [he,unmoved B l hr hu,a],by rw [he,unmoved B l hr hd,b],?_⟩
  · intro j hj
    have h := hr j hj
    refine ⟨h.1,?_⟩
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [h.2]
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hr' := (map_remote B skew l hr hu hd hf hg).mpr hx
      rw [he,remote_fixed B hr']
      exact hr'
    · intro hy
      have h := (map_remote B skew (x:=play B (reverse l) y) l hr hu hd hf hg)
      rw [onto B skew] at h
      exact ⟨_,h.mp hy,by rw [he,onto B skew,remote_fixed B hy]⟩

#print axioms faithful
#print axioms literal
end SixBirdsBH.Closure.Smoothness.NarrowStation
