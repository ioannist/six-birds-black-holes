import SixBirdsBH.Singularity.FormationDerivative

noncomputable section
namespace SixBirdsBH.Singularity.Formation
open scoped NNReal Topology
open Filter Set
set_option maxHeartbeats 1300000

namespace Plant

def Strip (p : Plant) (d : ℝ) (u F : ℝ → ℝ) (v : ℝ) : Prop :=
  F v ∈ Ioo (0 : ℝ) 1 ∧ u v ∈ Ioo (99/50:ℝ) (101/50) ∧
    ∀ r ∈ window, 0 < p.B (v,r)*p.C d (v,r)/2 ∧ jordanIngoingAreaRate F v r < 0 ∧
      (jordanOutgoingAreaRate F v r (p.B (v,r)) (p.C d (v,r)) < 0 ↔ r < u v) ∧
      (jordanOutgoingAreaRate F v r (p.B (v,r)) (p.C d (v,r)) = 0 ↔ r = u v) ∧
      (0 < jordanOutgoingAreaRate F v r (p.B (v,r)) (p.C d (v,r)) ↔ u v < r)

structure Hit (p : Plant) (c K d : ℝ) (u : ℝ → ℝ) : Prop where
  inside : d ∈ Ioo (c*p.a) (K*p.a)
  track : p.Track d u
  matched : u p.mark = 2*p.B (p.mark,u p.mark)
  band : u p.mark ∈ Ioo (99/50:ℝ) (101/50)
  reserve : ∀ r ∈ window, 0 < p.B (p.mark,r) ∧ 0 < p.C d (p.mark,r) ∧
    ∃ z, 1/20 < z ∧ HasDerivAt (fun x => p.B (p.mark,x)*p.C d (p.mark,x)/x) z r
  deficit : p.B (p.mark,u p.mark) ∈ Ioo (0:ℝ) 1

variable {p : Plant} {c K d : ℝ} {u F : ℝ → ℝ}

theorem hit (s : Stock p) (b : Blend p) (f : Family p) (g : Front p) (a : Pad p)
    (j : Chart p) (h : s.Ready f c K) : ∃ d u, p.Hit c K d u := by
  have h' := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ht,he⟩ := h'
  obtain ⟨d,hd,u,h₁,h₂,h₃⟩ := selected f (s.setting b f g h) g j ht he a.lapse
  have hp (x : ℝ) (hx : x ∈ window) : 0 < p.B (p.mark,x) := by
    linarith [(a.lapse _ hx).1]
  have hw : u p.mark ∈ window := Ioo_subset_Icc_self h₃
  refine ⟨d,u,hd,h₁,h₂,h₃,fun r hr => ⟨hp r hr,?_⟩,hp _ hw,(a.lapse _ hw).2⟩
  exact s.optical b f g a h hr (Or.inl (Ioo_subset_Icc_self hd))

namespace Hit
variable (w : p.Hit c K d u)
include w

theorem clear (j : Chart p) : ∀ᶠ v in 𝓝 p.mark,
    u v ∈ Ioo (99/50:ℝ) (101/50) ∧ ∀ r ∈ window,
      0 < p.B (v,r) ∧ 0 < p.C d (v,r) ∧ 1/20 < j.D d (v,r) := by
  let G := {q : ℝ × ℝ | 0 < p.B q ∧ 0 < p.C d q ∧ 1/20 < j.D d q}
  have ho : IsOpen G := (isOpen_lt continuous_const j.B).inter
    ((isOpen_lt continuous_const (j.C d)).inter (isOpen_lt continuous_const (j.continuous_D d)))
  have ht : ({p.mark}:Set ℝ) ×ˢ window ⊆ G := by
    rintro ⟨v,r⟩ ⟨hv,hr⟩
    have hh : v = p.mark := hv
    subst v
    obtain ⟨hb,hc,z,hz,hz'⟩ := w.reserve _ hr
    exact ⟨hb,hc,(hz'.unique (j.derivative_D d p.mark hr)) ▸ hz⟩
  obtain ⟨V,U,o,_,hV,hU,hG⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc ho ht
  have h := w.track.2.1.continuous.continuousAt (x:=p.mark)
  filter_upwards [o.mem_nhds (hV (by simp)),h.preimage_mem_nhds (isOpen_Ioo.mem_nhds w.band)]
    with v hv hu
  exact ⟨hu,fun _ hr => hG ⟨hv,hU hr⟩⟩

end Hit
end Plant

#print axioms Plant.hit
#print axioms Plant.Hit.clear
end SixBirdsBH.Singularity.Formation
