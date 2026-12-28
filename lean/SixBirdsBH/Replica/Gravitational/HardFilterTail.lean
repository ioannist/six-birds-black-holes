import SixBirdsBH.Replica.Gravitational.HardFilterCoherent

noncomputable section
namespace SixBirdsBH.Replica.Gravitational.HardFilter
open SixBirdsBH.Access.ThermalCoolingHeralded SixBirdsQGGR SixBirdsBH.Replica.Scrambling Filter
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology InnerProductSpace Kronecker
set_option synthInstance.maxSize 1800
set_option maxHeartbeats 1300000
variable {k R K : ℕ}

variable {G : Type} [NormedAddCommGroup G]

def layer (k K : ℕ) : Finset (Occ k) :=
  Finset.univ.map (⟨Subtype.val,Subtype.val_injective⟩ : Box k K ↪ Occ k)

theorem mem_layer (m : Occ k) : m ∈ layer k K ↔ number m ≤ K := by
  constructor
  · intro hm
    obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hm
    rw [← hx]
    exact x.property
  · intro hm
    exact Finset.mem_map.mpr ⟨⟨m,hm⟩,Finset.mem_univ _,rfl⟩

theorem layer_sum (K : ℕ) (f : Occ k → ℝ) :
    ∑ m : Box k K, f m.val = ∑ m ∈ layer k K, f m := by rw [layer,Finset.sum_map]; rfl

def mass (K : ℕ) (X : Occ k → G) := ∑ m : Box k K, ‖X m.val‖^2

theorem mass_le {X : Occ k → G} {s : ℝ} (h : HasSum (fun m => ‖X m‖^2) s) (K : ℕ) :
    mass K X ≤ s := by
  rw [mass,layer_sum K (fun m => ‖X m‖^2)]
  exact sum_le_hasSum _ (fun _ _ => sq_nonneg _) h

theorem exhaust (k : ℕ) : Tendsto (layer k) atTop atTop := by
  rw [tendsto_atTop]
  intro s
  filter_upwards [eventually_ge_atTop (s.sup number)] with j hj
  exact fun m hm => (mem_layer m).mpr ((Finset.le_sup hm).trans hj)

theorem tail {X : Occ k → G} (h : HasSum (fun m => ‖X m‖^2) 1) {δ : ℝ} (hd : 0 < δ) :
    ∃ R : ℕ, 1 - δ^2 < mass R X := by
  have he : Tendsto (fun j => ∑ m ∈ layer k j, ‖X m‖^2) atTop (𝓝 (1:ℝ)) :=
    h.comp (exhaust k)
  obtain ⟨j,hj⟩ := (he.eventually (lt_mem_nhds (show 1-δ^2 < 1 by nlinarith))).exists
  exact ⟨j,by rw [mass,layer_sum j (fun m => ‖X m‖^2)];exact hj⟩

theorem mass_on (X : Occ k → G) (h : R ≤ K) :
    ∑ q : Box k K, (if number q.val ≤ R then ‖X q.val‖^2 else 0) = mass R X := by
  rw [layer_sum K (fun m => if number m ≤ R then ‖X m‖^2 else 0),← Finset.sum_filter,
    mass,layer_sum R (fun m => ‖X m‖^2)]
  congr 1
  ext m
  rw [Finset.mem_filter,mem_layer,mem_layer]
  omega

#print axioms mem_layer
#print axioms layer_sum
#print axioms mass_le
#print axioms exhaust
#print axioms tail
#print axioms mass_on
end SixBirdsBH.Replica.Gravitational.HardFilter
