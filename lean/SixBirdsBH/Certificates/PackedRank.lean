import SixBirdsBH.Certificates.PackedBits

namespace SixBirdsBH.Certificates
open SixBirdsBH.Evaporation

/-- Column-by-column packed XOR elimination. Each recursive step removes
one declared column. A pivot is cleared from every row, including itself. -/
def packedRank : ℕ → List ℕ → ℕ
  | 0,_ => 0
  | n+1,rows => match rows.find? (fun r => r.testBit n) with
    | none => packedRank n rows
    | some pivot => packedRank n (rows.map (clearColumn n pivot)) + 1

noncomputable section

def packedRowSpan (width : ℕ) (rows : List ℕ) : Submodule (ZMod 2) (BitVector width) :=
  Submodule.span (ZMod 2) (packedVector width '' {r | r ∈ rows})

theorem packedRow_mem {width row : ℕ} {rows : List ℕ} (h : row ∈ rows) :
    packedVector width row ∈ packedRowSpan width rows :=
  Submodule.subset_span ⟨row,h,rfl⟩

theorem packedRowSpan_extend {n : ℕ} {rows : List ℕ}
    (h : ∀ r ∈ rows,r.testBit n=false) :
    packedRowSpan (n+1) rows = (packedRowSpan n rows).map (extendBits n) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    rw [packedVector_extend (h r hr)]
    exact ⟨packedVector n r,packedRow_mem hr,rfl⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    change extendBits n (packedVector n r) ∈ packedRowSpan (n+1) rows
    rw [← packedVector_extend (h r hr)]
    exact packedRow_mem hr

theorem finrank_extendBits (n : ℕ) (S : Submodule (ZMod 2) (BitVector n)) :
    Module.finrank (ZMod 2) (S.map (extendBits n)) = Module.finrank (ZMod 2) S := by
  apply le_antisymm (Submodule.finrank_map_le _ _)
  have hback : (S.map (extendBits n)).map (dropBits n) = S := by
    rw [← Submodule.map_comp,drop_extendBits]
    simp
  have hle := Submodule.finrank_map_le (dropBits n) (S.map (extendBits n))
  rw [hback] at hle
  exact hle

theorem packedRowSpan_clear (n pivot : ℕ) (rows : List ℕ) (hp : pivot ∈ rows) :
    packedRowSpan (n+1) rows =
      packedRowSpan (n+1) (rows.map (clearColumn n pivot)) ⊔
        Submodule.span (ZMod 2) {packedVector (n+1) pivot} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨r,hr,rfl⟩
    rw [packedVector_recover (n+1) n pivot r]
    apply Submodule.add_mem
    · exact Submodule.mem_sup_left (packedRow_mem (List.mem_map.mpr ⟨r,hr,rfl⟩))
    · apply Submodule.mem_sup_right
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨clearedRow,hmem,rfl⟩
      change clearedRow ∈ rows.map (clearColumn n pivot) at hmem
      obtain ⟨r,hsource,rfl⟩ := List.mem_map.mp hmem
      rw [packedVector_clearColumn]
      exact Submodule.add_mem _ (packedRow_mem hsource) (Submodule.smul_mem _ _ (packedRow_mem hp))
    · apply Submodule.span_le.mpr
      intro v hv
      rw [Set.mem_singleton_iff] at hv
      rw [hv]
      exact packedRow_mem hp

theorem packedRowSpan_rank_pivot (n pivot : ℕ) (rows : List ℕ)
    (hp : pivot ∈ rows) (htop : pivot.testBit n=true) :
    Module.finrank (ZMod 2) (packedRowSpan (n+1) rows) =
      Module.finrank (ZMod 2) (packedRowSpan n (rows.map (clearColumn n pivot))) + 1 := by
  let cleared := rows.map (clearColumn n pivot)
  have hz : ∀ r ∈ cleared,r.testBit n=false := by
    intro r hr
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
    exact clearColumn_zero_top htop r
  have he := packedRowSpan_extend hz
  have hn : packedVector (n+1) pivot ∉ packedRowSpan (n+1) cleared := by
    rw [he]
    rintro ⟨v,_,hv⟩
    have hh := congrFun hv (Fin.last n)
    simpa [packedVector,htop,bitValue] using hh
  have hpne : packedVector (n+1) pivot ≠ 0 := by
    intro h
    have hh := congrFun h (Fin.last n)
    simpa [packedVector,htop,bitValue] using hh
  have hd := Submodule.disjoint_span_singleton_of_notMem hn
  have hr := Submodule.finrank_sup_add_finrank_inf_eq
    (packedRowSpan (n+1) cleared) (Submodule.span (ZMod 2) {packedVector (n+1) pivot})
  rw [hd.eq_bot,finrank_bot,add_zero,finrank_span_singleton hpne] at hr
  rw [packedRowSpan_clear n pivot rows hp]
  change Module.finrank (ZMod 2)
    ↥(packedRowSpan (n+1) cleared ⊔ Submodule.span (ZMod 2) {packedVector (n+1) pivot}) = _
  rw [hr,he,finrank_extendBits]

/-- Soundness of the actual recursive packed elimination routine. The rank
is proved to equal mathematical finrank for every width and integer row list;
no independence, echelon form or claimed rank is an input. -/
theorem packedRank_eq_finrank (width : ℕ) (rows : List ℕ) :
    packedRank width rows = Module.finrank (ZMod 2) (packedRowSpan width rows) := by
  induction width generalizing rows with
  | zero =>
    have h := Submodule.finrank_le (packedRowSpan 0 rows)
    have hz : Module.finrank (ZMod 2) (BitVector 0) = 0 := by simp [BitVector]
    rw [hz] at h
    exact Nat.eq_zero_of_le_zero h |>.symm
  | succ n ih =>
    cases hfind : rows.find? (fun r => r.testBit n) with
    | none =>
      have hz : ∀ r ∈ rows,r.testBit n=false := by
        simpa only [Bool.not_eq_true] using List.find?_eq_none.mp hfind
      rw [packedRank,hfind,ih,packedRowSpan_extend hz,finrank_extendBits]
    | some pivot =>
      rw [packedRank,hfind]
      change packedRank n (rows.map (clearColumn n pivot)) + 1 = _
      rw [ih,packedRowSpan_rank_pivot n pivot rows
        (List.mem_of_find?_eq_some hfind) (List.find?_some (p := fun r : ℕ => r.testBit n) hfind)]

end
end SixBirdsBH.Certificates
