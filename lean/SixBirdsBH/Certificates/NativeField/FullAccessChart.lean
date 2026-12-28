import SixBirdsBH.Decoding.RuntimeInput.Numeric

/-! Proof equations for the existing full original N5 sorted chart.  The
order is earned from its order embedding, not supplied as a successful list.
These equations replace reduction through the noncomputable inverse chart;
they do not replace the selected order, axes, circuit or source. -/
noncomputable section
namespace SixBirdsBH.Certificates.NativeField.SourceOutput
open SixBirdsBH.Evaporation SixBirdsBH.Recovery SixBirdsBH.Decoding
open SixBirdsBH.Evaporation.GeometricFrontier
open SixBirdsBH.Decoding.LiteralChart SixBirdsBH.Decoding.RuntimeInput
open SixBirdsBH.Decoding.PartialCut SixBirdsBH.Decoding.LiteralNative

private abbrev roleAt : Fin 5 → OriginalP5 :=
  ![.inl 0, .inr (.inl 0), .inr (.inr 0), .inr (.inr 1), .inr (.inr 2)]

private theorem roleAt_forward (i : Fin 5) : originalOrder5 (roleAt i) = i := by
  fin_cases i <;> rfl

theorem full_mappedSet :
    mappedSet originalOrder5 (Finset.univ : Finset OriginalP5) = Finset.univ := by
  ext q
  simp only [mappedSet_mem, Finset.mem_univ]

/-- The actual sorted finite-set enumeration is the increasing identity on
all five numeric physical wires.  No inverse is evaluated in this proof. -/
private theorem full_selectedOrder_value (i : Fin 5) :
    (selectedOrder (mappedSet originalOrder5 (Finset.univ : Finset OriginalP5)) i).val = i := by
  have hc : (mappedSet originalOrder5 (Finset.univ : Finset OriginalP5)).card = 5 := by
    rw [full_mappedSet]
    simp
  have hid : (fun j : Fin 5 => j) =
      (mappedSet originalOrder5 (Finset.univ : Finset OriginalP5)).orderEmbOfFin hc :=
    Finset.orderEmbOfFin_unique hc (fun j => by rw [full_mappedSet]; simp) strictMono_id
  change (mappedSet originalOrder5 (Finset.univ : Finset OriginalP5)).orderEmbOfFin rfl i = i
  exact (congrFun hid i).symm

/-- All five inverse images of the ORIGINAL full-access chart, in actual
D/F/Z order.  The apparent lookup is the finite role chart proved above. -/
theorem full_local_inverse (i : Fin 5) :
    ((originalLocalChart originalOrder5 (Finset.univ : Finset OriginalP5)).symm i).val =
      roleAt i := by
  apply originalOrder5.injective
  change originalOrder5 (originalOrder5.symm
      ((selectedOrder (mappedSet originalOrder5 (Finset.univ : Finset OriginalP5)) i).val)) =
    originalOrder5 (roleAt i)
  rw [Equiv.apply_symm_apply, full_selectedOrder_value, roleAt_forward]

/-- The forward local chart is the actual physical role number.  It is
derived from the proved inverse law, not by reducing selectedOrder.symm. -/
theorem full_local_forward (q : Selected (Finset.univ : Finset OriginalP5)) :
    originalLocalChart originalOrder5 (Finset.univ : Finset OriginalP5) q =
      originalOrder5 q.val := by
  apply (originalLocalChart originalOrder5 (Finset.univ : Finset OriginalP5)).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  rw [full_local_inverse]
  apply originalOrder5.injective
  rw [roleAt_forward]

/-- The complete ascending list of the very same Selected subtype. -/
theorem full_ascending :
    originalAscending originalOrder5 (Finset.univ : Finset OriginalP5) =
      [⟨.inl 0, by simp⟩, ⟨.inr (.inl 0), by simp⟩,
       ⟨.inr (.inr 0), by simp⟩, ⟨.inr (.inr 1), by simp⟩,
       ⟨.inr (.inr 2), by simp⟩] := by
  let e := originalLocalChart originalOrder5 (Finset.univ : Finset OriginalP5)
  have h (i : Fin 5) : e.symm i = ⟨roleAt i, by simp⟩ :=
    Subtype.ext (full_local_inverse i)
  change [e.symm (0 : Fin 5), e.symm (1 : Fin 5), e.symm (2 : Fin 5), e.symm (3 : Fin 5), e.symm (4 : Fin 5)] =
    [⟨roleAt 0, by simp⟩, ⟨roleAt 1, by simp⟩, ⟨roleAt 2, by simp⟩,
     ⟨roleAt 3, by simp⟩, ⟨roleAt 4, by simp⟩]
  rw [h 0, h 1, h 2, h 3, h 4]

/-- Actual numeric local old wires: physical0..4 remain low and unchanged. -/
theorem full_numeric_inl (q : Selected (Finset.univ : Finset OriginalP5)) :
    original5LocalNumeric (Finset.univ : Finset OriginalP5) (.inl q) =
      (⟨(originalOrder5 q.val).val, by omega⟩ : Fin 6) := by
  apply Fin.ext
  change (originalLocalChart originalOrder5 (Finset.univ : Finset OriginalP5) q).val =
    (originalOrder5 q.val).val
  exact congrArg Fin.val (full_local_forward q)

/-- The same chart places the one paid fresh at local HIGH wire5. -/
theorem full_numeric_fresh :
    original5LocalNumeric (Finset.univ : Finset OriginalP5) (.inr ()) = (5 : Fin 6) := by
  rfl

/-- Signed full-access axes retain the physical phase and actual role bits.
Instantiate p with suppliedPhysical(S.compiled c.val) before comparing the
frozen imported field axis; no source or successful-axis equation is assumed. -/
theorem full_access_signed_bits (p : Pauli OriginalP5) :
    let q := (accessPauli (Finset.univ : Finset OriginalP5) p).relabel
      (originalLocalChart originalOrder5 (Finset.univ : Finset OriginalP5))
    q.phaseIndex = p.phaseIndex ∧
      (∀ i : Fin 5, q.x i = p.x (roleAt i)) ∧
      (∀ i : Fin 5, q.z i = p.z (roleAt i)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i
    change p.x (((originalLocalChart originalOrder5
      (Finset.univ : Finset OriginalP5)).symm i).val) = p.x (roleAt i)
    rw [full_local_inverse]
  · intro i
    change p.z (((originalLocalChart originalOrder5
      (Finset.univ : Finset OriginalP5)).symm i).val) = p.z (roleAt i)
    rw [full_local_inverse]

end SixBirdsBH.Certificates.NativeField.SourceOutput
