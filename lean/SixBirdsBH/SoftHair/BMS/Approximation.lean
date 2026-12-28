import SixBirdsBH.SoftHair.BMS.Sphere
import SixBirdsBH.SoftHair.BMS.Window

/-! Uniform angular and growing-window return to actual real
supertranslations on S². The finite cyclic law is exact, whereas its centered
real decoder is additive only on the proved bounded no-wrap domain. All
limits below use uniform convergence, including for every physical smooth
parameter through the explicit smooth-to-continuous inclusion. Finite
nearest-sample fields need not be smooth or continuous themselves. -/
noncomputable section
open Filter Topology

namespace SixBirdsBH.SoftHair.BMS

def sampleField (j : ℕ) (f : Sphere → ℝ) : Edge j → ℝ := fun i => f i.val

def rotateSignal (j : ℕ) (a : Edge j → ℝ) : Edge j → ℝ := fun i => a (sigma j i)

/-- Symmetrization avoids requiring an equivariant choice among nearest
sample ties, while retaining the same angular approximation bound. -/
def reconstruct (j : ℕ) (a : Edge j → ℝ) (x : Sphere) : ℝ :=
  (a (nearest j x)+a (sigma j (nearest j (sphereHalfTurn x))))/2

/-- At a sample itself the nearest point is uniquely that actual point. -/
theorem nearest_sample (j : ℕ) (i : Edge j) : nearest j i.val = i := by
  have h : dist i.val (nearest j i.val).val ≤ 0 := by
    simpa using nearest_min j i.val i
  exact Subtype.ext (dist_le_zero.mp h).symm

theorem reconstruct_sample (j : ℕ) (a : Edge j → ℝ) (i : Edge j) :
    reconstruct j a i.val = a i := by
  rw [reconstruct,nearest_sample,← sigma_apply j i,nearest_sample,sigma_involutive]
  ring

theorem sampleField_rotation (j : ℕ) (f : Supertranslation) :
    sampleField j (rotateParameter f) = rotateSignal j (sampleField j f) := rfl

theorem reconstruct_rotation (j : ℕ) (a : Edge j → ℝ) (x : Sphere) :
    reconstruct j (rotateSignal j a) x = reconstruct j a (sphereHalfTurn x) := by
  simp only [reconstruct,rotateSignal,
    sigma_involutive j (nearest j (sphereHalfTurn x)),sphereHalfTurn_involutive x]
  ring

theorem reconstruct_add (j : ℕ) (a b : Edge j → ℝ) (x : Sphere) :
    reconstruct j (a+b) x = reconstruct j a x+reconstruct j b x := by
  simp [reconstruct]
  ring

theorem reconstruct_neg (j : ℕ) (a : Edge j → ℝ) (x : Sphere) :
    reconstruct j (-a) x = -reconstruct j a x := by
  simp [reconstruct]
  ring

theorem real_average_error {a b z E : ℝ} (ha : |a-z| ≤ E) (hb : |b-z| ≤ E) :
    |(a+b)/2-z| ≤ E := by
  have he : (a+b)/2-z = ((a-z)+(b-z))/2 := by ring
  rw [he,abs_div]
  norm_num
  have h := abs_add_le (a-z) (b-z)
  linarith

/-- Quantization error plus angular modulus, with both actual nearest
sample distances earned by the sphere construction. -/
theorem reconstruct_error (j : ℕ) (a : Edge j → ℝ) (f : Sphere → ℝ) (e η : ℝ)
    (ha : ∀ i, |a i-f i.val| ≤ e)
    (hf : ∀ x y : Sphere, dist x y < angularMesh j → |f y-f x| ≤ η) (x : Sphere) :
    |reconstruct j a x-f x| ≤ e+η := by
  have hnear (i : Edge j) (hi : dist x i.val < angularMesh j) : |a i-f x| ≤ e+η := by
    calc
      _ = |(a i-f i.val)+(f i.val-f x)| := by congr 1; ring
      _ ≤ |a i-f i.val|+|f i.val-f x| := abs_add_le _ _
      _ ≤ e+η := add_le_add (ha i) (hf x i.val hi)
  exact real_average_error
    (hnear (nearest j x) (nearest_dist_lt j x))
    (hnear (sigma j (nearest j (sphereHalfTurn x))) (reflected_nearest_dist_lt j x))

/-- The actual angular discretization converges uniformly on the compact
sphere, independently of cyclic quantization. -/
theorem angular_uniform_return (f : Supertranslation) :
    TendstoUniformly (fun j x => reconstruct j (sampleField j f) x) f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hf⟩ := f.uniform_continuity (ε/2) (by linarith)
  filter_upwards [angularMesh_limit.eventually (eventually_lt_nhds hδ)] with j hj
  intro x
  have hmod : ∀ y z : Sphere, dist y z < angularMesh j → |f z-f y| ≤ ε/2 := by
    intro y z hyz
    have h := (hf (hyz.trans hj)).le
    simpa only [Real.dist_eq,abs_sub_comm] using h
  have h := reconstruct_error j (sampleField j f) f 0 (ε/2)
    (fun i => by simp [sampleField]) hmod x
  have he : |reconstruct j (sampleField j f) x-f x| < ε := by linarith
  simpa only [Real.dist_eq,abs_sub_comm] using he

abbrev FiniteField (j : ℕ) := Edge j → ZMod (Window.period j)

def encodeField (j : ℕ) (f : Supertranslation) : FiniteField j :=
  fun i => Window.encode j (f i.val)

def decodeField (j : ℕ) (a : FiniteField j) : Edge j → ℝ :=
  fun i => Window.decode j (a i)

def decodedParameter (j : ℕ) (a : FiniteField j) (x : Sphere) : ℝ :=
  reconstruct j (decodeField j a) x

def quantizedParameter (j : ℕ) (f : Supertranslation) (x : Sphere) : ℝ :=
  decodedParameter j (encodeField j f) x

theorem decodedParameter_sample (j : ℕ) (a : FiniteField j) (i : Edge j) :
    decodedParameter j a i.val = Window.decode j (a i) :=
  reconstruct_sample j (decodeField j a) i

theorem encodeField_rotation (j : ℕ) (f : Supertranslation) :
    encodeField j (rotateParameter f) = (fun i => encodeField j f (sigma j i)) := rfl

theorem decodedParameter_rotation (j : ℕ) (a : FiniteField j) (x : Sphere) :
    decodedParameter j (fun i => a (sigma j i)) x =
      decodedParameter j a (sphereHalfTurn x) :=
  reconstruct_rotation j (decodeField j a) x

/-- Exact half-turn compatibility holds even before any no-wrap or limiting
argument, since scalar quantization is applied identically at every sample. -/
theorem quantizedParameter_rotation (j : ℕ) (f : Supertranslation) (x : Sphere) :
    quantizedParameter j (rotateParameter f) x =
      quantizedParameter j f (sphereHalfTurn x) := by
  rw [quantizedParameter,encodeField_rotation,decodedParameter_rotation]
  rfl

theorem angularMesh_eq_step (j : ℕ) : angularMesh j = Window.step j := by
  simp [angularMesh,Window.step,Window.scale]

/-- Actual cyclic decoding error on every spherical sample, uniformly in
the index, under the earned amplitude guard. -/
theorem decodeField_error (j : ℕ) (f : Supertranslation) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ x, |f x| ≤ B) (guard : B+3 ≤ (Window.scale j : ℝ)) (i : Edge j) :
    |decodeField j (encodeField j f) i-f i.val| ≤ Window.step j :=
  Window.encode_error j (f i.val) B hB (hf i.val) guard

theorem quantizedParameter_error (j : ℕ) (f : Supertranslation) (B η : ℝ)
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B)
    (guard : B+3 ≤ (Window.scale j : ℝ))
    (hmod : ∀ x y : Sphere, dist x y < angularMesh j → |f y-f x| ≤ η) (x : Sphere) :
    |quantizedParameter j f x-f x| ≤ Window.step j+η :=
  reconstruct_error j _ f _ η (decodeField_error j f B hB hf guard) hmod x

/-- The actual finite cyclic family returns every continuous spherical
supertranslation uniformly. Its window is fixed independently of f. -/
theorem quantized_uniform_return (f : Supertranslation) :
    TendstoUniformly (fun j x => quantizedParameter j f x) f atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,huc⟩ := f.uniform_continuity (ε/2) (by linarith)
  have hb : ∀ x : Sphere, |f x| ≤ ‖f‖ := by
    intro x
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x
  filter_upwards [angularMesh_limit.eventually (eventually_lt_nhds hδ),
    Window.step_limit.eventually (eventually_lt_nhds (show 0 < ε/2 by linarith)),
    Window.eventual_guard ‖f‖] with j hj hstep hguard
  intro x
  have hmod : ∀ y z : Sphere, dist y z < angularMesh j → |f z-f y| ≤ ε/2 := by
    intro y z hyz
    simpa only [Real.dist_eq,abs_sub_comm] using (huc (hyz.trans hj)).le
  have he := quantizedParameter_error j f ‖f‖ (ε/2) (norm_nonneg f) hb hguard hmod x
  have herr : |quantizedParameter j f x-f x| < ε := by linarith
  simpa only [Real.dist_eq,abs_sub_comm] using herr

/-- The physical smooth domain is genuinely included in the proved return,
with no substitution of an arbitrary finite graph for S². -/
theorem smooth_supertranslation_return (f : SmoothSupertranslation) :
    TendstoUniformly (fun j x => quantizedParameter j (smoothToContinuous f) x) f.val atTop :=
  quantized_uniform_return (smoothToContinuous f)

/-- Exact finite addition returns real addition only on this explicit local
bounded-amplitude domain; there is no global finite-group→ℝ homomorphism. -/
theorem decoded_add_exact (j : ℕ) (f g : Supertranslation) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B) (hg : ∀ x, |g x| ≤ B)
    (guard : 2*B+3 ≤ (Window.scale j : ℝ)) (x : Sphere) :
    decodedParameter j (encodeField j f+encodeField j g) x =
      quantizedParameter j f x+quantizedParameter j g x := by
  have hd : decodeField j (encodeField j f+encodeField j g) =
      decodeField j (encodeField j f)+decodeField j (encodeField j g) := by
    funext i
    exact Window.add_encode_exact j (f i.val) (g i.val) B hB (hf i.val) (hg i.val) guard
  change reconstruct j (decodeField j (encodeField j f+encodeField j g)) x =
    reconstruct j (decodeField j (encodeField j f)) x+
      reconstruct j (decodeField j (encodeField j g)) x
  rw [hd,reconstruct_add]

theorem decoded_neg_exact (j : ℕ) (f : Supertranslation) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B)
    (guard : B+3 ≤ (Window.scale j : ℝ)) (x : Sphere) :
    decodedParameter j (-encodeField j f) x = -quantizedParameter j f x := by
  have hd : decodeField j (-encodeField j f) = -decodeField j (encodeField j f) := by
    funext i
    exact Window.neg_encode_exact j (f i.val) B hB (hf i.val) guard
  change reconstruct j (decodeField j (-encodeField j f)) x =
    -reconstruct j (decodeField j (encodeField j f)) x
  rw [hd,reconstruct_neg]

theorem eventually_decoded_add_exact (f g : Supertranslation) :
    ∀ᶠ j in atTop, ∀ x,
      decodedParameter j (encodeField j f+encodeField j g) x =
        quantizedParameter j f x+quantizedParameter j g x := by
  let B : ℝ := ‖f‖+‖g‖
  have hB : 0 ≤ B := add_nonneg (norm_nonneg f) (norm_nonneg g)
  have hf : ∀ x : Sphere, |f x| ≤ B := by
    intro x
    have h := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h
    dsimp [B]
    linarith [norm_nonneg g]
  have hg : ∀ x : Sphere, |g x| ≤ B := by
    intro x
    have h := g.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at h
    dsimp [B]
    linarith [norm_nonneg f]
  filter_upwards [Window.eventual_guard (2*B)] with j hj
  exact decoded_add_exact j f g B hB hf hg hj

theorem eventually_decoded_neg_exact (f : Supertranslation) :
    ∀ᶠ j in atTop, ∀ x,
      decodedParameter j (-encodeField j f) x = -quantizedParameter j f x := by
  filter_upwards [Window.eventual_guard ‖f‖] with j hj
  apply decoded_neg_exact j f ‖f‖ (norm_nonneg f) _ hj
  intro x
  simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x

/-- Local bounded no-wrap plus uniform quantization gives the actual
composition law of real supertranslations in the declared limit. -/
theorem decoded_add_uniform_return (f g : Supertranslation) :
    TendstoUniformly
      (fun j x => decodedParameter j (encodeField j f+encodeField j g) x) (f+g) atTop := by
  have heq : (fun j x => decodedParameter j (encodeField j f+encodeField j g) x) =ᶠ[atTop]
      (fun j x => quantizedParameter j f x+quantizedParameter j g x) :=
    (eventually_decoded_add_exact f g).mono (fun j hj => funext hj)
  apply (tendstoUniformly_congr heq).mpr
  exact (quantized_uniform_return f).add (quantized_uniform_return g)

theorem decoded_neg_uniform_return (f : Supertranslation) :
    TendstoUniformly (fun j x => decodedParameter j (-encodeField j f) x) (-f) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [eventually_decoded_neg_exact f,
    Metric.tendstoUniformly_iff.mp (quantized_uniform_return f) ε hε] with j hneg hj
  intro x
  rw [hneg x]
  simpa only [ContinuousMap.neg_apply,Pi.neg_apply,dist_neg_neg] using hj x

/-- The SAME finite memory translation a+C returns the physical vacuum
shift C↦C+f, including arbitrary fixed smooth fields through their inclusion. -/
theorem decoded_vacuum_action_return (f C : Supertranslation) :
    TendstoUniformly
      (fun j x => decodedParameter j (encodeField j f+encodeField j C) x)
      (vacuumShift f C) atTop := by
  have he : vacuumShift f C = f+C := by simp [vacuumShift,add_comm]
  rw [he]
  exact decoded_add_uniform_return f C

/-- Decoding the finite translation action on retarded time. The angular
coordinate is exactly retained. -/
def decodedNullShift (j : ℕ) (a : FiniteField j) (x : ℝ × Sphere) : ℝ × Sphere :=
  (x.1+decodedParameter j a x.2,x.2)

theorem decodedNullShift_angle (j : ℕ) (a : FiniteField j) (x : ℝ × Sphere) :
    (decodedNullShift j a x).2 = x.2 := rfl

theorem decodedNullShift_rotation (j : ℕ) (a : FiniteField j) (x : ℝ × Sphere) :
    rotateNull (decodedNullShift j (fun i => a (sigma j i)) x) =
      decodedNullShift j a (rotateNull x) := by
  apply Prod.ext
  · simp only [rotateNull,decodedNullShift,decodedParameter_rotation]
  · rfl

theorem decoded_action_uniform_return (f : Supertranslation) :
    TendstoUniformly
      (fun (j : ℕ) (x : ℝ × Sphere) => (decodedNullShift j (encodeField j f) x).1)
      (fun x => (nullShift f x).1) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (quantized_uniform_return f) ε hε] with j hj
  intro x
  simpa only [decodedNullShift,nullShift,quantizedParameter,dist_add_left] using hj x.2

theorem decoded_composition_action_return (f g : Supertranslation) :
    TendstoUniformly
      (fun (j : ℕ) (x : ℝ × Sphere) =>
        (decodedNullShift j (encodeField j f+encodeField j g) x).1)
      (fun x => (nullShift f (nullShift g x)).1) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (decoded_add_uniform_return f g) ε hε]
    with j hj
  intro x
  rw [← nullShift_add]
  simpa only [decodedNullShift,nullShift,dist_add_left] using hj x.2

theorem decoded_inverse_action_return (f : Supertranslation) :
    TendstoUniformly
      (fun (j : ℕ) (x : ℝ × Sphere) => (decodedNullShift j (-encodeField j f) x).1)
      (fun x => (nullShift (-f) x).1) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp (decoded_neg_uniform_return f) ε hε] with j hj
  intro x
  simpa only [decodedNullShift,nullShift,dist_add_left] using hj x.2

#print axioms sampleField
#print axioms rotateSignal
#print axioms reconstruct
#print axioms nearest_sample
#print axioms reconstruct_sample
#print axioms sampleField_rotation
#print axioms reconstruct_rotation
#print axioms reconstruct_add
#print axioms reconstruct_neg
#print axioms real_average_error
#print axioms reconstruct_error
#print axioms angular_uniform_return
#print axioms FiniteField
#print axioms encodeField
#print axioms decodeField
#print axioms decodedParameter
#print axioms quantizedParameter
#print axioms decodedParameter_sample
#print axioms encodeField_rotation
#print axioms decodedParameter_rotation
#print axioms quantizedParameter_rotation
#print axioms angularMesh_eq_step
#print axioms decodeField_error
#print axioms quantizedParameter_error
#print axioms quantized_uniform_return
#print axioms smooth_supertranslation_return
#print axioms decoded_add_exact
#print axioms decoded_neg_exact
#print axioms eventually_decoded_add_exact
#print axioms eventually_decoded_neg_exact
#print axioms decoded_add_uniform_return
#print axioms decoded_neg_uniform_return
#print axioms decoded_vacuum_action_return
#print axioms decodedNullShift
#print axioms decodedNullShift_angle
#print axioms decodedNullShift_rotation
#print axioms decoded_action_uniform_return
#print axioms decoded_composition_action_return
#print axioms decoded_inverse_action_return

end SixBirdsBH.SoftHair.BMS
