module

public import YauGap.Harmonic.BoxTrace
public import YauGap.Harmonic.SideJet
public import YauGap.Geometry.ReillyChartStokes

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set

namespace YauGap.Harmonic

open Geometry

variable {n m : ℕ}

private theorem integral_image_coordinate_box {X : E n → E m} {U : Set (E n)}
    (hX : Area.Regular U X) {a b : Fin n → ℝ} (hab : WithLp.toLp 2 '' Icc a b ⊆ U)
    {g : E m → ℝ} (hg : Continuous g) :
    (∫ x in X '' (WithLp.toLp 2 '' Icc a b), g x ∂(μHE[n] : Measure (E m))) =
      ∫ z in Icc a b, Area.jacobian X (WithLp.toLp 2 z) * g (X (WithLp.toLp 2 z)) := by
  let ψ := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hψ : MeasurableEmbedding ψ := ψ.toHomeomorph.measurableEmbedding
  have hψmp : MeasurePreserving ψ := PiLp.volume_preserving_toLp (Fin n)
  change (∫ x in X '' (ψ '' Icc a b), g x ∂(μHE[n] : Measure (E m))) =
    ∫ z in Icc a b, Area.jacobian X (ψ z) * g (X (ψ z))
  rw [Area.integral_image hX (hψ.measurableSet_image.mpr measurableSet_Icc) hab
    hg.aestronglyMeasurable]
  exact hψmp.setIntegral_image_emb hψ _ _

private theorem box_fderiv_apply {g : E n → ℝ} {z : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g (WithLp.toLp 2 z)) (i : Fin n) :
    fderiv ℝ (fun w : Fin n → ℝ => g (WithLp.toLp 2 w)) z (Pi.single i 1) =
      fderiv ℝ g (WithLp.toLp 2 z) (coordinateVector i) := by
  let ψ := (EuclideanSpace.equiv (Fin n) ℝ).symm
  change fderiv ℝ (g ∘ ⇑ψ) z (Pi.single i 1) = _
  have hdψ : HasFDerivAt (⇑ψ) ψ.toContinuousLinearMap z := ψ.hasFDerivAt
  have h := DFunLike.congr_fun ((hg.hasFDerivAt.comp z hdψ).fderiv) (Pi.single i (1 : ℝ))
  change fderiv ℝ (g ∘ ⇑ψ) z (Pi.single i 1) = fderiv ℝ g (ψ z) (ψ (Pi.single i 1)) at h
  have hdir : ψ (Pi.single i 1) = coordinateVector i := by
    rw [coordinateVector, EuclideanSpace.basisFun_apply]
    rfl
  rwa [hdir] at h

private theorem abs_chartDerivative_le {X : E (n + 1) → E (n + 2)} {x : E (n + 1)}
    (hX : DifferentiableAt ℝ X x) (hXS : ∀ᶠ z in 𝓝 x, ‖X z‖ = 1)
    {f : E (n + 2) → ℝ} (hf : DifferentiableAt ℝ f (X x)) (i : Fin (n + 1)) :
    |fderiv ℝ (f ∘ X) x (coordinateVector i)| ≤
      (‖fderiv ℝ X x‖ * ‖coordinateVector i‖) * ‖roundGradient (n := n) f (X x)‖ := by
  let v : E (n + 1) := coordinateVector i
  let L : E (n + 1) →L[ℝ] E (n + 2) := fderiv ℝ X x
  let w : E (n + 2) := roundGradient (n := n) f (X x)
  have hval : fderiv ℝ (f ∘ X) x v = fderiv ℝ f (X x) (L v) := by
    rw [fderiv_comp x hf hX, ContinuousLinearMap.comp_apply]
  have ht : ⟪X x, L v⟫_ℝ = 0 := by
    have hinner := hX.hasFDerivAt.inner ℝ hX.hasFDerivAt
    have heq : (fun y => ⟪X y, X y⟫_ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hXS] with y hy
      rw [real_inner_self_eq_norm_sq, hy, one_pow]
    have hzero := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq heq).fderiv
    have hv := DFunLike.congr_fun (hinner.fderiv.symm.trans hzero) v
    change ⟪X x, L v⟫_ℝ + ⟪L v, X x⟫_ℝ = 0 at hv
    rw [real_inner_comm (X x) (L v)] at hv
    linarith
  have hpair : ⟪w, L v⟫_ℝ = fderiv ℝ f (X x) (L v) :=
    inner_roundGradient_of_tangent (n := n) f (q := X x) (v := L v) ht
  change |fderiv ℝ (f ∘ X) x v| ≤ (‖L‖ * ‖v‖) * ‖w‖
  calc
    _ = |⟪w, L v⟫_ℝ| := congrArg abs (hval.trans hpair.symm)
    _ ≤ ‖w‖ * ‖L v‖ := abs_real_inner_le_norm w (L v)
    _ ≤ ‖w‖ * (‖L‖ * ‖v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg w)
    _ = _ := mul_comm _ _

private theorem abs_boxDerivative_comp_le {X : E (n + 1) → E (n + 2)} {U : Set (E (n + 1))}
    (hX : Area.Regular U X) (hXS : ∀ z ∈ U, ‖X z‖ = 1)
    {f : E (n + 2) → ℝ} (hf : Differentiable ℝ f) {z : Fin (n + 1) → ℝ}
    (hz : WithLp.toLp 2 z ∈ U) (i : Fin (n + 1)) :
    |fderiv ℝ (fun w : Fin (n + 1) → ℝ => f (X (WithLp.toLp 2 w))) z (Pi.single i 1)| ≤
      (‖fderiv ℝ X (WithLp.toLp 2 z)‖ * ‖coordinateVector i‖) *
        ‖Geometry.roundGradient f (X (WithLp.toLp 2 z))‖ := by
  let x : E (n + 1) := WithLp.toLp 2 z
  have hx : x ∈ U := hz
  have hXd : DifferentiableAt ℝ X x :=
    ((hX.2.1 x hx).contDiffAt (hX.1.mem_nhds hx)).differentiableAt (by simp)
  have hunit : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1 := by
    filter_upwards [hX.1.mem_nhds hx] with y hy
    exact hXS y hy
  have hEq := box_fderiv_apply ((hf (X x)).comp x hXd) (z := z) i
  exact (congrArg abs hEq).le.trans (abs_chartDerivative_le hXd hunit (hf (X x)) i)

private theorem integral_box_le_side {X : E (n + 1) → E (n + 2)} {U : Set (E (n + 1))}
    (hX : Area.Regular U X) {a b : Fin (n + 1) → ℝ} (hbox : WithLp.toLp 2 '' Icc a b ⊆ U)
    {D : Set (E (n + 2))} (hDS : D ⊆ unitSphere n)
    (hD : X '' (WithLp.toLp 2 '' Set.pi univ (fun i => Ioo (a i) (b i))) ⊆ D)
    {g : E (n + 2) → ℝ} (hg : Continuous g) (hg₀ : ∀ x, 0 ≤ g x)
    {u : (Fin (n + 1) → ℝ) → ℝ} (hu : ContinuousOn u (Icc a b))
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ z ∈ Icc a b,
      u z ≤ C * (Area.jacobian X (WithLp.toLp 2 z) * g (X (WithLp.toLp 2 z)))) :
    (∫ z in Icc a b, u z) ≤ C * ∫ x, g x ∂sideMeasure D := by
  let ψ := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  have hψ : MapsTo ψ (Icc a b) U := fun x hx => hbox ⟨x, hx, rfl⟩
  have hIg : ContinuousOn (fun z => Area.jacobian X (ψ z) * g (X (ψ z))) (Icc a b) :=
    ((Area.continuousOn_jacobian hX).comp ψ.continuous.continuousOn hψ).mul
      (hg.comp_continuousOn (hX.2.1.continuousOn.comp ψ.continuous.continuousOn hψ))
  have hμ : sideMeasure D = (μHE[n + 1] : Measure (E (n + 2))).restrict D :=
    Measure.restrict_restrict_of_subset hDS
  have hInt : IntegrableOn g D (μHE[n + 1] : Measure (E (n + 2))) := by
    change Integrable g ((μHE[n + 1] : Measure (E (n + 2))).restrict D)
    rw [← hμ]
    exact (integrable_sphereVolume_of_continuous hg).integrableOn
  have hSide : (∫ y in X '' (WithLp.toLp 2 '' Icc a b), g y ∂(μHE[n + 1] : Measure (E (n + 2)))) ≤
      ∫ y, g y ∂sideMeasure D := by
    rw [show (μHE[n + 1] : Measure (E (n + 2))).restrict (X '' (WithLp.toLp 2 '' Icc a b)) =
      (μHE[n + 1] : Measure (E (n + 2))).restrict
        (X '' (WithLp.toLp 2 '' Set.pi univ (fun i => Ioo (a i) (b i)))) from
      (restrict_image_open_box_eq_closed_box hX hbox).symm, hμ]
    exact setIntegral_mono_set hInt (Eventually.of_forall hg₀) (Eventually.of_forall hD)
  calc
    _ ≤ ∫ z in Icc a b, C * (Area.jacobian X (ψ z) * g (X (ψ z))) :=
      setIntegral_mono_on hu.integrableOn_Icc (hIg.const_mul C).integrableOn_Icc measurableSet_Icc h
    _ = C * (∫ y in X '' (WithLp.toLp 2 '' Icc a b), g y ∂(μHE[n + 1] : Measure (E (n + 2)))) := by
      rw [integral_const_mul, integral_image_coordinate_box hX hbox hg]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left hSide hC

/-- A lower collar face has an interpolation bound in the actual spherical volume
of a side containing the interior of the box. -/
theorem chart_face_trace_interpolation {X : E (n + 1) → E (n + 2)} {U : Set (E (n + 1))}
    (hX : Area.Regular U X) (hXS : ∀ z ∈ U, ‖X z‖ = 1)
    {a b : Fin (n + 1) → ℝ} (hab : a ≤ b) (hbox : WithLp.toLp 2 '' Icc a b ⊆ U)
    (i : Fin (n + 1)) (hr : 0 < b i - a i) {D : Set (E (n + 2))} (hDS : D ⊆ unitSphere n)
    (hD : X '' (WithLp.toLp 2 '' Set.pi univ (fun i => Ioo (a i) (b i))) ⊆ D)
    {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ f : E (n + 2) → ℝ, ContDiff ℝ ∞ f →
      (∫ y in chartCoordinateFace X a b i (a i), f y ^ 2 ∂(μHE[n] : Measure (E (n + 2)))) ≤
        C * (∫ y, f y ^ 2 ∂sideMeasure D) + ε * ∫ y, ‖Geometry.roundGradient f y‖ ^ 2 ∂sideMeasure D := by
  let ψ := (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm
  let ψ₀ := (EuclideanSpace.equiv (Fin n) ℝ).symm
  let K := ψ '' Icc a b
  let K₀ := ψ₀ '' Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  let Φ := coordinateFaceLift i (a i)
  have hK : IsCompact K := isCompact_Icc.image ψ.continuous
  have hK₀ : IsCompact K₀ := isCompact_Icc.image ψ₀.continuous
  have hKne : K.Nonempty := ⟨ψ a, ⟨a, ⟨le_rfl, hab⟩, rfl⟩⟩
  have hK₀ne : K₀.Nonempty := ⟨ψ₀ (a ∘ i.succAbove),
    ⟨a ∘ i.succAbove, ⟨le_rfl, fun j => hab (i.succAbove j)⟩, rfl⟩⟩
  have hΦ : K₀ ⊆ Φ ⁻¹' U := fun _ hz => hbox (mapsTo_coordinateFaceLift_box ⟨le_rfl, hab i⟩ hz)
  have hXF := regular_comp_coordinateFaceLift hX i (a i)
  obtain ⟨zmin, hzmin, hmin⟩ := hK.exists_isMinOn hKne ((Area.continuousOn_jacobian hX).mono hbox)
  obtain ⟨dmax, _, hdmax⟩ := hK.exists_isMaxOn hKne
    ((hX.2.1.continuousOn_fderiv_of_isOpen hX.1 (by simp)).norm.mono hbox)
  obtain ⟨fmax, hfmax, hfmax'⟩ := hK₀.exists_isMaxOn hK₀ne ((Area.continuousOn_jacobian hXF).mono hΦ)
  let δ := Area.jacobian X zmin
  let B := (‖fderiv ℝ X dmax‖ + 1) * (‖coordinateVector i‖ + 1)
  let A := Area.jacobian (X ∘ Φ) fmax + 1
  have hδ : 0 < δ := Area.jacobian_pos hX (hbox hzmin)
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; linarith [Area.jacobian_pos hXF (hΦ hfmax)]
  let η := ε / (A * (B ^ 2 * δ⁻¹))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηE : A * η * (B ^ 2 * δ⁻¹) = ε := by
    dsimp [η]
    field_simp [hA.ne', hB.ne', hδ.ne']
  refine ⟨A * ((b i - a i)⁻¹ + η⁻¹) * δ⁻¹, by positivity, fun f hf => ?_⟩
  let g (z : Fin (n + 1) → ℝ) := f (X (ψ z))
  have hg (z : Fin (n + 1) → ℝ) (hz : z ∈ Icc a b) : ContDiffAt ℝ 1 g z := by
    have hzU := hbox ⟨z, hz, rfl⟩
    exact ((((hf.comp_contDiffOn hX.2.1).contDiffAt (hX.1.mem_nhds hzU)).comp z
      ψ.toContinuousLinearMap.contDiff.contDiffAt).of_le (by simp))
  have hFcont : Continuous (fun y => ‖Geometry.roundGradient f y‖ ^ 2) :=
    (continuous_roundGradient (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞))).norm.pow 2
  have hmass := integral_box_le_side hX hbox hDS hD (hf.continuous.pow 2) (fun y => sq_nonneg (f y))
    (u := fun z => g z ^ 2) (fun z hz => ((hg z hz).pow 2).continuousAt.continuousWithinAt)
    (C := δ⁻¹) (inv_nonneg.mpr hδ.le) fun z hz => by
      have hJ : δ ≤ Area.jacobian X (ψ z) := hmin ⟨z, hz, rfl⟩
      change (f (X (ψ z))) ^ 2 ≤ δ⁻¹ * (Area.jacobian X (ψ z) * (f (X (ψ z))) ^ 2)
      calc
        _ = δ⁻¹ * (δ * (f (X (ψ z))) ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]
        _ ≤ _ := by gcongr
  have hdcont : ContinuousOn (fun z => (fderiv ℝ g z (Pi.single i 1)) ^ 2) (Icc a b) :=
    fun z hz => (((hg z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const).pow 2 |>.continuousWithinAt
  have henergy := integral_box_le_side hX hbox hDS hD hFcont (fun y => sq_nonneg _)
    hdcont (C := B ^ 2 * δ⁻¹) (by positivity) fun z hz => by
      have hJ : δ ≤ Area.jacobian X (ψ z) := hmin ⟨z, hz, rfl⟩
      have hDX : ‖fderiv ℝ X (ψ z)‖ * ‖coordinateVector i‖ ≤ B :=
        mul_le_mul ((hdmax ⟨z, hz, rfl⟩).trans (le_add_of_nonneg_right zero_le_one))
          (le_add_of_nonneg_right zero_le_one) (norm_nonneg _) (by positivity)
      let w := Geometry.roundGradient f (X (ψ z))
      have hDg : |fderiv ℝ g z (Pi.single i 1)| ≤ B * ‖w‖ :=
        (abs_boxDerivative_comp_le hX hXS (hf.differentiable (by simp)) (hbox ⟨z, hz, rfl⟩) i).trans
          (mul_le_mul_of_nonneg_right hDX (norm_nonneg _))
      calc
        _ ≤ (B * ‖w‖) ^ 2 := by rw [← sq_abs]; gcongr
        _ = (B ^ 2 * δ⁻¹) * (δ * ‖w‖ ^ 2) := by
          rw [mul_pow, mul_assoc, ← mul_assoc δ⁻¹, inv_mul_cancel₀ hδ.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ (sq_nonneg _)) (by positivity)
  have hface : (∫ y in chartCoordinateFace X a b i (a i), f y ^ 2 ∂(μHE[n] : Measure _)) ≤
      A * ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), g (i.insertNth (a i) y) ^ 2 := by
    let S := Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
    change (∫ y in (X ∘ Φ) '' (WithLp.toLp 2 '' Icc (a ∘ i.succAbove) (b ∘ i.succAbove)),
      f y ^ 2 ∂(μHE[n] : Measure _)) ≤ _
    have hcont : Continuous (fun y => (f y) ^ 2) := hf.continuous.pow 2
    rw [integral_image_coordinate_box hXF hΦ hcont, ← integral_const_mul]
    have hG : ContinuousOn (fun y => (f ((X ∘ Φ) (ψ₀ y))) ^ 2) S :=
      (hf.continuous.pow 2).comp_continuousOn
        (hXF.2.1.continuousOn.comp ψ₀.continuous.continuousOn (fun _ hy => hΦ ⟨_, hy, rfl⟩))
    have hJ : ContinuousOn (fun y => Area.jacobian (X ∘ Φ) (ψ₀ y)) S :=
      (Area.continuousOn_jacobian hXF).comp ψ₀.continuous.continuousOn (fun _ hy => hΦ ⟨_, hy, rfl⟩)
    have heq (y : Fin n → ℝ) : g (i.insertNth (a i) y) = f ((X ∘ Φ) (ψ₀ y)) := by
      change f (X (ψ (i.insertNth (a i) y))) = f (X (coordinateFaceLift i (a i) (ψ₀ y)))
      rw [coordinateFaceLift_eq_insertNth]
      rfl
    simp_rw [heq]
    apply setIntegral_mono_on (hJ.mul hG).integrableOn_Icc (hG.const_mul A).integrableOn_Icc measurableSet_Icc
    intro y hy
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (hfmax' ⟨y, hy, rfl⟩).trans (by dsimp [A]; linarith)
  have hfbox := integral_lower_face_sq_le_box_interpolation (i := i) hab hr hη hg
  refine hface.trans ((mul_le_mul_of_nonneg_left hfbox hA.le).trans ?_)
  rw [mul_add]
  calc
    _ ≤ A * (((b i - a i)⁻¹ + η⁻¹) * (δ⁻¹ * ∫ y, f y ^ 2 ∂sideMeasure D)) +
        A * (η * ((B ^ 2 * δ⁻¹) * ∫ y, ‖Geometry.roundGradient f y‖ ^ 2 ∂sideMeasure D)) :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmass (by positivity)) hA.le)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left henergy hη.le) hA.le)
    _ = _ := by rw [← mul_assoc A η, ← mul_assoc (A * η), hηE]; ring

end YauGap.Harmonic
