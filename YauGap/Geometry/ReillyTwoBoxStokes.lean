module

public import YauGap.Geometry.ReillySphereStokes
public import YauGap.Geometry.ReillyCollarFace

@[expose] public section

open scoped ContDiff InnerProductSpace MeasureTheory
open Function MeasureTheory Set

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

private theorem chartCoordinateFace_eq_of_eq_remaining
    (X : LocalModel (n + 1) → LocalAmbient n) {i : Fin (n + 1)}
    {a b a' b' : Fin (n + 1) → ℝ} {c c' : ℝ}
    (hc : c = c') (h : ∀ j ≠ i, a j = a' j ∧ b j = b' j) :
    chartCoordinateFace X a b i c = chartCoordinateFace X a' b' i c' := by
  have ha : a ∘ i.succAbove = a' ∘ i.succAbove :=
    funext fun j => (h (i.succAbove j) (Fin.succAbove_ne i j)).1
  have hb : b ∘ i.succAbove = b' ∘ i.succAbove :=
    funext fun j => (h (i.succAbove j) (Fin.succAbove_ne i j)).2
  rw [chartCoordinateFace, chartCoordinateFace, ha, hb, hc]

private theorem integral_chartBoxCoordinateFlux_eq_zero_of_eqOn_zero
    {X : LocalModel (n + 1) → LocalAmbient n} {W : LocalAmbient n → LocalAmbient n}
    {a b : Fin (n + 1) → ℝ} {i : Fin (n + 1)} {c : ℝ}
    (hW : EqOn W 0 (chartCoordinateFace X a b i c)) :
    (∫ q in chartCoordinateFace X a b i c, chartBoxCoordinateFlux X W a b i q ∂μHE[n]) = 0 := by
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro q hq
  rw [chartBoxCoordinateFlux, hW hq, Pi.zero_apply, inner_zero_left]

/-- Stokes for two adjacent spherical chart boxes and two tangent fields.
If the fields vanish on the exterior box faces, only their common interface contributes. -/
theorem integral_sphereDivergence_adjacent_boxes_eq_interface
    {X : LocalModel (n + 1) → LocalAmbient n} {O : Set (LocalModel (n + 1))}
    {WLower WUpper : LocalAmbient n → LocalAmbient n}
    {aLower bLower aUpper bUpper : Fin (n + 1) → ℝ} (i : Fin (n + 1))
    (habLower : aLower ≤ bLower) (habUpper : aUpper ≤ bUpper) (hContact : bLower i = aUpper i)
    (hMatch : ∀ j ≠ i, aLower j = aUpper j ∧ bLower j = bUpper j)
    (hReg : Area.Regular O X) (hSubLower : WithLp.toLp 2 '' Icc aLower bLower ⊆ O)
    (hSubUpper : WithLp.toLp 2 '' Icc aUpper bUpper ⊆ O) (hSphere : ∀ z ∈ O, ‖X z‖ = 1)
    (hWLower : ∀ q ∈ X '' (WithLp.toLp 2 '' Icc aLower bLower), ContDiffAt ℝ ∞ WLower q)
    (hWUpper : ∀ q ∈ X '' (WithLp.toLp 2 '' Icc aUpper bUpper), ContDiffAt ℝ ∞ WUpper q)
    (hTanLower : ∀ q, ‖q‖ = 1 → ⟪q, WLower q⟫_ℝ = 0)
    (hTanUpper : ∀ q, ‖q‖ = 1 → ⟪q, WUpper q⟫_ℝ = 0)
    (hWallLower : ∀ j, EqOn WLower 0 (chartCoordinateFace X aLower bLower j (aLower j)) ∧
      (j ≠ i → EqOn WLower 0 (chartCoordinateFace X aLower bLower j (bLower j))))
    (hWallUpper : ∀ j, (j ≠ i → EqOn WUpper 0 (chartCoordinateFace X aUpper bUpper j (aUpper j))) ∧
      EqOn WUpper 0 (chartCoordinateFace X aUpper bUpper j (bUpper j))) :
    (∫ q in X '' (WithLp.toLp 2 '' Icc aLower bLower), sphereDivergence WLower q ∂μHE[n + 1]) +
      (∫ q in X '' (WithLp.toLp 2 '' Icc aUpper bUpper), sphereDivergence WUpper q ∂μHE[n + 1]) =
      ∫ q in chartCoordinateFace X aLower bLower i (bLower i),
        (chartBoxCoordinateFlux X WLower aLower bLower i q - chartBoxCoordinateFlux X WUpper aUpper bUpper i q) ∂μHE[n] := by
  have hFace : chartCoordinateFace X aLower bLower i (bLower i) = chartCoordinateFace X aUpper bUpper i (aUpper i) :=
    chartCoordinateFace_eq_of_eq_remaining X hContact hMatch
  have hSideLower (j : Fin (n + 1)) (hj : j ≠ i) :
      ∀ q ∈ chartCoordinateFace X aLower bLower j (aLower j) ∪ chartCoordinateFace X aLower bLower j (bLower j),
        WLower q = 0 := by
    rintro q (hq | hq)
    · exact (hWallLower j).1 hq
    · exact (hWallLower j).2 hj hq
  have hSideUpper (j : Fin (n + 1)) (hj : j ≠ i) :
      ∀ q ∈ chartCoordinateFace X aUpper bUpper j (aUpper j) ∪ chartCoordinateFace X aUpper bUpper j (bUpper j),
        WUpper q = 0 := by
    rintro q (hq | hq)
    · exact (hWallUpper j).1 hj hq
    · exact (hWallUpper j).2 hq
  have hWcLower : ContinuousOn WLower (X '' (WithLp.toLp 2 '' Icc aLower bLower)) :=
    fun q hq => (hWLower q hq).continuousAt.continuousWithinAt
  have hWcUpper : ContinuousOn WUpper (X '' (WithLp.toLp 2 '' Icc aUpper bUpper)) :=
    fun q hq => (hWUpper q hq).continuousAt.continuousWithinAt
  have hILower := integrableOn_chartCoordinateFace_flux (i := i) ⟨habLower i, le_rfl⟩ hReg hSubLower hWcLower
  have hIUpper := integrableOn_chartCoordinateFace_flux (i := i) ⟨le_rfl, habUpper i⟩ hReg hSubUpper hWcUpper
  rw [← hFace] at hIUpper
  rw [integral_sphereDivergence_box_eq_flux_on_two_faces habLower hReg hSubLower hSphere hWLower hTanLower i hSideLower,
    integral_sphereDivergence_box_eq_flux_on_two_faces habUpper hReg hSubUpper hSphere hWUpper hTanUpper i hSideUpper,
    integral_chartBoxCoordinateFlux_eq_zero_of_eqOn_zero (hWallLower i).1,
    integral_chartBoxCoordinateFlux_eq_zero_of_eqOn_zero (hWallUpper i).2,
    ← hFace, integral_sub hILower hIUpper, sub_zero, zero_sub, sub_eq_add_neg]

/-- At the zero face of a regular spherical normal strip, the face flux computed from
the chart is the Euclidean pairing with the chosen spherical unit normal. -/
theorem chartBoxCoordinateFlux_normalStrip_zero
    {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n}
    {i : Fin (n + 1)} {a b : Fin (n + 1) → ℝ} {O : Set (LocalModel (n + 1))}
    {W : LocalAmbient n → LocalAmbient n}
    (hX : ContDiffAt ℝ 1 X x) (hν : ContDiffAt ℝ 1 ν x)
    (himm : Injective (fderiv ℝ X x)) (hνnorm : ‖ν x‖ = 1) (hνmem : ν x ∈ sphericalNormalSpace X x)
    (hReg : Area.Regular O (euclideanSphericalNormalStrip X ν i))
    (hSub : WithLp.toLp 2 '' Icc a b ⊆ O)
    (hx : coordinateFaceLift i 0 x ∈ WithLp.toLp 2 '' Icc a b) :
    chartBoxCoordinateFlux (euclideanSphericalNormalStrip X ν i) W a b i (X x) = ⟪W (X x), ν x⟫_ℝ := by
  have hZ := euclideanSphericalNormalStrip_zero X ν i x
  rw [← hZ, chartBoxCoordinateFlux_comp_chart hReg hSub hx,
    chartUpperFaceNormal_euclideanSphericalNormalStrip_zero hX hν himm hνnorm hνmem i, hZ]

end

end YauGap.Geometry
