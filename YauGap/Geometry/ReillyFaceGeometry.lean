module

public import YauGap.Geometry.ReillyChartDivergence
public import YauGap.Geometry.ReillyFaceMetric
public import YauGap.Geometry.ReillyNormal

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace
open Function

namespace YauGap.Geometry

noncomputable section

variable {n m : ℕ}

/-- Insert a zero coordinate into a Euclidean parameter space. -/
def coordinateFaceLinear (i : Fin (n + 1)) : LocalModel n →L[ℝ] LocalModel (n + 1) := by
  let L : LocalModel n →ₗ[ℝ] LocalModel (n + 1) :=
    { toFun := fun y => WithLp.toLp 2 (i.insertNth (0 : ℝ) (fun j => y j))
      map_add' := by
        intro u v
        ext j
        refine i.succAboveCases ?_ (fun k => ?_) j <;> simp
      map_smul' := by
        intro c u
        ext j
        refine i.succAboveCases ?_ (fun k => ?_) j <;> simp }
  exact L.toContinuousLinearMap

/-- Parameterization of the coordinate hyperplane with fixed coordinate `c`. -/
def coordinateFaceLift (i : Fin (n + 1)) (c : ℝ) (y : LocalModel n) :
    LocalModel (n + 1) :=
  c • coordinateVector i + coordinateFaceLinear i y

theorem coordinateFaceLift_eq_insertNth (i : Fin (n + 1)) (c : ℝ) (y : LocalModel n) :
    coordinateFaceLift i c y = WithLp.toLp 2 (i.insertNth c (fun j => y j)) := by
  ext j
  refine i.succAboveCases ?_ (fun k => ?_) j
  · simp [coordinateFaceLift, coordinateFaceLinear, EuclideanSpace.basisFun_apply]
  · simp [coordinateFaceLift, coordinateFaceLinear, EuclideanSpace.basisFun_apply,
      Fin.succAbove_ne]

theorem coordinateFaceLinear_injective (i : Fin (n + 1)) :
    Injective (coordinateFaceLinear i) := by
  intro y z h
  ext j
  have hj := congrArg (fun v : LocalModel (n + 1) => v (i.succAbove j)) h
  simpa [coordinateFaceLinear] using hj

theorem coordinateFaceLift_injective (i : Fin (n + 1)) (c : ℝ) :
    Injective (coordinateFaceLift i c) := by
  intro y z h
  exact coordinateFaceLinear_injective i (add_left_cancel h)

theorem contDiff_coordinateFaceLift (i : Fin (n + 1)) (c : ℝ) {k : ℕ∞ω} :
    ContDiff ℝ k (coordinateFaceLift i c) :=
  contDiff_const.add (coordinateFaceLinear i).contDiff

/-- Split off one coordinate of Euclidean parameter space. -/
def coordinateFaceSplit (i : Fin (n + 1)) :
    LocalModel (n + 1) ≃L[ℝ] (LocalModel n × ℝ) := by
  let remaining : LocalModel (n + 1) →ₗ[ℝ] LocalModel n :=
    { toFun := fun v => WithLp.toLp 2 (fun j => v (i.succAbove j))
      map_add' := by intro v w; rfl
      map_smul' := by intro t v; rfl }
  let L := remaining.toContinuousLinearMap.prod (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hinj : Injective L := by
    intro x y h
    ext j
    refine i.succAboveCases ?_ (fun k => ?_) j
    · exact congrArg Prod.snd h
    · exact congrArg (fun v : LocalModel n × ℝ => v.1 k) h
  have hsurj : Surjective L := by
    intro p
    refine ⟨WithLp.toLp 2 (i.insertNth p.2 (fun j => p.1 j)), Prod.ext ?_ ?_⟩
    · ext j
      change i.insertNth (α := fun _ => ℝ) p.2 (fun j => p.1 j) (i.succAbove j) = p.1 j
      simp only [Fin.insertNth_apply_succAbove]
    · change i.insertNth (α := fun _ => ℝ) p.2 (fun j => p.1 j) i = p.2
      simp only [Fin.insertNth_apply_same]
  exact ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj)

theorem coordinateFaceSplit_apply_fst (i : Fin (n + 1)) (v : LocalModel (n + 1)) (j : Fin n) :
    (coordinateFaceSplit i v).1 j = v (i.succAbove j) := rfl

theorem coordinateFaceSplit_apply_snd (i : Fin (n + 1)) (v : LocalModel (n + 1)) :
    (coordinateFaceSplit i v).2 = v i := rfl

theorem coordinateFaceSplit_coordinateFaceLift (i : Fin (n + 1)) (c : ℝ) (y : LocalModel n) :
    coordinateFaceSplit i (coordinateFaceLift i c y) = (y, c) := by
  rw [coordinateFaceLift_eq_insertNth]
  apply Prod.ext
  · ext j
    rw [coordinateFaceSplit_apply_fst]
    change i.insertNth (α := fun _ => ℝ) c (fun j => y j) (i.succAbove j) = y j
    simp only [Fin.insertNth_apply_succAbove]
  · rw [coordinateFaceSplit_apply_snd]
    change i.insertNth (α := fun _ => ℝ) c (fun j => y j) i = c
    simp only [Fin.insertNth_apply_same]

theorem coordinateFaceLinear_coordinateVector (i : Fin (n + 1)) (j : Fin n) :
    coordinateFaceLinear i (coordinateVector j) = coordinateVector (i.succAbove j) := by
  ext k
  refine i.succAboveCases ?_ (fun l => ?_) k
  · simp [coordinateFaceLinear, EuclideanSpace.basisFun_apply,
      (Fin.succAbove_ne i j).symm]
  · simp [coordinateFaceLinear, EuclideanSpace.basisFun_apply,
      Fin.succAbove_right_injective.eq_iff]

theorem hasFDerivAt_coordinateFaceLift (i : Fin (n + 1)) (c : ℝ) (y : LocalModel n) :
    HasFDerivAt (coordinateFaceLift i c) (coordinateFaceLinear i) y :=
  (coordinateFaceLinear i).hasFDerivAt.const_add _

/-- A regular chart restricts to a regular chart on each affine coordinate hyperplane. -/
theorem regular_comp_coordinateFaceLift
    {X : LocalModel (n + 1) → LocalModel m} {O : Set (LocalModel (n + 1))}
    (hReg : Area.Regular O X) (i : Fin (n + 1)) (c : ℝ) :
    Area.Regular (coordinateFaceLift i c ⁻¹' O) (X ∘ coordinateFaceLift i c) := by
  let Φ := coordinateFaceLift i c
  have hΦ := contDiff_coordinateFaceLift i c (k := ∞)
  refine ⟨hReg.1.preimage hΦ.continuous, ?_, ?_, ?_⟩
  · exact hReg.2.1.comp hΦ.contDiffOn (fun _ hy => hy)
  · intro y hy
    have hx : ContDiffAt ℝ ∞ X (Φ y) :=
      (hReg.2.1 _ hy).contDiffAt (hReg.1.mem_nhds hy)
    have hD := hasFDerivAt_coordinateFaceLift i c y
    rw [fderiv_comp y (hx.differentiableAt (by simp)) hD.differentiableAt, hD.fderiv]
    exact (hReg.2.2.1 _ hy).comp (coordinateFaceLinear_injective i)
  · intro y hy z hz heq
    exact coordinateFaceLift_injective i c (hReg.2.2.2 hy hz heq)

/-- Restricting the parameter chart to a coordinate face deletes the corresponding
row and column of the chart Gram matrix. -/
theorem chartGram_comp_coordinateFaceLift
    {X : LocalModel (n + 1) → LocalModel m} {i : Fin (n + 1)} {c : ℝ} {y : LocalModel n}
    (hX : DifferentiableAt ℝ X (coordinateFaceLift i c y)) :
    Area.chartGram (X ∘ coordinateFaceLift i c) y =
      coordinateFaceMetric (Area.chartGram X (coordinateFaceLift i c y)) i := by
  ext j k
  change ⟪fderiv ℝ (X ∘ coordinateFaceLift i c) y (coordinateVector j),
    fderiv ℝ (X ∘ coordinateFaceLift i c) y (coordinateVector k)⟫_ℝ = _
  have hΦ := hasFDerivAt_coordinateFaceLift i c y
  rw [fderiv_comp y hX hΦ.differentiableAt, hΦ.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, coordinateFaceLinear_coordinateVector,
    coordinateFaceLinear_coordinateVector]
  rfl

/-- The tangent vector corresponding to the differential of the fixed coordinate. -/
def chartFaceConormalVector (X : LocalModel (n + 1) → LocalModel m)
    (x : LocalModel (n + 1)) (i : Fin (n + 1)) : LocalModel m :=
  ∑ j, (Area.chartGram X x)⁻¹ i j • fderiv ℝ X x (coordinateVector j)

theorem chartFaceConormalVector_inner
    {X : LocalModel (n + 1) → LocalModel m} {x : LocalModel (n + 1)}
    (himm : Injective (fderiv ℝ X x)) (i : Fin (n + 1)) (w : LocalModel (n + 1)) :
    ⟪fderiv ℝ X x w, chartFaceConormalVector X x i⟫_ℝ = w i := by
  unfold chartFaceConormalVector
  simp only [inner_sum, real_inner_smul_right, inverseGram_inner_tangent_coordinate himm]

theorem chartFaceConormalVector_mem_range (X : LocalModel (n + 1) → LocalModel m)
    (x : LocalModel (n + 1)) (i : Fin (n + 1)) :
    chartFaceConormalVector X x i ∈ LinearMap.range (fderiv ℝ X x).toLinearMap := by
  unfold chartFaceConormalVector
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ⟨coordinateVector j, rfl⟩

/-- The chart conormal is characterized by its tangential pairings. -/
theorem eq_chartFaceConormalVector_of_inner
    {X : LocalModel (n + 1) → LocalModel m} {x : LocalModel (n + 1)}
    (himm : Injective (fderiv ℝ X x)) (i : Fin (n + 1))
    {ν : LocalModel m} (hν : ν ∈ LinearMap.range (fderiv ℝ X x).toLinearMap)
    (hinner : ∀ w, ⟪fderiv ℝ X x w, ν⟫_ℝ = w i) : ν = chartFaceConormalVector X x i := by
  have hmem := Submodule.sub_mem _ hν (chartFaceConormalVector_mem_range X x i)
  obtain ⟨w, hw⟩ := hmem
  have hw' : fderiv ℝ X x w = ν - chartFaceConormalVector X x i := hw
  have h : ⟪fderiv ℝ X x w, ν - chartFaceConormalVector X x i⟫_ℝ = 0 := by
    rw [inner_sub_right, hinner, chartFaceConormalVector_inner himm, sub_self]
  rw [hw'] at h
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)

theorem chartFaceConormalVector_norm_sq
    {X : LocalModel (n + 1) → LocalModel m} {x : LocalModel (n + 1)}
    (himm : Injective (fderiv ℝ X x)) (i : Fin (n + 1)) :
    ‖chartFaceConormalVector X x i‖ ^ 2 = (Area.chartGram X x)⁻¹ i i := by
  let w : LocalModel (n + 1) := WithLp.toLp 2 (fun j => (Area.chartGram X x)⁻¹ i j)
  have hw : fderiv ℝ X x w = chartFaceConormalVector X x i := by
    have hsum : ∑ j, (Area.chartGram X x)⁻¹ i j • coordinateVector j = w :=
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr w
    rw [← hsum, map_sum]
    simp only [map_smul, chartFaceConormalVector]
  have h := chartFaceConormalVector_inner himm i w
  rw [hw, real_inner_self_eq_norm_sq] at h
  exact h

/-- The unit normal pointing toward increasing values of the fixed coordinate. -/
def chartUpperFaceNormal (X : LocalModel (n + 1) → LocalModel m)
    (x : LocalModel (n + 1)) (i : Fin (n + 1)) : LocalModel m :=
  (Real.sqrt ((Area.chartGram X x)⁻¹ i i))⁻¹ • chartFaceConormalVector X x i

theorem chartUpperFaceNormal_norm
    {X : LocalModel (n + 1) → LocalModel m} {x : LocalModel (n + 1)}
    (himm : Injective (fderiv ℝ X x)) (i : Fin (n + 1)) :
    ‖chartUpperFaceNormal X x i‖ = 1 := by
  have hnorm : Real.sqrt ((Area.chartGram X x)⁻¹ i i) = ‖chartFaceConormalVector X x i‖ := by
    rw [← chartFaceConormalVector_norm_sq himm i, Real.sqrt_sq (norm_nonneg _)]
  have hp := inv_diag_pos_of_posDef (chartGram_posDef himm) i
  have hne : Real.sqrt ((Area.chartGram X x)⁻¹ i i) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  rw [chartUpperFaceNormal, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (Real.sqrt_nonneg _), ← hnorm, inv_mul_cancel₀ hne]

theorem contDiffAt_chartUpperFaceNormal
    {X : LocalModel (n + 1) → LocalModel m} {x : LocalModel (n + 1)}
    (hX : ContDiffAt ℝ ∞ X x) (himm : Injective (fderiv ℝ X x)) (i : Fin (n + 1)) :
    ContDiffAt ℝ ∞ (fun y => chartUpperFaceNormal X y i) x := by
  let v (j : Fin (n + 1)) (y : LocalModel (n + 1)) := fderiv ℝ X y (coordinateVector j)
  have hv (j : Fin (n + 1)) : ContDiffAt ℝ ∞ (v j) x :=
    (ContinuousLinearMap.apply ℝ (LocalModel m) (coordinateVector j)).contDiff.contDiffAt.comp x
      (hX.fderiv_right (by simp))
  have hg (j k : Fin (n + 1)) : ContDiffAt ℝ ∞ (fun y => Area.chartGram X y j k) x :=
    (hv j).inner ℝ (hv k)
  have hInv (j k : Fin (n + 1)) : ContDiffAt ℝ ∞
      (fun y => (Area.chartGram X y)⁻¹ j k) x :=
    contDiffAt_inverse_entry hg (chartGram_posDef himm).det_pos.ne' j k
  have hpos := inv_diag_pos_of_posDef (chartGram_posDef himm) i
  have hn : ContDiffAt ℝ ∞ (fun y => (Real.sqrt ((Area.chartGram X y)⁻¹ i i))⁻¹) x :=
    ((hInv i i).sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne'
  have hc : ContDiffAt ℝ ∞ (fun y => chartFaceConormalVector X y i) x := by
    unfold chartFaceConormalVector
    exact ContDiffAt.sum (fun j _ => (hInv i j).smul (hv j))
  exact hn.smul hc

theorem eq_chartUpperFaceNormal_of_inner
    {X : LocalModel (n + 1) → LocalModel m} {x : LocalModel (n + 1)}
    (himm : Injective (fderiv ℝ X x)) (i : Fin (n + 1))
    {ν : LocalModel m} (hν : ν ∈ LinearMap.range (fderiv ℝ X x).toLinearMap)
    (hnorm : ‖ν‖ = 1) (hinner : ∀ w, ⟪fderiv ℝ X x w, ν⟫_ℝ = w i) :
    ν = chartUpperFaceNormal X x i := by
  have hv := eq_chartFaceConormalVector_of_inner himm i hν hinner
  have hdiag : (Area.chartGram X x)⁻¹ i i = 1 := by
    rw [← chartFaceConormalVector_norm_sq himm i, ← hv, hnorm, one_pow]
  simp [chartUpperFaceNormal, hdiag, ← hv]

/-- The geometric outward flux density on an upper face equals the weighted
contravariant component in the parameter domain. Lower faces take the opposite sign. -/
theorem chartUpperFaceNormal_fluxDensity
    {X : LocalModel (n + 1) → LocalModel m} {i : Fin (n + 1)} {c : ℝ} {y : LocalModel n}
    (hX : DifferentiableAt ℝ X (coordinateFaceLift i c y))
    (himm : Injective (fderiv ℝ X (coordinateFaceLift i c y))) (w : LocalModel (n + 1)) :
    ⟪fderiv ℝ X (coordinateFaceLift i c y) w,
      chartUpperFaceNormal X (coordinateFaceLift i c y) i⟫_ℝ *
        Area.jacobian (X ∘ coordinateFaceLift i c) y =
      w i * Area.jacobian X (coordinateFaceLift i c y) := by
  rw [chartUpperFaceNormal, real_inner_smul_right, chartFaceConormalVector_inner himm,
    Area.jacobian, chartGram_comp_coordinateFaceLift hX, Area.jacobian]
  let g := Area.chartGram X (coordinateFaceLift i c y)
  change (Real.sqrt (g⁻¹ i i))⁻¹ * w i * Real.sqrt (coordinateFaceMetric g i).det =
    w i * Real.sqrt g.det
  rw [mul_comm (Real.sqrt (g⁻¹ i i))⁻¹ (w i), ← div_eq_mul_inv]
  exact coordinateFace_normalFlux_weight (chartGram_posDef himm) i (w i)

end

end YauGap.Geometry
