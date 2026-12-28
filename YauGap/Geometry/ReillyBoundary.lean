module

public import YauGap.Geometry.SphericalNormal
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section

open scoped BigOperators InnerProductSpace Topology
open Filter Function

namespace YauGap.Geometry

noncomputable section

variable {n : ℕ}

/-- At a unit-sphere point, the Hessian of an ambient scalar extension, evaluated on tangent
directions. The second term removes the radial acceleration. -/
def roundHessian (f : LocalAmbient n → ℝ) (q u v : LocalAmbient n) : ℝ :=
  fderiv ℝ (fderiv ℝ f) q u v - fderiv ℝ f q q * ⟪u, v⟫_ℝ

/-- The scalar Hessian in the coordinates of a regular parametrization. -/
def boundaryHessian (X : LocalModel n → LocalAmbient n) (a : LocalModel n → ℝ)
    (x u v : LocalModel n) : ℝ :=
  localSecond a x u v -
    fderiv ℝ a x (tangentCoordinate X x (localSecond X x u v))

/-- Scalar second fundamental form with the convention `II(u,v) = ⟨Dν(u), DX(v)⟩`. -/
def normalSecondForm (X ν : LocalModel n → LocalAmbient n) (x u v : LocalModel n) : ℝ :=
  ⟪fderiv ℝ ν x u, fderiv ℝ X x v⟫_ℝ

/-- The derivative of an ambient scalar extension in the specified spherical normal. -/
def normalDerivative (X ν : LocalModel n → LocalAmbient n) (f : LocalAmbient n → ℝ)
    (x : LocalModel n) : ℝ :=
  fderiv ℝ f (X x) (ν x)

/-- Two-jet chain rule in constant chart directions. -/
theorem localSecond_comp_ambient {X : LocalModel n → LocalAmbient n} {f : LocalAmbient n → ℝ}
    {x : LocalModel n} (hX : ContDiffAt ℝ 2 X x) (hf : ContDiffAt ℝ 2 f (X x))
    (u v : LocalModel n) :
    localSecond (f ∘ X) x u v =
      fderiv ℝ (fderiv ℝ f) (X x) (fderiv ℝ X x u) (fderiv ℝ X x v) +
        fderiv ℝ f (X x) (localSecond X x u v) := by
  have hXd := hX.differentiableAt (by norm_num)
  have hXX := (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hff := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have heq :
      fderiv ℝ (f ∘ X) =ᶠ[𝓝 x] fun y => (fderiv ℝ f (X y)).comp (fderiv ℝ X y) := by
    have hnear := hXd.continuousAt.tendsto.eventually (hf.eventually (by decide))
    filter_upwards [hX.eventually (by decide), hnear] with y hy hfy
    exact fderiv_comp y (hfy.differentiableAt (by norm_num)) (hy.differentiableAt (by norm_num))
  have hchain :=
    (hff.hasFDerivAt.comp x hXd.hasFDerivAt).clm_comp hXX.hasFDerivAt
  have hid := congrArg (fun L : LocalModel n →L[ℝ] LocalModel n →L[ℝ] ℝ => L u v)
    ((heq.fderiv_eq (𝕜 := ℝ)).trans hchain.fderiv)
  change localSecond (f ∘ X) x u v =
    fderiv ℝ f (X x) (localSecond X x u v) +
      fderiv ℝ (fderiv ℝ f) (X x) (fderiv ℝ X x u) (fderiv ℝ X x v) at hid
  rw [add_comm] at hid
  exact hid

/-- Differentiating the normality constraint gives the normal coefficient of the second jet. -/
theorem inner_normal_localSecond_eq_neg_secondForm
    {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (hν : DifferentiableAt ℝ ν x)
    (horth : ∀ᶠ y in 𝓝 x, ∀ v, ⟪ν y, fderiv ℝ X y v⟫_ℝ = 0)
    (u v : LocalModel n) :
    ⟪ν x, localSecond X x u v⟫_ℝ = -normalSecondForm X ν x u v := by
  have hXX := (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hD := hXX.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)
  have hF := hν.hasFDerivAt.inner ℝ hD
  have heq : (fun y => ⟪ν y, fderiv ℝ X y v⟫_ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    horth.mono fun _ hy => hy v
  have hzero := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq heq).fderiv
  have hid := congrArg (fun L : LocalModel n →L[ℝ] ℝ => L u) (hF.fderiv.symm.trans hzero)
  change ⟪ν x, (fderiv ℝ X x) 0 + localSecond X x u v⟫_ℝ +
    normalSecondForm X ν x u v = 0 at hid
  simp only [map_zero, zero_add] at hid
  exact eq_neg_of_add_eq_zero_left hid

/-- The mixed spherical Hessian component, computed by differentiating the normal derivative
along the boundary. -/
theorem roundHessian_tangent_normal
    {X ν : LocalModel n → LocalAmbient n} {f : LocalAmbient n → ℝ} {x : LocalModel n}
    (hX : DifferentiableAt ℝ X x) (hν : DifferentiableAt ℝ ν x)
    (hf : ContDiffAt ℝ 2 f (X x)) (u : LocalModel n)
    (horth : ⟪fderiv ℝ X x u, ν x⟫_ℝ = 0) :
    roundHessian f (X x) (fderiv ℝ X x u) (ν x) =
      fderiv ℝ (normalDerivative X ν f) x u -
        fderiv ℝ f (X x) (fderiv ℝ ν x u) := by
  have hff := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hD := (hff.hasFDerivAt.comp x hX.hasFDerivAt).clm_apply hν.hasFDerivAt
  have hid := congrArg (fun L : LocalModel n →L[ℝ] ℝ => L u) hD.fderiv
  change fderiv ℝ (normalDerivative X ν f) x u =
    fderiv ℝ f (X x) (fderiv ℝ ν x u) +
      fderiv ℝ (fderiv ℝ f) (X x) (fderiv ℝ X x u) (ν x) at hid
  unfold roundHessian
  rw [horth, mul_zero, sub_zero, hid, add_sub_cancel_left]

/-- The differentiable unit normal data used in the boundary calculation. -/
def IsLocalUnitNormal (X ν : LocalModel n → LocalAmbient n) (x : LocalModel n) : Prop :=
  DifferentiableAt ℝ ν x ∧
    ∀ᶠ y in 𝓝 x, ‖ν y‖ = 1 ∧ ν y ∈ sphericalNormalSpace X y

/-- The ambient spherical second fundamental vector has coefficient `-II` in the unit
normal, with the convention that the outward normal of a Euclidean ball has positive `II`. -/
theorem sphericalSecondFundamental_eq_neg_normalSecondForm
    {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Function.Injective (fderiv ℝ X x)) (hν : IsLocalUnitNormal X ν x)
    (u v : LocalModel n) :
    sphericalSecondFundamental X x u v = (-normalSecondForm X ν x u v) • ν x := by
  let K := LinearMap.range (fderiv ℝ X x).toLinearMap
  let W := euclideanSecondFundamental X x u v
  let A := sphericalSecondFundamental X x u v
  have hXnorm : ‖X x‖ = 1 := hs.self_of_nhds
  obtain ⟨hνnorm, hνmem⟩ := hν.2.self_of_nhds
  have hνw : ν x ∈ Kᗮ := hνmem.1
  have hνx : ⟪ν x, X x⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp hνmem.2
  have hXorth : X x ∈ Kᗮ := (Submodule.starProjection_apply_eq_zero_iff K).mp
    (tangentProjection_position_eq_zero (hX.differentiableAt (by norm_num)) hs)
  have hW : W ∈ Kᗮ :=
    Submodule.sub_starProjection_mem_orthogonal (K := K) (localSecond X x u v)
  have hA : A ∈ sphericalNormalSpace X x := by
    change W - ⟪W, X x⟫_ℝ • X x ∈ Kᗮ ∧
      W - ⟪W, X x⟫_ℝ • X x ∈ (Submodule.span ℝ {X x})ᗮ
    refine ⟨Kᗮ.sub_mem hW (Kᗮ.smul_mem _ hXorth), ?_⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hXnorm, one_pow,
      mul_one, sub_self]
  have hNproj : ⟪ν x, tangentProjection X x (localSecond X x u v)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' K (ν x)).mp hνw _
      (Submodule.starProjection_apply_mem K (localSecond X x u v))
  have horth : ∀ᶠ y in 𝓝 x, ∀ w, ⟪ν y, fderiv ℝ X y w⟫_ℝ = 0 :=
    hν.2.mono fun y hy w =>
      (Submodule.mem_orthogonal' _ _).mp hy.2.1 _ ⟨w, rfl⟩
  have hdot : ⟪ν x, A⟫_ℝ = -normalSecondForm X ν x u v := by
    change ⟪ν x, sphericalSecondFundamental X x u v⟫_ℝ = _
    rw [sphericalSecondFundamental, inner_sub_right, real_inner_smul_right, hνx, mul_zero,
      sub_zero, euclideanSecondFundamental, inner_sub_right, hNproj, sub_zero]
    exact inner_normal_localSecond_eq_neg_secondForm hX hν.1 horth u v
  have hνne : ν x ≠ 0 := by
    intro h
    simp [h] at hνnorm
  have hSpan : Submodule.span ℝ {ν x} = sphericalNormalSpace X x := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hνmem)
    · rw [finrank_sphericalNormalSpace (hX.differentiableAt (by norm_num)) hs himm,
        finrank_span_singleton hνne]
  have hAspan : A ∈ Submodule.span ℝ {ν x} := hSpan.symm ▸ hA
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hAspan
  have hco := congrArg (fun w => ⟪ν x, w⟫_ℝ) hc
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hνnorm, one_pow, mul_one, hdot] at hco
  change A = _
  rw [← hc, hco]

/-- The tangential part of the spherical Hessian splits into the intrinsic boundary Hessian
and the second fundamental form times the normal derivative. -/
theorem roundHessian_tangent_tangent
    {X ν : LocalModel n → LocalAmbient n} {f : LocalAmbient n → ℝ} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Function.Injective (fderiv ℝ X x)) (hν : IsLocalUnitNormal X ν x)
    (hf : ContDiffAt ℝ 2 f (X x)) (u v : LocalModel n) :
    roundHessian f (X x) (fderiv ℝ X x u) (fderiv ℝ X x v) =
      boundaryHessian X (f ∘ X) x u v +
        normalSecondForm X ν x u v * normalDerivative X ν f x := by
  have hvec := (sphericalSecondFundamental_eq_add hX hs u v).symm.trans
    (sphericalSecondFundamental_eq_neg_normalSecondForm hX hs himm hν u v)
  have hj := congrArg (fun w => fderiv ℝ f (X x) w) hvec
  simp only [euclideanSecondFundamental, map_add, map_sub, map_smul, smul_eq_mul] at hj
  unfold roundHessian boundaryHessian normalDerivative
  rw [localSecond_comp_ambient hX hf, fderiv_comp x (hf.differentiableAt (by norm_num))
      (hX.differentiableAt (by norm_num)), ContinuousLinearMap.comp_apply, fderiv_tangentCoordinate]
  nlinarith

theorem normalSecondForm_neg (X ν : LocalModel n → LocalAmbient n) (x u v : LocalModel n) :
    normalSecondForm X (-ν) x u v = -normalSecondForm X ν x u v := by
  unfold normalSecondForm
  rw [fderiv_neg]
  change ⟪-(fderiv ℝ ν x u), fderiv ℝ X x v⟫_ℝ = _
  rw [inner_neg_left]

/-- Contracting the coordinate Hessian gives the intrinsic Laplace–Beltrami operator. -/
theorem metricTrace_boundaryHessian_eq_localLaplacian
    {X : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (himm : Function.Injective (fderiv ℝ X x)) (a : LocalModel n → ℝ) :
    metricTrace (localGram X x)
      (fun i j => boundaryHessian X a x (coordinateVector i) (coordinateVector j)) =
        localLaplacian X a x := by
  let T (i j : Fin n) := localSecond X x (coordinateVector i) (coordinateVector j)
  let g := localGram X x
  have hcoord : metricTrace g (fun i j => tangentCoordinate X x (T i j)) =
      tangentCoordinate X x (metricTrace g T) := by
    apply himm
    calc
      fderiv ℝ X x (metricTrace g _) =
          metricTrace g (fun i j => fderiv ℝ X x (tangentCoordinate X x (T i j))) :=
        map_metricTrace (fderiv ℝ X x).toLinearMap g _
      _ = metricTrace g (fun i j => tangentProjection X x (T i j)) := by
        simp_rw [fderiv_tangentCoordinate]
      _ = tangentProjection X x (metricTrace g T) :=
        (map_metricTrace (tangentProjection X x).toLinearMap g T).symm
      _ = fderiv ℝ X x (tangentCoordinate X x (metricTrace g T)) :=
        (fderiv_tangentCoordinate X x (metricTrace g T)).symm
  have htrace : metricTrace g
      (fun i j => fderiv ℝ a x (tangentCoordinate X x (T i j))) =
        fderiv ℝ a x (tangentCoordinate X x (metricTrace g T)) :=
    (map_metricTrace (fderiv ℝ a x).toLinearMap g _).symm.trans (congrArg (fderiv ℝ a x) hcoord)
  unfold boundaryHessian localLaplacian
  rw [metricTrace_sub, htrace]

/-- Boundary mean curvature in the chosen normal. Its normalization is the full trace. -/
def boundaryMeanCurvature (X ν : LocalModel n → LocalAmbient n) (x : LocalModel n) : ℝ :=
  metricTrace (localGram X x)
    (fun i j => normalSecondForm X ν x (coordinateVector i) (coordinateVector j))

/-- Spherical Hessian contraction in the adapted chart frame with the additional unit normal.
The chart-frame Gram matrix accounts for a nonorthonormal boundary parametrization. -/
def roundTraceAtBoundary (X ν : LocalModel n → LocalAmbient n) (f : LocalAmbient n → ℝ)
    (x : LocalModel n) : ℝ :=
  metricTrace (localGram X x) (fun i j => roundHessian f (X x)
    (fderiv ℝ X x (coordinateVector i)) (fderiv ℝ X x (coordinateVector j))) +
      roundHessian f (X x) (ν x) (ν x)

theorem roundTraceAtBoundary_eq
    {X ν : LocalModel n → LocalAmbient n} {f : LocalAmbient n → ℝ} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Function.Injective (fderiv ℝ X x)) (hν : IsLocalUnitNormal X ν x)
    (hf : ContDiffAt ℝ 2 f (X x)) :
    roundTraceAtBoundary X ν f x =
      localLaplacian X (f ∘ X) x +
        boundaryMeanCurvature X ν x * normalDerivative X ν f x +
          roundHessian f (X x) (ν x) (ν x) := by
  unfold roundTraceAtBoundary
  simp_rw [roundHessian_tangent_tangent hX hs himm hν hf]
  rw [metricTrace_add, metricTrace_boundaryHessian_eq_localLaplacian himm]
  unfold boundaryMeanCurvature metricTrace
  simp only [smul_eq_mul, Finset.sum_mul, mul_assoc]

theorem boundaryMeanCurvature_neg (X ν : LocalModel n → LocalAmbient n) (x : LocalModel n) :
    boundaryMeanCurvature X (-ν) x = -boundaryMeanCurvature X ν x := by
  simp only [boundaryMeanCurvature, normalSecondForm_neg, metricTrace, smul_neg,
    Finset.sum_neg_distrib]

theorem boundaryMeanCurvature_eq_zero_of_sphericalMeanCurvature
    {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n}
    (hX : ContDiffAt ℝ 2 X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖ = 1)
    (himm : Function.Injective (fderiv ℝ X x)) (hν : IsLocalUnitNormal X ν x)
    (hmin : sphericalMeanCurvature X x = 0) :
    boundaryMeanCurvature X ν x = 0 := by
  have hνnorm := hν.2.self_of_nhds.1
  let U (i j : Fin n) := (-normalSecondForm X ν x (coordinateVector i) (coordinateVector j)) • ν x
  have htrace : metricTrace (localGram X x) U = 0 := by
    unfold sphericalMeanCurvature at hmin
    simp_rw [sphericalSecondFundamental_eq_neg_normalSecondForm hX hs himm hν] at hmin
    exact hmin
  have hpair : ⟪ν x, metricTrace (localGram X x) U⟫_ℝ =
      metricTrace (localGram X x) (fun i j => ⟪ν x, U i j⟫_ℝ) :=
    map_metricTrace (innerSL ℝ (ν x)).toLinearMap (localGram X x) U
  have hp (i j : Fin n) : ⟪ν x, U i j⟫_ℝ =
      -normalSecondForm X ν x (coordinateVector i) (coordinateVector j) := by
    dsimp only [U]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hνnorm, one_pow, mul_one]
  rw [htrace, inner_zero_right] at hpair
  simp_rw [hp] at hpair
  have hneg : metricTrace (localGram X x)
      (fun i j => -normalSecondForm X ν x (coordinateVector i) (coordinateVector j)) =
        -boundaryMeanCurvature X ν x := by
    simp only [boundaryMeanCurvature, metricTrace, smul_neg, Finset.sum_neg_distrib]
  rw [hneg] at hpair
  exact neg_eq_zero.mp hpair.symm

end

end YauGap.Geometry
