module

public import YauGap.Hodge.BochnerPointwise
public import YauGap.Hodge.Gradient

@[expose] public section

open scoped ContDiff InnerProductSpace
open Filter Function
open YauGap.Geometry

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

/-- Ordinary mixed convective divergence, including the directional derivative
of the divergence of the differentiated field. -/
theorem ambientDivergence_mixedConvective {W Y : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hW : ContDiffAt ℝ 2 W q) (hY : DifferentiableAt ℝ Y q) :
    ambientDivergence (fun y => fderiv ℝ W y (Y y)) q =
      traceCLM n ((fderiv ℝ W q).comp (fderiv ℝ Y q)) +
        fderiv ℝ (ambientDivergence W) q (Y q) := by
  have hD := (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt_one.hasFDerivAt
  have h := (hD.clm_apply hY.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => fderiv ℝ W y (Y y)) q = _ at h
  rw [ambientDivergence,h,map_add,fderiv_ambientDivergence hW]
  congr 1
  apply congrArg (traceCLM n)
  apply ContinuousLinearMap.ext
  intro w
  exact hW.isSymmSndFDerivAt (by simp) w (Y q)

/-- Covariant derivative contracted with a tangent test, represented by an
ambient vector field with the radial component removed on the unit sphere. -/
def mixedCovariantField (W Y : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) :
    LocalAmbient n :=
  fderiv ℝ W q (Y q) + ⟪Y q,W q⟫_ℝ • q

theorem mixedCovariantField_tangent {V B : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hq : ‖q‖=1)
    (hV : DifferentiableAt ℝ (radialTangentField V) q) :
    ⟪q,mixedCovariantField (radialTangentField V) (radialTangentField B) q⟫_ℝ=0 := by
  rw [mixedCovariantField,inner_add_right,inner_fderiv_radialTangentField V hV,
    real_inner_smul_right,real_inner_self_eq_norm_sq,hq,one_pow,mul_one,neg_add_cancel]

theorem contDiffAt_mixedCovariantField {W Y : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hW : ContDiffAt ℝ ∞ W q) (hY : ContDiffAt ℝ ∞ Y q) :
    ContDiffAt ℝ ∞ (mixedCovariantField W Y) q := by
  exact ((hW.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).clm_apply hY).add
    ((hY.inner ℝ hW).smul contDiffAt_id)

/-- Mixed spherical covariant divergence. The Ricci contribution is exactly n
times the inner product of the two tangent fields. -/
theorem sphereDivergence_mixedCovariantField {V B : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hq : ‖q‖=1)
    (hV : ContDiffAt ℝ 2 (radialTangentField V) q)
    (hB : DifferentiableAt ℝ (radialTangentField B) q) :
    let W := radialTangentField V
    let Y := radialTangentField B
    sphereDivergence (mixedCovariantField W Y) q =
      traceCLM n ((fderiv ℝ W q).comp (fderiv ℝ Y q)) +
      fderiv ℝ (ambientDivergence W) q (Y q) +
      (n:ℝ)*⟪W q,Y q⟫_ℝ := by
  dsimp only
  let W := radialTangentField V
  let Y := radialTangentField B
  let F := fun y => fderiv ℝ W y (Y y)
  let g := fun y => ⟪Y y,W y⟫_ℝ
  have hW := hV.differentiableAt (by simp)
  have hDw := (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hF := hDw.clm_apply hB
  have hg := hB.inner ℝ hW
  have hFE : fderiv ℝ F q q = -F q := by
    have h := (hDw.hasFDerivAt.clm_apply hB.hasFDerivAt).fderiv
    change fderiv ℝ F q = _ at h
    rw [h]
    change fderiv ℝ W q (fderiv ℝ Y q q) + fderiv ℝ (fderiv ℝ W) q q (Y q) = _
    rw [fderiv_radialTangentField_self,map_zero,zero_add,second_radialTangentField_self V hV]
  have hFR : ⟪fderiv ℝ F q q,q⟫_ℝ = g q := by
    rw [hFE,inner_neg_left]
    change -⟪fderiv ℝ W q (Y q),q⟫_ℝ = _
    rw [real_inner_comm q (fderiv ℝ W q (Y q)),inner_fderiv_radialTangentField V hW,neg_neg]
  have hdiv := ambientDivergence_mixedConvective hV hB
  change sphereDivergence (fun y => F y+g y • y) q = _
  have hG : DifferentiableAt ℝ (fun y => g y • y) q := hg.smul differentiableAt_id
  rw [sphereDivergence_add hF hG,
    sphereDivergence_eq_ambient_sub (V := F),hFR,hdiv,sphereDivergence_radial hg hq]
  change _ - g q + ↑(n+1)*g q = _
  simp only [g,Nat.cast_add,Nat.cast_one]
  rw [real_inner_comm (W q) (Y q)]
  ring


/-- Tensor pairing represented directly in the orthonormal ambient frame. -/
def covariantTensorPair (V B : LocalAmbient n → LocalAmbient n) (q : LocalAmbient n) : ℝ :=
  ∑ i : Fin (n+2), ∑ j : Fin (n+2),
    ⟪coordinateVector i, covariantDerivative V q (coordinateVector j)⟫_ℝ *
      ⟪coordinateVector i, covariantDerivative B q (coordinateVector j)⟫_ℝ

theorem trace_covariantDerivative_comp (V B : LocalAmbient n → LocalAmbient n)
    (q : LocalAmbient n) :
    traceCLM n ((covariantDerivative V q).comp (covariantDerivative B q)) =
      traceCLM n ((fderiv ℝ (radialTangentField V) q).comp (fderiv ℝ (radialTangentField B) q)) := by
  let P := sphereTangentProjection q
  let D := fderiv ℝ (radialTangentField V) q
  let E := fderiv ℝ (radialTangentField B) q
  have hDP : D.comp P=D := by
    apply ContinuousLinearMap.ext
    intro w
    change D (sphereTangentProjection q w)=D w
    rw [sphereTangentProjection_apply,map_sub,map_smul,
      show D q=0 from fderiv_radialTangentField_self V q,smul_zero,sub_zero]
  have hEP : E.comp P=E := by
    apply ContinuousLinearMap.ext
    intro w
    change E (sphereTangentProjection q w)=E w
    rw [sphereTangentProjection_apply,map_sub,map_smul,
      show E q=0 from fderiv_radialTangentField_self B q,smul_zero,sub_zero]
  have hMiddle : (P.comp D).comp (P.comp E)=P.comp (D.comp E) := by
    apply ContinuousLinearMap.ext
    intro w
    change P (D (P (E w)))=P (D (E w))
    exact congrArg P (DFunLike.congr_fun hDP (E w))
  have hLast : (D.comp E).comp P=D.comp E := by
    apply ContinuousLinearMap.ext
    intro w
    change D (E (P w))=D (E w)
    exact congrArg D (DFunLike.congr_fun hEP w)
  change traceCLM n ((P.comp D).comp (P.comp E))=traceCLM n (D.comp E)
  rw [hMiddle]
  calc
    traceCLM n (P.comp (D.comp E)) = traceCLM n ((D.comp E).comp P) := by
      simp only [traceCLM_apply,ContinuousLinearMap.toLinearMap_comp]
      exact LinearMap.trace_comp_comm' (D.comp E).toLinearMap P.toLinearMap
    _ = _ := congrArg (traceCLM n) hLast

theorem traceCLM_comp_eq_sum (T R : LocalAmbient n →L[ℝ] LocalAmbient n) :
    traceCLM n (T.comp R)=∑ i : Fin (n+2), ∑ j : Fin (n+2),
      ⟪coordinateVector i,T (coordinateVector j)⟫_ℝ*⟪coordinateVector j,R (coordinateVector i)⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [traceCLM_apply,LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪b i,T (R (b i))⟫_ℝ = ∑ j, ⟪b i,T (b j)⟫_ℝ*⟪b j,R (b i)⟫_ℝ
  have hi : T (R (b i))=∑ j,⟪b j,R (b i)⟫_ℝ • T (b j) := by
    calc
      _ = T (∑ j,⟪b j,R (b i)⟫_ℝ • b j) := congrArg T (b.sum_repr' (R (b i))).symm
      _ = _ := by simp [map_sum,map_smul]
  rw [hi,inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right,mul_comm]

theorem trace_covariantGradient_comp_eq_pair {f : LocalAmbient n → ℝ} {q : LocalAmbient n}
    (hf : ContDiffAt ℝ 2 f q) (hq : ‖q‖=1) (B : LocalAmbient n → LocalAmbient n) :
    traceCLM n ((fderiv ℝ (radialTangentField (gradient f)) q).comp
      (fderiv ℝ (radialTangentField B) q)) = covariantTensorPair (gradient f) B q := by
  rw [← trace_covariantDerivative_comp,traceCLM_comp_eq_sum,covariantTensorPair]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [covariantDerivative_gradient_symm hf hq]

/-- Pointwise spherical Hessian divergence in a tangent test, with the actual
covariant tensor contraction once the differentiated field is a gradient. -/
theorem sphereDivergence_mixedGradient {f : LocalAmbient n → ℝ}
    {B : LocalAmbient n → LocalAmbient n} {q : LocalAmbient n} (hq : ‖q‖=1)
    (hf : ContDiffAt ℝ 2 f q)
    (hW : ContDiffAt ℝ 2 (radialTangentField (gradient f)) q)
    (hB : DifferentiableAt ℝ (radialTangentField B) q)
    (hHarm : fderiv ℝ (ambientDivergence (radialTangentField (gradient f))) q
      (radialTangentField B q)=0) :
    sphereDivergence (mixedCovariantField (radialTangentField (gradient f)) (radialTangentField B)) q =
      covariantTensorPair (gradient f) B q +
        (n:ℝ)*⟪radialTangentField (gradient f) q,radialTangentField B q⟫_ℝ := by
  rw [sphereDivergence_mixedCovariantField hq hW hB,trace_covariantGradient_comp_eq_pair hf hq,
    hHarm,add_zero]


/-- The covariant tensor of a spherical scalar gradient is the actual round
Hessian on tangent arguments. -/
theorem covariantGradient_eq_roundHessian {f : LocalAmbient n → ℝ} {q v w : LocalAmbient n}
    (hf : ContDiffAt ℝ 2 f q) (hq : ‖q‖=1) (hv : ⟪q,v⟫_ℝ=0) (hw : ⟪q,w⟫_ℝ=0) :
    ⟪v,covariantDerivative (gradient f) q w⟫_ℝ = roundHessian f q w v := by
  let G := gradient f
  let R := fun y => ⟪G y,y⟫_ℝ
  have hG : DifferentiableAt ℝ G q := by
    let T : (LocalAmbient n →L[ℝ] ℝ) →L[ℝ] LocalAmbient n :=
      (InnerProductSpace.toDual ℝ (LocalAmbient n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact T.differentiableAt.comp q ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt_one)
  have hR : DifferentiableAt ℝ R q := hG.inner ℝ differentiableAt_id
  have hq₀ : q ≠ 0 := by intro h; simp [h] at hq
  have hR₁ := (contDiffAt_radialRetraction (k := 1) hq₀).differentiableAt_one
  have hProj : HasFDerivAt (fun y => roundProjection y (G y))
      (fderiv ℝ G q - (R q • ContinuousLinearMap.id ℝ _ + (fderiv ℝ R q).smulRight q)) q :=
    hG.hasFDerivAt.sub (hR.hasFDerivAt.smul (hasFDerivAt_id q))
  have hProj₀ : HasFDerivAt (fun y => roundProjection y (G y))
      (fderiv ℝ G q - (R q • ContinuousLinearMap.id ℝ _ + (fderiv ℝ R q).smulRight q))
      (radialRetraction q) := by
    rw [radialRetraction_eq_self_of_norm_eq_one hq]
    exact hProj
  have hProj' := hProj₀.comp q hR₁.hasFDerivAt
  have he := DFunLike.congr_fun hProj'.fderiv w
  change fderiv ℝ (radialTangentField G) q w =
      fderiv ℝ G q (fderiv ℝ radialRetraction q w) -
      (R q • fderiv ℝ radialRetraction q w +
        fderiv ℝ R q (fderiv ℝ radialRetraction q w) • q) at he
  have hret : fderiv ℝ radialRetraction q w = w := by
    rw [fderiv_radialRetraction_eq_roundProjection hq,roundProjection,
      real_inner_comm q w,hw,zero_smul,sub_zero]
  rw [hret] at he
  rw [covariantDerivative_tangent_component G hv,he,inner_sub_right,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm q v,hv,mul_zero,add_zero]
  rw [real_inner_comm (fderiv ℝ G q w) v,inner_fderiv_gradient_eq_second hf w v]
  unfold roundHessian
  rw [real_inner_comm v w]
  have hRval : R q = fderiv ℝ f q q := inner_gradient_left
  rw [hRval]

end

end YauGap.Hodge
