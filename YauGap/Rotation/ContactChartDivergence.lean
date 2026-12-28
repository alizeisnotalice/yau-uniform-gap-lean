module

public import YauGap.Rotation.ContactLocalExtension
public import YauGap.Green.Divergence

/-! Divergence identity for an arbitrary smooth scalar function on the
parameter chart itself (not just the restriction of a globally smooth
ambient function). This is the drift identity required for log-distance
upper support tests. -/
@[expose] public noncomputable section
open YauGap.Geometry Filter Set Function Matrix
open scoped ContDiff Topology InnerProductSpace BigOperators Matrix
namespace YauGap.Rotation
open YauGap

variable {n:ℕ} {M:Set (E (n+2))} {O:Set (E n)}
  {X:E n→E (n+2)} {x:E n}

def chartGradCoeffs (X:E n→E (n+2)) (f:E n→ℝ) (x:E n) : E n :=
  ∑ i, ((metric X x)⁻¹ *ᵥ fun j=>fderiv ℝ f x (coordinateVector j)) i • coordinateVector i

def chartGradAlong (X:E n→E (n+2)) (f:E n→ℝ) (x:E n) : E (n+2) :=
  fderiv ℝ X x (chartGradCoeffs X f x)

theorem chartGradCoeffs_smoothAt (hX:Patch M O X) (hx:x∈O)
    {f:E n→ℝ} (hf:ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (chartGradCoeffs X f) x := by
  have hb (j:Fin n):ContDiffAt ℝ 1 (fun y=>fderiv ℝ f y (coordinateVector j)) x:=
    (ContinuousLinearMap.apply ℝ ℝ (coordinateVector j)).contDiff.contDiffAt.comp x
      (hf.fderiv_right (by norm_num))
  unfold chartGradCoeffs
  apply ContDiffAt.sum
  intro i _
  have hi:ContDiffAt ℝ 1 (fun y=>∑ j,(metric X y)⁻¹ i j * fderiv ℝ f y (coordinateVector j)) x:=
    ContDiffAt.sum fun j _=>((Green.smooth_inverse_metric_entry hX hx i j).of_le (by simp)).mul (hb j)
  exact hi.smul contDiffAt_const

theorem chartGradAlong_smoothAt (hX:Patch M O X) (hx:x∈O)
    {f:E n→ℝ} (hf:ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (chartGradAlong X f) x :=
  ((hX.2.1.contDiffAt (hX.1.mem_nhds hx)).fderiv_right (by simp)).clm_apply
    (chartGradCoeffs_smoothAt hX hx hf)

theorem chartGradAlong_inner_coordinate (hX:Patch M O X) (hx:x∈O)
    (f:E n→ℝ) (k:Fin n) :
    ⟪chartGradAlong X f x,fderiv ℝ X x (coordinateVector k)⟫_ℝ=
      fderiv ℝ f x (coordinateVector k) := by
  let g:=metric X x
  let b : Fin n→ℝ:=fun j=>fderiv ℝ f x (coordinateVector j)
  have hg:(g⁻¹*g)=1:=Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (localGram_det_ne_zero (hX.2.2.1 x hx)))
  have hg':g*g⁻¹=1:=Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    (localGram_det_ne_zero (hX.2.2.1 x hx)))
  change ⟪fderiv ℝ X x (∑ i,(g⁻¹ *ᵥ b) i • coordinateVector i),
     fderiv ℝ X x (coordinateVector k)⟫_ℝ=b k
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left]
  have he:(∑ i,(g⁻¹ *ᵥ b) i*⟪fderiv ℝ X x (coordinateVector i),fderiv ℝ X x (coordinateVector k)⟫_ℝ)=
      (g *ᵥ (g⁻¹ *ᵥ b)) k:=by
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro i _
    change (g⁻¹ *ᵥ b) i*⟪fderiv ℝ X x (coordinateVector i),fderiv ℝ X x (coordinateVector k)⟫_ℝ=
      ⟪fderiv ℝ X x (coordinateVector k),fderiv ℝ X x (coordinateVector i)⟫_ℝ*(g⁻¹ *ᵥ b) i
    rw [real_inner_comm,mul_comm]
  rw [he,Matrix.mulVec_mulVec,hg',Matrix.one_mulVec]

theorem chartGradAlong_inner_tangent (hX:Patch M O X) (hx:x∈O)
    (f:E n→ℝ) (w:E n) :
    ⟪chartGradAlong X f x,fderiv ℝ X x w⟫_ℝ=fderiv ℝ f x w := by
  rw [←(EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w,map_sum,map_sum]
  simp only [map_smul,inner_sum,real_inner_smul_right,smul_eq_mul,
    chartGradAlong_inner_coordinate hX hx]

theorem chartGradAlong_inner_ambient (hX:Patch M O X) (hx:x∈O)
    (f:E n→ℝ) (w:E (n+2)) :
    ⟪chartGradAlong X f x,w⟫_ℝ=fderiv ℝ f x (tangentCoordinate X x w) := by
  rw [←chartGradAlong_inner_tangent hX hx f,fderiv_tangentCoordinate]
  unfold tangentProjection
  rw [←Submodule.inner_starProjection_left_eq_right]
  unfold chartGradAlong
  exact congrArg (fun z:E (n+2)=>⟪z,w⟫_ℝ) (tangentProjection_tangent X x (chartGradCoeffs X f x)).symm

theorem derivative_inner_chartGradAlong (hX:Patch M O X) (hx:x∈O)
    {f:E n→ℝ} (hf:ContDiffAt ℝ 2 f x) (v w:E n) :
    ⟪fderiv ℝ (chartGradAlong X f) x v,fderiv ℝ X x w⟫_ℝ=
     localSecond f x v w-⟪chartGradAlong X f x,localSecond X x v w⟫_ℝ := by
  have heq:(fun y=>⟪chartGradAlong X f y,fderiv ℝ X y w⟫_ℝ)=ᶠ[𝓝 x]
      fun y=>fderiv ℝ f y w:=by
    filter_upwards [hX.1.mem_nhds hx] with y hy
    exact chartGradAlong_inner_tangent hX hy f w
  have hX' := hX.2.1.contDiffAt (hX.1.mem_nhds hx)
  have hdX:=(hX'.fderiv_right (m:=1) (by simp)).differentiableAt_one
  have hdF:=(hf.fderiv_right (m:=1) (by norm_num)).differentiableAt_one
  have hw:=hasFDerivAt_const (𝕜:=ℝ) w x
  have hp:=((chartGradAlong_smoothAt hX hx hf).differentiableAt (by simp)).hasFDerivAt.inner ℝ
      (hdX.hasFDerivAt.clm_apply hw)
  have hq:=hdF.hasFDerivAt.clm_apply hw
  have he:=congrArg (fun L:E n→L[ℝ]ℝ=>L v)
    (hp.fderiv.symm.trans ((heq.fderiv_eq (𝕜:=ℝ)).trans hq.fderiv))
  change ⟪chartGradAlong X f x,fderiv ℝ X x 0+localSecond X x v w⟫_ℝ+
      ⟪fderiv ℝ (chartGradAlong X f) x v,fderiv ℝ X x w⟫_ℝ=
      fderiv ℝ f x 0+localSecond f x v w at he
  simp only [map_zero,zero_add] at he
  exact eq_sub_of_add_eq (by rw [add_comm,he])

theorem chartDivergence_chartGradAlong (hX:Patch M O X) (hx:x∈O)
    {f:E n→ℝ} (hf:ContDiffAt ℝ 2 f x) :
    chartDivergence X (chartGradAlong X f) x=localLaplacian X f x := by
  let T:=fun (i j:Fin n)=>localSecond X x (coordinateVector i) (coordinateVector j)
  let L:=(innerSL ℝ (chartGradAlong X f x)).toLinearMap
  unfold chartDivergence
  simp_rw [derivative_inner_chartGradAlong hX hx hf,metricTrace_sub]
  apply congrArg (fun a=>metricTrace (localGram X x)
    (fun i j=>localSecond f x (coordinateVector i) (coordinateVector j))-a)
  exact (map_metricTrace L (localGram X x) T).symm.trans (chartGradAlong_inner_ambient hX hx f _)

theorem chartDivergence_weightedPullback (hX:Patch M O X) (hx:x∈O)
    {f:E n→ℝ} (hf:ContDiffAt ℝ 2 f x) :
    Green.euclideanDivergence (fun y=>Area.jacobian X y•chartGradCoeffs X f y) x=
      Area.jacobian X x*localLaplacian X f x := by
  rw [←chartDivergence_chartGradAlong hX hx hf]
  exact (chartJacobian_mul_chartDivergence_pushforward
    ((hX.2.1.contDiffAt (hX.1.mem_nhds hx)).of_le (by simp))
    ((chartGradCoeffs_smoothAt hX hx hf).differentiableAt (by simp)) (hX.2.2.1 x hx)).symm

end YauGap.Rotation
