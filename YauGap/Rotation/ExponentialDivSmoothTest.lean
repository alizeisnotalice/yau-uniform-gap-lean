module
public import YauGap.Rotation.ExponentialNormalizedStokes

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n

theorem poissonFullTensorDiv_contDiffAt_nonzero {H:V→B}(hH:ContDiff ℝ ∞ H){q:V}(hq:q≠0):
    ContDiffAt ℝ ∞ (poissonFullTensorDiv H) q:=by
  unfold poissonFullTensorDiv poissonTensorDivBasis
  apply ContDiffAt.sum
  intro i _
  unfold poissonTensorDivRow
  have hcol:ContDiff ℝ ∞ (fun y=>H y (coordinateVector i)):=hH.clm_apply contDiff_const
  have hD:=covariantDerivative_contDiffAt_nonzero hcol hq
  have hC:=covariantDerivative_contDiffAt_nonzero (W:=fun _ : V=>coordinateVector i) contDiff_const hq
  have hR:=contDiffAt_radialTangentField hq hcol.contDiffAt
  have hP : ContDiffAt ℝ ∞ (fun z:V=>sphereTangentProjection z (coordinateVector i)) q :=
    (sphereTangentProjection_smooth (n:=n)).contDiffAt.clm_apply contDiffAt_const
  exact (hD.clm_apply hP).add (((traceCLM n).contDiff.contDiffAt.comp q hC).smul hR)

theorem poissonFullTensorDiv_smooth_extension {H:V→B}(hH:ContDiff ℝ ∞ H):
    ∃ Y:V→V,ContDiff ℝ ∞ Y∧∀x:S,Y x=poissonFullTensorDiv H x:=by
  let χ(q:V):ℝ:=Real.smoothTransition (2*‖q‖^2-1)
  have hN:ContDiff ℝ ∞ (fun q:V=>‖q‖^2):=by
    simp_rw [←real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  have hχ:ContDiff ℝ ∞ χ:=Real.smoothTransition.contDiff.comp ((contDiff_const.mul hN).sub contDiff_const)
  let Y(q:V):V:=χ q • poissonFullTensorDiv H q
  refine ⟨Y,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq:q=0
    · subst q
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : V=>(0:V)) 0).congr_of_eventuallyEq
      have hF:Continuous (fun q:V=>2*‖q‖^2-1):=(continuous_const.mul hN.continuous).sub continuous_const
      have h0:2*‖(0:V)‖^2-1<0:=by norm_num
      filter_upwards [hF.continuousAt.tendsto (Iio_mem_nhds h0)] with z hz
      change Real.smoothTransition (2*‖z‖^2-1) • poissonFullTensorDiv H z=0
      rw [Real.smoothTransition.zero_of_nonpos hz.le,zero_smul]
    · exact hχ.contDiffAt.smul (poissonFullTensorDiv_contDiffAt_nonzero hH hq)
  · intro x
    have hx:‖(x:V)‖=1:=mem_sphere_zero_iff_norm.mp x.property
    change Real.smoothTransition (2*‖(x:V)‖^2-1) • poissonFullTensorDiv H x=poissonFullTensorDiv H x
    rw [hx]
    norm_num [Real.smoothTransition.one_of_one_le]

theorem poissonFullTensorDiv_tangent (H:V→B)(q:V)(hq:‖q‖=1):
    ⟪q,poissonFullTensorDiv H q⟫_ℝ=0:=by
  unfold poissonFullTensorDiv poissonTensorDivBasis
  rw [inner_sum]
  apply Finset.sum_eq_zero
  intro i _
  unfold poissonTensorDivRow
  rw [inner_add_right,real_inner_smul_right,inner_radialTangentField_position,mul_zero,add_zero]
  rw [real_inner_comm]
  exact inner_sphereTangentProjection_position hq _

end YauGap.Rotation
