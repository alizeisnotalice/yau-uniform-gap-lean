module

public import YauGap.Rotation.WedgeTangentialCoefficient

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real Function
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem wedge_green_weighted_linear {M:Set V} (hM:Hypersurface M) (b:V)
    {J w:V→ℝ} (hJ:ContDiff ℝ 1 J) (hJc:HasCompactSupport J)
    (hw:ContDiff ℝ 1 w) :
    (∫ y,w y*⟪surfaceGradient M J y,b⟫_ℝ ∂surfaceMeasure M)=
      ∫ y,J y*((n:ℝ)*w y*⟪b,y⟫_ℝ-⟪surfaceGradient M w y,b⟫_ℝ) ∂surfaceMeasure M := by
  let μ:=surfaceMeasure M
  have hC (g:V→ℝ) (hg:ContDiff ℝ 1 g) := continuousOn_surfaceGradient hM.2.2.2.1 hg
  have hI (g f:V→ℝ) (hg:ContDiff ℝ 1 g) (hf:ContDiff ℝ 1 f) :
      Integrable (fun y=>g y*⟪surfaceGradient M f y,b⟫_ℝ) μ :=
    surface_integrable_of_continuousOn hM (hg.continuous.continuousOn.mul ((hC f hf).inner continuousOn_const))
  have hR : Integrable (fun y=>J y*((n:ℝ)*w y*⟪b,y⟫_ℝ)) μ :=
    surface_integrable_of_continuousOn hM
      (hJ.continuous.continuousOn.mul ((continuous_const.mul hw.continuous).mul (innerSL ℝ b).continuous).continuousOn)
  have hProd := hw.mul hJ
  have hh:=wedge_green_linear_C1_compact hM b hProd hJc.mul_left
  have he : (∫ y,fderiv ℝ (fun y=>w y*J y) y (surfaceTangent M y b) ∂μ)=
      ∫ y,w y*⟪surfaceGradient M J y,b⟫_ℝ+J y*⟪surfaceGradient M w y,b⟫_ℝ ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    rw [←wedge_surfaceGradient_pair hM hy,local_surfaceGradient_product M _ _ y
      (hw.differentiable (by simp) _) (hJ.differentiable (by simp) _),inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rw [he,integral_add (hI w J hw hJ) (hI J w hJ hw)] at hh
  have hR' : (n:ℝ)*(∫ y,(w y*J y)*⟪b,y⟫_ℝ ∂μ)=
      ∫ y,J y*((n:ℝ)*w y*⟪b,y⟫_ℝ) ∂μ := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by ring
  change _=_*(∫ y,(w y*J y)*⟪b,y⟫_ℝ ∂μ) at hh
  rw [hR'] at hh
  simp_rw [mul_sub]
  rw [integral_sub hR (hI J w hJ hw)]
  linarith

/-- Exact source-transport algebra: only the two minimal coordinate gradients
are needed. -/
theorem wedge_transport_pair_algebra {x y z:V} (v:V) (hs:⟪x,y⟫_ℝ∈Icc 0 1) :
    ⟪directSphereTransport y x z,v⟫_ℝ=
      ⟪z,v⟫_ℝ-wedgeTransportCoeff x v y*⟪z,x⟫_ℝ := by
  rw [directSphereTransport,inner_sub_left,real_inner_smul_left,inner_add_left,
    wedgeTransportCoeff_value v hs]
  have h1 : ⟪x,z⟫_ℝ=⟪z,x⟫_ℝ := real_inner_comm _ _
  have h2 : ⟪x,v⟫_ℝ=⟪v,x⟫_ℝ := real_inner_comm _ _
  have h3 : ⟪y,v⟫_ℝ=⟪v,y⟫_ℝ := real_inner_comm _ _
  rw [h1,h2,h3]
  ring

end YauGap.Rotation
