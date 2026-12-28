module
public import YauGap.Rotation.ExponentialPoissonTrace
public import YauGap.Green.Gradient

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

theorem physicalSurfaceNormal_tangent_ae {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c):
    ∀ᵐ x:S∂sphericalSurfaceMeasure M,⟪(x:V),physicalSurfaceNormal M c x⟫_ℝ=0:=by
  filter_upwards [sphericalSurfaceMeasure_ae hM] with x hx
  rw [physicalSurfaceNormal,if_pos hx]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (outwardSphereNormal_spec hM hc hx).2.2.1

theorem physicalSurfaceGradient_tangent {M:Set V}(hM:Hypersurface M){b:V→ℝ}(hb:ContDiff ℝ ∞ b)(x:S):
    ⟪(x:V),physicalSurfaceGradient M b x⟫_ℝ=0:=by
  unfold physicalSurfaceGradient
  by_cases hx:(x:V)∈M
  · rw [if_pos hx]
    obtain ⟨U,X,hX,u,hu,he⟩:=hM.2.2.2.1 x hx
    rw [←he]
    rw [←YauGap.Green.push_gradCoeffs hX hu (hb.differentiable (by simp) _)]
    exact inner_position_derivative_eq_zero ((hX.2.1.contDiffAt (hX.1.mem_nhds hu)).differentiableAt (by simp))
      (Filter.eventually_of_mem (hX.1.mem_nhds hu) fun v hv=>hM.2.2.1 _ (YauGap.Area.patch_image_subset hX Subset.rfl (mem_image_of_mem _ hv))) _
  · rw [if_neg hx,inner_zero_right]

/-- True charge mass equals the common compensated Laplacian after the same
physical sphere-area normalization (a consequence of the actual weak
Hessian jump against the tangent metric). -/
theorem poissonCharge_mass {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (YauGap.Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈YauGap.Separation.region M c s→Laplacian.laplacian (f s) q=d)
    {a b:V→ℝ}(hTrace:∀s,EqOn (f s) a M)(hCharge:EqOn b (sphereTraceCharge M c f) M)
    (hb:ContDiff ℝ ∞ b):
    (∫x:S,b x∂sphericalSurfaceMeasure M)=d:=by
  have ht(q:V)(hq:‖q‖=1)(u:V):⟪q,sphereTangentProjection q u⟫_ℝ=0:=
    (real_inner_comm _ _).trans (inner_sphereTangentProjection_position hq u)
  have hW:=normalized_poisson_weak_tensor hM hc hf hTrace hCharge hb (H:=sphereTangentProjection) sphereTangentProjection_smooth ht
  have hLHS:(∫x:S,⟪covariantCoordinates (physicalSurfaceTensor M c b x),covariantCoordinates (sphereTangentProjection x)⟫_ℝ∂sphericalSurfaceMeasure M)=
    ∫x:S,b x∂sphericalSurfaceMeasure M:=by
    apply integral_congr_ae
    filter_upwards [physicalSurfaceNormal_tangent_ae hM hc] with x hx
    have hN:‖physicalSurfaceNormal M c x‖=1:=(physicalSurfaceNormal_measurable_unit hM hc).2 x
    rw [physicalSurfaceTensor,covariantCoordinates_charge_rankOne_pair,sphereTangentProjection_apply,
      hx,zero_smul,sub_zero,real_inner_self_eq_norm_sq,hN,one_pow,mul_one]
  have hRHS:(∫x:S,⟪covariantCoordinates (poissonTensorField M c f x),covariantCoordinates (sphereTangentProjection x)⟫_ℝ∂ρ)=d:=by
    calc
      _=∫x:S,d∂ρ:=by
        apply integral_congr_ae
        exact ae_of_all _ fun x=>by
          change ⟪covariantCoordinates (poissonTensorField M c f x),covariantCoordinates (sphereTangentProjection (x:V))⟫_ℝ=d
          rw [real_inner_comm]
          have hP:=traceComplement_pair (x:V) (0:V) (poissonTensorField M c f x) (poissonTensorField_radial_zero f x)
          have hzero:InnerProductSpace.rankOne ℝ (0:V) (0:V)=(0:B):=by ext z; simp [InnerProductSpace.rankOne_apply]
          simp only [map_zero,inner_zero_left,sub_zero,hzero] at hP
          rw [hP,poissonTensorField_trace hM hc hf hE hL]
      _=d:=by simp
  have hZ:(∫x:S,⟪poissonVectorField M c f x,poissonFullTensorDiv sphereTangentProjection x⟫_ℝ∂ρ)=0:=by
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun x=>by
      change ⟪poissonVectorField M c f x,poissonFullTensorDiv sphereTangentProjection x⟫_ℝ=0
      rw [sphereTangentProjection_div_zero _ (mem_sphere_zero_iff_norm.mp x.property),inner_zero_right]
  rw [hLHS,hRHS,hZ,add_zero] at hW
  exact hW

theorem smoothTensorAction_trace (U:G)(T:B):
    traceCLM n (smoothTensorAction (stabilizerValue 0 U) T)=traceCLM n T:=by
  rw [smoothTensorAction_unitary,traceCLM_apply,traceCLM_apply]
  let e:=Unitary.linearIsometryEquiv U.1
  change LinearMap.trace ℝ V ((e.toLinearEquiv).conj T.toLinearMap)=_
  exact LinearMap.trace_conj' T.toLinearMap e.toLinearEquiv

theorem smoothVolumeTensor_trace_const (μ:Measure G)[IsProbabilityMeasure μ]
    {D:B→ℝ}(hD:Continuous D)(hMass:∫U:G,D (stabilizerValue 0 U)∂μ=1)
    {T:S→B}(hT:Measurable T){C:ℝ}(hTB:∀x,‖T x‖≤C){d:ℝ}(hTrace:∀x:S,traceCLM n (T x)=d)(x:S):
    traceCLM n (smoothVolumeReceiver μ D smoothTensorAction T x)=d:=by
  let F(U:G):B×B:=(stabilizerValue 0 U,T (rotationEvaluation x U⁻¹))
  let L(p:B×B):B:=D p.1 • smoothTensorAction p.1 p.2
  have hF:Measurable F:=(isometry_stabilizerValue (0:V)).continuous.measurable.prodMk
    (hT.comp ((measurable_rotationEvaluation x).comp measurable_inv))
  have hFB(U:G):‖F U‖≤max 1 C:=by
    change ‖(stabilizerValue 0 U,T (rotationEvaluation x U⁻¹))‖≤_
    rw [Prod.norm_def]
    exact max_le ((norm_unitary_le_one U.1.property).trans (le_max_left _ _)) ((hTB _).trans (le_max_right _ _))
  have hL:Continuous L:=(hD.comp continuous_fst).smul smoothTensorAction_smooth.continuous
  have hI:Integrable (fun U=>L (F U)) μ:=integrable_continuous_comp_bounded hF hFB hL
  change traceCLM n (∫U,L (F U)∂μ)=_
  rw [←(traceCLM n).integral_comp_comm hI]
  calc
    _=∫U:G,D (stabilizerValue 0 U)*d∂μ:=by
      apply integral_congr_ae
      apply ae_of_all
      intro U
      change traceCLM n (D (stabilizerValue 0 U) • smoothTensorAction (stabilizerValue 0 U) (T (rotationEvaluation x U⁻¹)))=_
      rw [map_smul,smoothTensorAction_trace,hTrace,smul_eq_mul]
    _=d:=by rw [integral_mul_const,hMass,one_mul]

end YauGap.Rotation
