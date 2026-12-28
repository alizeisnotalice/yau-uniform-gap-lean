module

public import YauGap.Rotation.WedgeTangentialGreen
public import YauGap.Hodge.CoordinateTrace
public import YauGap.Geometry.ReillyOutwardNormal

@[expose] public noncomputable section
open MeasureTheory Set Filter Function
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem surfaceDivergence_projection_decompose {M:Set V} (hM:Hypersurface M)
    {q ν:V} (hq:q∈M) (hν:‖ν‖=1) (hn:surfaceTangent M q ν=0)
    (ht:ν∈sphereTangentPlane q) (z:V) :
    z=surfaceTangent M q z+⟪ν,z⟫_ℝ • ν+⟪q,z⟫_ℝ • q := by
  obtain ⟨U,X,hX,u,hu,rfl⟩:=hM.2.2.2.1 q hq
  have hd := (hX.2.1.contDiffAt (hX.1.mem_nhds hu)).differentiableAt (by simp)
  have hs:∀ᶠ w in 𝓝 u, ‖X w‖=1 := Filter.Eventually.mono (hX.1.mem_nhds hu) fun w hw=>
    hM.2.2.1 _ (Area.patch_image_subset hX Subset.rfl ⟨w,hw,rfl⟩)
  have hunit:=hM.2.2.1 _ hq
  have hnormal:ν∈sphericalNormalSpace X u := (normalComponents_at_chart hX hu ν).mp ⟨hn,ht⟩
  have horth:⟪ν,X u⟫_ℝ=0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hnormal.2
  let w := z-⟪X u,z⟫_ℝ • X u
  have hw:⟪w,X u⟫_ℝ=0 := by
    simp [w,inner_sub_left,real_inner_smul_left,hunit,real_inner_comm z (X u)]
  have he := sphereTangent_decompose hd hs (hX.2.2.1 u hu) hν hnormal hw
  have hp:tangentProjection X u (X u)=0 := tangentProjection_position_eq_zero hd hs
  rw [surfaceTangent_eq_chart hX hu]
  change z = tangentProjection X u z + _ + _
  change z-⟪X u,z⟫_ℝ • X u = _ at he
  simp only [w,map_sub,map_smul,hp,smul_zero,sub_zero,inner_sub_right,
    real_inner_smul_right,horth,mul_zero] at he
  exact sub_eq_iff_eq_add.mp he

/-- Finite trace contraction of the derivative of the genuine radial extension. -/
theorem surfaceDivergence_component_trace {M:Set V} (hM:Hypersurface M)
    {q ν:V} (hq:q∈M) (hν:‖ν‖=1) (hn:surfaceTangent M q ν=0)
    (ht:ν∈sphereTangentPlane q) {P:V→V} (hP:ContDiff ℝ ∞ P) :
    (∑ i:Fin (n+2), fderiv ℝ (tangentComponent P i) q (surfaceTangent M q (coordinateVector i))) =
      traceCLM n (covariantDerivative P q)-⟪ν,covariantDerivative P q ν⟫_ℝ := by
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let D := fderiv ℝ (radialTangentField P) q
  let C := covariantDerivative P q
  have hunit:=hM.2.2.1 q hq
  have hDq:D q=0:=fderiv_radialTangentField_self P q
  have htν:⟪q,ν⟫_ℝ=0 := by
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp ht
  simp_rw [tangentComponent_fderiv_apply hP _ hunit]
  change (∑ i,⟪e i,D (surfaceTangent M q (e i))⟫_ℝ)=traceCLM n C-⟪ν,C ν⟫_ℝ
  have he (i:Fin (n+2)): D (surfaceTangent M q (e i))=D (e i)-⟪ν,e i⟫_ℝ • D ν := by
    have hh:=congrArg D (surfaceDivergence_projection_decompose hM hq hν hn ht (e i))
    simp only [map_add,map_smul,hDq,smul_zero,add_zero] at hh
    exact eq_sub_of_add_eq hh.symm
  simp_rw [he,inner_sub_right,real_inner_smul_right,Finset.sum_sub_distrib]
  have hsν:(∑ i,⟪ν,e i⟫_ℝ*⟪e i,D ν⟫_ℝ)=⟪ν,D ν⟫_ℝ :=
    e.sum_inner_mul_inner _ _
  rw [hsν,←covariantDerivative_tangent_component P htν]
  congr 1
  rw [traceCLM_apply,LinearMap.trace_eq_sum_inner _ e]
  change _ = ∑ i,⟪e i,C (e i)⟫_ℝ
  have hC (i:Fin (n+2)):⟪e i,C (e i)⟫_ℝ=⟪e i,D (e i)⟫_ℝ-⟪q,D (e i)⟫_ℝ*⟪e i,q⟫_ℝ := by
    simp only [C,covariantDerivative,ContinuousLinearMap.comp_apply,sphereTangentProjection_apply,
      inner_sub_right,real_inner_smul_right]; rfl
  simp_rw [hC,Finset.sum_sub_distrib]
  have hz:(∑ i,⟪q,D (e i)⟫_ℝ*⟪e i,q⟫_ℝ)=0 := by
    calc
      _ = ⟪q,D (∑ i,⟪e i,q⟫_ℝ • e i)⟫_ℝ := by
        simp only [map_sum,map_smul,inner_sum,real_inner_smul_right]
        apply Finset.sum_congr rfl; intro i hi; ring
      _ = 0 := by rw [e.sum_repr',hDq,inner_zero_right]
  rw [hz,sub_zero]


/-- The actual minimal-surface divergence identity for arbitrary smooth
ambient vector field, projected to the round tangent plane. -/
theorem surface_divergence_ibp {M:Set V} (hM:Hypersurface M)
    {c:Separation.Round n→Bool} (hc:Separation.GlobalSides (Separation.wall M) c)
    {P:V→V} (hP:ContDiff ℝ ∞ P) {b:V→ℝ} (hb:ContDiff ℝ ∞ b) :
    (∫ q,b q*(traceCLM n (covariantDerivative P q)-
      ⟪outwardSphereNormal M c q,covariantDerivative P q (outwardSphereNormal M c q)⟫_ℝ)
      ∂surfaceMeasure M) =
      -(∫ q,⟪surfaceGradient M b q,radialTangentField P q⟫_ℝ ∂surfaceMeasure M) := by
  classical
  let e := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let g (i:Fin (n+2)):V→ℝ := fun q=>b q*tangentComponent P i q
  let μ:=surfaceMeasure M
  have hg (i:Fin (n+2)):ContDiff ℝ ∞ (g i) := hb.mul (contDiff_tangentComponent hP i)
  have hi (i:Fin (n+2)):Integrable (fun q=>fderiv ℝ (g i) q (surfaceTangent M q (e i))) μ := by
    apply surface_integrable_of_continuousOn hM
    have hT:ContinuousOn (fun q=>surfaceTangent M q (e i)) M := by
      simp_rw [←local_surfaceGradient_linear M (e i)]
      exact continuousOn_surfaceGradient hM.2.2.2.1 (innerSL ℝ (e i)).contDiff
    exact ((hg i).continuous_fderiv (by simp)).continuousOn.clm_apply hT
  have hj (i:Fin (n+2)):Integrable (fun q=>g i q*⟪e i,q⟫_ℝ) μ :=
    surface_integrable_of_continuousOn hM ((hg i).continuous.mul (innerSL ℝ (e i)).continuous).continuousOn
  have ha:∀ᵐ q ∂μ,q∈M := ae_restrict_mem hM.1.measurableSet
  have hsum: (∫ q,∑ i,fderiv ℝ (g i) q (surfaceTangent M q (e i)) ∂μ)=0 := by
    rw [integral_finsetSum _ (fun i _=>hi i)]
    have hE (i:Fin (n+2)):(∫ q,fderiv ℝ (g i) q (surfaceTangent M q (e i)) ∂μ)=
        (n:ℝ)*∫ q,g i q*⟪e i,q⟫_ℝ ∂μ := wedge_green_linear_smooth hM (e i) (hg i)
    simp_rw [hE]
    rw [←Finset.mul_sum,←integral_finsetSum _ (fun i _=>hj i)]
    have hz:(∫ q,∑ i,g i q*⟪e i,q⟫_ℝ ∂μ)=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ha] with q hq
      have hq1:=hM.2.2.1 q hq
      simp only [g,tangentComponent_eq P _ hq1]
      simp_rw [mul_assoc]
      rw [←Finset.mul_sum]
      have hh:(∑ i,⟪coordinateVector i,radialTangentField P q⟫_ℝ*⟪e i,q⟫_ℝ)=
          ⟪q,radialTangentField P q⟫_ℝ := by
        calc
          _ = ∑ i,⟪q,e i⟫_ℝ*⟪e i,radialTangentField P q⟫_ℝ := by
            apply Finset.sum_congr rfl; intro i hi
            change ⟪e i,radialTangentField P q⟫_ℝ*⟪e i,q⟫_ℝ=_
            rw [real_inner_comm (e i) q,mul_comm]
          _ = _ := e.sum_inner_mul_inner _ _
      rw [hh,inner_radialTangentField_position,mul_zero]
      rfl
    rw [hz,mul_zero]
  let div (q:V):ℝ := traceCLM n (covariantDerivative P q)-
      ⟪outwardSphereNormal M c q,covariantDerivative P q (outwardSphereNormal M c q)⟫_ℝ
  let t (q:V):ℝ := ⟪surfaceGradient M b q,radialTangentField P q⟫_ℝ
  have hpoint:∀ q∈M,(∑ i,fderiv ℝ (g i) q (surfaceTangent M q (e i)))=b q*div q+t q := by
    intro q hq
    have hν:=outwardSphereNormal_spec hM hc hq
    have hq1:=hM.2.2.1 q hq
    have hd (i:Fin (n+2)):fderiv ℝ (g i) q (surfaceTangent M q (e i))=
        b q*fderiv ℝ (tangentComponent P i) q (surfaceTangent M q (e i))+
        tangentComponent P i q*fderiv ℝ b q (surfaceTangent M q (e i)) := by
      have hh:=((hb.differentiable (by simp) q).hasFDerivAt.mul
        ((contDiff_tangentComponent hP i).differentiable (by simp) q).hasFDerivAt).fderiv
      change fderiv ℝ (g i) q = _ at hh
      rw [hh]; rfl
    simp_rw [hd,Finset.sum_add_distrib,←Finset.mul_sum]
    rw [surfaceDivergence_component_trace hM hq hν.1 hν.2.1 hν.2.2.1 hP]
    change b q*div q+_=b q*div q+t q
    congr 1
    simp_rw [←wedge_surfaceGradient_pair hM hq (e _) b,tangentComponent_eq P _ hq1]
    unfold t
    simp_rw [show ∀ i, coordinateVector i=e i from fun i=>rfl,mul_comm]
    exact e.sum_inner_mul_inner _ _
  have htI:Integrable t μ := by
    apply surface_integrable_of_continuousOn hM
    have he:EqOn (traceRadialExtension P) (radialTangentField P) M :=
      fun q hq=>(traceRadialExtension_eventuallyEq P (hM.2.2.1 q hq)).self_of_nhds
    have hR:ContinuousOn (radialTangentField P) M :=
      (contDiff_traceRadialExtension hP).continuous.continuousOn.congr he.symm
    exact (continuousOn_surfaceGradient hM.2.2.2.1 (hb.of_le (by simp))).inner hR
  have htot:Integrable (fun q=>b q*div q+t q) μ :=
    (integrable_finsetSum _ (fun i _=>hi i)).congr (ha.mono fun q hq=>hpoint q hq)
  have hDI:Integrable (fun q=>b q*div q) μ := by
    convert htot.sub htI using 1
    ext q
    simp only [Pi.sub_apply]; ring
  have hzero:(∫ q,b q*div q+t q ∂μ)=0 :=
    (integral_congr_ae (ha.mono fun q hq=>(hpoint q hq).symm)).trans hsum
  rw [integral_add hDI htI] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

end YauGap.Rotation
