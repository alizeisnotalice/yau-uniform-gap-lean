module
public import YauGap.Rotation.SurfaceDivergenceTraceBound

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- True intrinsic distributional coordinate pairing for a C¹, not
necessarily compactly supported, scalar function on the compact M. -/
theorem surfaceDivergence_C1_coordinate_ibp {M:Set V}(hM:Hypersurface M)
    {f b:V→ℝ}(hf:ContDiff ℝ 1 f)(hb:ContDiff ℝ 1 b)(v:V):
    (∫ y,b y*⟪surfaceGradient M f y,v⟫_ℝ∂surfaceMeasure M)=
      ∫ y,f y*((n:ℝ)*b y*⟪v,y⟫_ℝ-⟪surfaceGradient M b y,v⟫_ℝ)∂surfaceMeasure M:=by
  let μ:=surfaceMeasure M
  let χ:=surfaceKernelBump n
  let g(y:V):ℝ:=χ y*(b y*f y)
  have hg:ContDiff ℝ 1 g:=(show ContDiff ℝ 1 (χ:V→ℝ) from χ.contDiff).mul (hb.mul hf)
  have hgc:HasCompactSupport g:=χ.hasCompactSupport.mul_right
  have hEq(y:V)(hy:y∈M):g=ᶠ[𝓝 y] fun z=>b z*f z:=by
    have hU:y∈ball (0:V) (3/2):=by
      rw [mem_ball,dist_zero_right,hM.2.2.1 y hy];norm_num
    filter_upwards [isOpen_ball.mem_nhds hU] with z hz
    change χ z*(b z*f z)=_
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz),one_mul]
  have hG:=wedge_green_linear_C1_compact hM v hg hgc
  have hI:Integrable (fun y=>b y*⟪surfaceGradient M f y,v⟫_ℝ) μ:=
    surface_integrable_of_continuousOn hM (hb.continuous.continuousOn.mul
      ((continuousOn_surfaceGradient hM.2.2.2.1 hf).inner continuousOn_const))
  have hJ:Integrable (fun y=>f y*⟪surfaceGradient M b y,v⟫_ℝ) μ:=
    surface_integrable_of_continuousOn hM (hf.continuous.continuousOn.mul
      ((continuousOn_surfaceGradient hM.2.2.2.1 hb).inner continuousOn_const))
  have hK:Integrable (fun y=>f y*((n:ℝ)*b y*⟪v,y⟫_ℝ)) μ:=
    surface_integrable_of_continuousOn hM (hf.continuous.mul
      ((continuous_const.mul hb.continuous).mul (innerSL ℝ v).continuous)).continuousOn
  have hL:(∫ y,fderiv ℝ g y (surfaceTangent M y v)∂μ)=
      ∫ y,b y*⟪surfaceGradient M f y,v⟫_ℝ+f y*⟪surfaceGradient M b y,v⟫_ℝ∂μ:=by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    rw [←wedge_surfaceGradient_pair hM hy v g]
    have he:surfaceGradient M g y=surfaceGradient M (fun z=>b z*f z) y:=by
      unfold surfaceGradient gradient;rw [(hEq y hy).fderiv_eq]
    rw [he,local_surfaceGradient_product M _ _ y (hb.differentiable_one y) (hf.differentiable_one y),
      inner_add_left,real_inner_smul_left,real_inner_smul_left]
  have hR:(n:ℝ)*∫ y,g y*⟪v,y⟫_ℝ∂μ=∫ y,f y*((n:ℝ)*b y*⟪v,y⟫_ℝ)∂μ:=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    rw [(hEq y hy).self_of_nhds];ring
  rw [hL,hR,integral_add hI hJ] at hG
  have hEq':(fun y=>f y*((n:ℝ)*b y*⟪v,y⟫_ℝ-⟪surfaceGradient M b y,v⟫_ℝ))=
    fun y=>f y*((n:ℝ)*b y*⟪v,y⟫_ℝ)-f y*⟪surfaceGradient M b y,v⟫_ℝ:=by funext y;ring
  rw [hEq',integral_sub hK hJ]
  linarith

/-- Strong convergence in the physical surface L² metric of both the
literal scalar integral and its gradient, and the exact weak derivative
identity identifying the projected kernel limit with the true trace
gradient. The fixed-surface constants are used only for dominated limits. -/
theorem surfaceKernelTraceGradient_weak {M P:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {weight t D E κ:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hE:0≤E)(hκ:0≤κ)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    {G:V→ℝ}(hG:ContDiff ℝ 1 G)(hP:MeasurableSet P)
    (hSupport:∀ y∈M,y∉P→G y=0∧surfaceGradient M G y=0)
    (hRow:∀ x∈M,∀ s,0<s→s≤t→((surfaceMeasure M).restrict P) (ball x s)≤ENNReal.ofReal (κ*s^n)):
    let U:=wedgeActualPotential M weight t k G
    let L:=surfaceKernelTraceGradient M c weight t k G
    (Tendsto (fun j=>∫ y,‖surfaceRegularizedPotential M weight t k G j y-U y‖^2∂surfaceMeasure M) atTop (𝓝 0)) ∧
    (Tendsto (fun j=>∫ y,‖surfaceGradient M (surfaceRegularizedPotential M weight t k G j) y-L y‖^2∂surfaceMeasure M) atTop (𝓝 0)) ∧
    ∀ (b:V→ℝ),ContDiff ℝ 1 b→∀ v:V,
      (∫ y,b y*⟪L y,v⟫_ℝ∂surfaceMeasure M)=
      ∫ y,U y*((n:ℝ)*b y*⟪v,y⟫_ℝ-⟪surfaceGradient M b y,v⟫_ℝ)∂surfaceMeasure M:=by
  dsimp only
  let μ:=surfaceMeasure M
  let U:=wedgeActualPotential M weight t k G
  let L:=surfaceKernelTraceGradient M c weight t k G
  let F:=surfaceRegularizedPotential M weight t k G
  let H(j:ℕ):V→V:=surfaceGradient M (F j)
  letI:IsFiniteMeasure μ:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hMems:∀ᵐ y∂μ,y∈M:=ae_restrict_mem hM.1.measurableSet
  have hF(j:ℕ):ContDiff ℝ 1 (F j):=surfaceRegularizedPotential_contDiff hM hw ht htπ hI hG j
  have hH(j:ℕ):ContinuousOn (H j) M:=continuousOn_surfaceGradient hM.2.2.2.1 (hF j)
  have hU(y:V)(hy:y∈M):Tendsto (fun j=>F j y) atTop (𝓝 (U y)):=
    surfaceRegularizedPotential_pointwise hM hn hw ht htπ hD hκ hI hK
      (hM.2.2.1 y hy) hG hP (fun z hz hzP=>(hSupport z hz hzP).1) (hRow y hy)
  have hL(y:V)(hy:y∈M):Tendsto (fun j=>H j y) atTop (𝓝 (L y)):=
    surfaceKernelTraceGradient_pointwise hM hn hc hw ht htπ hD hE hκ hI hK hKd hy hG hP hSupport (hRow y hy)
  have hUm:AEStronglyMeasurable U μ:=aestronglyMeasurable_of_tendsto_ae atTop
    (fun j=>(hF j).continuous.aestronglyMeasurable) (hMems.mono fun y hy=>hU y hy)
  have hLm:AEStronglyMeasurable L μ:=aestronglyMeasurable_of_tendsto_ae atTop
    (fun j=>(hH j).aestronglyMeasurable hM.1.measurableSet) (hMems.mono fun y hy=>hL y hy)
  obtain ⟨B,hB,hbound⟩:=surfaceRegularizedPotential_uniform_bound hM hn hc hw ht htπ hD hE hκ hI hK hKd hG hP hSupport hRow
  have hUbd(y:V)(hy:y∈M):‖U y‖≤B:=le_of_tendsto (hU y hy).norm (Eventually.of_forall fun j=>(hbound j y hy).1)
  have hLbd(y:V)(hy:y∈M):‖L y‖≤B:=le_of_tendsto (hL y hy).norm (Eventually.of_forall fun j=>(hbound j y hy).2)
  have hFu:Tendsto (fun j=>∫ y,‖F j y-U y‖^2∂μ) atTop (𝓝 0):=by
    rw [←show (∫ y,(0:ℝ)∂μ)=0 by simp]
    apply tendsto_integral_of_dominated_convergence (fun _=>(2*B)^2)
    · intro j
      have hm:=((hF j).continuous.aestronglyMeasurable.sub hUm).norm
      exact (hm.mul hm).congr (ae_of_all _ fun y=>by
        change ‖F j y-U y‖*‖F j y-U y‖=‖F j y-U y‖^2
        ring)
    · exact integrable_const _
    · intro j
      filter_upwards [hMems] with y hy
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (by linarith [(hbound j y hy).1,hUbd y hy])) 2
    · filter_upwards [hMems] with y hy
      simpa using ((hU y hy).sub (show Tendsto (fun _:ℕ=>U y) atTop (𝓝 (U y)) from tendsto_const_nhds)).norm.pow 2
  have hHu:Tendsto (fun j=>∫ y,‖H j y-L y‖^2∂μ) atTop (𝓝 0):=by
    rw [←show (∫ y,(0:ℝ)∂μ)=0 by simp]
    apply tendsto_integral_of_dominated_convergence (fun _=>(2*B)^2)
    · intro j
      have hm:=(((hH j).aestronglyMeasurable hM.1.measurableSet).sub hLm).norm
      exact (hm.mul hm).congr (ae_of_all _ fun y=>by
        change ‖H j y-L y‖*‖H j y-L y‖=‖H j y-L y‖^2
        ring)
    · exact integrable_const _
    · intro j
      filter_upwards [hMems] with y hy
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_sub_le _ _).trans (by linarith [(hbound j y hy).2,hLbd y hy])) 2
    · filter_upwards [hMems] with y hy
      simpa using ((hL y hy).sub (show Tendsto (fun _:ℕ=>L y) atTop (𝓝 (L y)) from tendsto_const_nhds)).norm.pow 2
  refine ⟨hFu,hHu,?_⟩
  intro b hb v
  let Z(y:V):ℝ:=(n:ℝ)*b y*⟪v,y⟫_ℝ-⟪surfaceGradient M b y,v⟫_ℝ
  have hZ:ContinuousOn Z M:=(((continuous_const.mul hb.continuous).mul (innerSL ℝ v).continuous).continuousOn).sub
    ((continuousOn_surfaceGradient hM.2.2.2.1 hb).inner continuousOn_const)
  obtain ⟨A,hA⟩:=(hM.1.image_of_continuousOn hZ.norm).bddAbove
  obtain ⟨C,hC⟩:=(hM.1.image hb.continuous.norm).bddAbove
  have h1:Tendsto (fun j=>∫ y,b y*⟪H j y,v⟫_ℝ∂μ) atTop (𝓝 (∫ y,b y*⟪L y,v⟫_ℝ∂μ)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>max 0 C*B*‖v‖)
    · intro j
      exact hb.continuous.aestronglyMeasurable.mul (((hH j).inner continuousOn_const).aestronglyMeasurable hM.1.measurableSet)
    · exact integrable_const _
    · intro j
      filter_upwards [hMems] with y hy
      rw [norm_mul]
      exact mul_le_mul ((hC ⟨y,hy,rfl⟩).trans (le_max_right _ _))
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbound j y hy).2 (norm_nonneg _)))
        (norm_nonneg _) (le_max_left _ _) |>.trans_eq (by ring)
    · filter_upwards [hMems] with y hy
      exact (((((continuous_id.inner (continuous_const (y:=v))).tendsto (L y)).comp (hL y hy))).const_mul _)
  have h2:Tendsto (fun j=>∫ y,F j y*Z y∂μ) atTop (𝓝 (∫ y,U y*Z y∂μ)):=by
    apply tendsto_integral_of_dominated_convergence (fun _=>B*max 0 A)
    · exact fun j=>(hF j).continuous.aestronglyMeasurable.mul (hZ.aestronglyMeasurable hM.1.measurableSet)
    · exact integrable_const _
    · intro j
      filter_upwards [hMems] with y hy
      rw [norm_mul]
      exact mul_le_mul (hbound j y hy).1 ((hA ⟨y,hy,rfl⟩).trans (le_max_right _ _)) (norm_nonneg _) hB
    · filter_upwards [hMems] with y hy
      exact (hU y hy).mul_const _
  have hEq:(fun j=>∫ y,b y*⟪H j y,v⟫_ℝ∂μ)=fun j=>∫ y,F j y*Z y∂μ:=
    funext fun j=>surfaceDivergence_C1_coordinate_ibp hM (hF j) hb v
  rw [hEq] at h1
  exact tendsto_nhds_unique h1 h2

end YauGap.Rotation
