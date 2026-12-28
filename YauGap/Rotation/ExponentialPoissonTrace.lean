module
public import YauGap.Rotation.ExponentialSmoothedDivergence
public import YauGap.Rotation.ExponentialPhysicalDivergence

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

theorem covariantCoordinates_one_pair (T:B):
    ⟪covariantCoordinates (1:B),covariantCoordinates T⟫_ℝ=traceCLM n T:=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  rw [PiLp.inner_apply,Fintype.sum_prod_type,traceCLM_apply,LinearMap.trace_eq_sum_inner _ b]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single i]
  · change ⟪⟪b i,b i⟫_ℝ,⟪b i,T (b i)⟫_ℝ⟫_ℝ=_
    rw [real_inner_self_eq_norm_sq,b.orthonormal.1]
    simp [Real.inner_apply]
  · intro j _ hne
    change ⟪⟪b i,b j⟫_ℝ,⟪b i,T (b j)⟫_ℝ⟫_ℝ=0
    rw [b.orthonormal.2 hne.symm,inner_zero_left]
  · simp

theorem traceComplement_pair (q u:V)(T:B)(hT:T q=0):
    ⟪covariantCoordinates (sphereTangentProjection q-InnerProductSpace.rankOne ℝ u u),covariantCoordinates T⟫_ℝ=
     traceCLM n T-⟪u,T u⟫_ℝ:=by
  have hP:sphereTangentProjection q=(1:B)-InnerProductSpace.rankOne ℝ q q:=by
    apply ContinuousLinearMap.ext
    intro z
    rw [sphereTangentProjection_apply]
    rfl
  rw [hP,covariantCoordinates_sub,covariantCoordinates_sub,inner_sub_left,inner_sub_left,
    covariantCoordinates_one_pair,covariantCoordinates_rankOne_pair,covariantCoordinates_rankOne_pair,hT,inner_zero_right,sub_zero]

theorem rotateTensor_sphereTangentProjection (e:V≃ₗᵢ[ℝ]V):
    rotateTensor e sphereTangentProjection=sphereTangentProjection:=by
  funext q
  apply ContinuousLinearMap.ext
  intro u
  change e (sphereTangentProjection (e.symm q) (e.symm u))=sphereTangentProjection q u
  rw [sphereTangentProjection_apply,sphereTangentProjection_apply,map_sub,map_smul,e.apply_symm_apply,e.apply_symm_apply,e.symm.inner_map_map]

theorem sphereTangentProjection_div_zero (q:V)(hq:‖q‖=1):
    poissonFullTensorDiv sphereTangentProjection q=0:=by
  let K:Submodule ℝ V:=ℝ ∙ q
  let e:=K.reflection
  have he:e q=q:=Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self q)
  have h:=poissonFullTensorDiv_rotate e sphereTangentProjection_smooth q hq
  rw [rotateTensor_sphereTangentProjection,he] at h
  let z:=poissonFullTensorDiv sphereTangentProjection q
  have hz:⟪q,z⟫_ℝ=0:=poissonFullTensorDiv_tangent sphereTangentProjection q hq
  have hzK:z∈Kᗮ:=Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz
  have hneg:e z= -z:=Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hzK
  change z=e z at h
  rw [hneg] at h
  have h2:(2:ℝ) • z=0:=by
    rw [two_smul]
    calc
      z+z=(-z)+z:=congrArg (fun u=>u+z) h
      _=0:=neg_add_cancel z
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

theorem regularHessian_trace_closure {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    (s:Bool){f:V→ℝ}(hf:∀q∈closure (YauGap.Separation.region M c s),ContDiffAt ℝ ∞ f q)
    (hE:∀q∈closure (YauGap.Separation.region M c s),∀ᶠ y in 𝓝 q,fderiv ℝ f y y=0)
    {d:ℝ}(hL:∀q∈YauGap.Separation.region M c s,Laplacian.laplacian f q=d)
    {q:V}(hq: q∈closure (YauGap.Separation.region M c s)):
    traceCLM n (covariantDerivative (gradient f) q)=d:=by
  have hqs:q∈sphere (0:V) 1:=closure_minimal ((YauGap.Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere hq
  have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp hqs
  have hq0:q≠0:=by intro h; simp [h] at hq1
  have hG:ContDiffAt ℝ ∞ (radialTangentField (gradient f)) q:=by
    apply contDiffAt_radialTangentField hq0
    rw [radialRetraction_eq_self_of_norm_eq_one hq1]
    exact contDiffAt_sphereGradient_of_contDiffAt (hf q hq)
  have hD:ContinuousAt (fun y=>covariantDerivative (gradient f) y) q:=
    sphereTangentProjection_smooth.continuous.continuousAt.mul (hG.continuousAt_fderiv (by simp))
  let g(q:V):ℝ:=traceCLM n (covariantDerivative (gradient f) q)
  have hC:ContinuousAt g q:=(traceCLM n).continuous.continuousAt.comp hD
  haveI:NeBot (𝓝[YauGap.Separation.region M c s] q):=mem_closure_iff_nhdsWithin_neBot.mp hq
  have h₁:Tendsto g (𝓝[YauGap.Separation.region M c s] q) (𝓝 (g q)):=hC.continuousWithinAt
  have h₂:Tendsto g (𝓝[YauGap.Separation.region M c s] q) (𝓝 d):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (actual_regularHessian_trace_constant hM hc s hf hE hL hy).symm
  exact tendsto_nhds_unique h₁ h₂

theorem poissonTensorField_trace {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (YauGap.Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈YauGap.Separation.region M c s→Laplacian.laplacian (f s) q=d)(x:S):
    traceCLM n (poissonTensorField M c f x)=d:=by
  classical
  by_cases hx:(x:V)∈YauGap.Separation.region M c false
  · unfold poissonTensorField
    rw [eqOn_glueSphereRegions _ false hx]
    exact regularHessian_trace_closure hM hc false (hf false) (hE false) (hL false) (subset_closure hx)
  · have ht:(x:V)∈closure (YauGap.Separation.region M c true):=by
      by_cases hm:(x:V)∈M
      · rw [hc.region_closure hM true]
        exact Or.inr hm
      · have he:(x:V)∈sphere (0:V) 1\M:=⟨x.property,hm⟩
        rw [←YauGap.Separation.region_union M c] at he
        exact subset_closure (he.resolve_left hx)
    unfold poissonTensorField glueSphereRegions
    rw [piecewise_eq_of_notMem _ _ _ hx]
    exact regularHessian_trace_closure hM hc true (hf true) (hE true) (hL true) ht

end YauGap.Rotation
