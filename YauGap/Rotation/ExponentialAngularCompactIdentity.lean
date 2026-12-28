module
public import YauGap.Rotation.ExponentialCompactPhysicalDifference
public import YauGap.Rotation.ExponentialAngularScalarDifference

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V
local notation "W" => Measure.real (roundVolume n) univ

theorem normalized_surface_laplacian_mean_zero {M:Set V}(hM:Hypersurface M)
    {b Lb:V→ℝ}(hb:ContDiff ℝ ∞ b)(hLb:ContDiff ℝ ∞ Lb)(hΔ:YauGap.Green.IsLaplacian M b Lb):
    (∫x:S,Lb x∂sphericalSurfaceMeasure M)=0:=by
  have hW:=YauGap.Green.green_first hM hb hLb.continuous.continuousOn hΔ (g:=fun _=>(1:ℝ)) contDiff_const
  have hZ:dirichletForm M b (fun _=>1)=0:=by
    unfold dirichletForm
    simp [surfaceGradient,gradient]
  rw [hZ] at hW
  simp only [one_mul] at hW
  have hZ':(∫q,Lb q∂surfaceMeasure M)=0:=by linarith
  rw [integral_sphericalSurfaceMeasure_ae hM Lb
    (surface_integrable_of_continuousOn hM hLb.continuous.continuousOn).aestronglyMeasurable,hZ',mul_zero]

set_option maxHeartbeats 1200000 in
/-- §5.1 compact formula, with signed integrated-by-parts tangent term.
The actual scalar potential is the negative localized Green with the
same physical normalization, and the only error is the true spatial
constant. The theorem covers every true smooth chamber realization;
the independent smooth charge approximation extends it to all inputs. -/
theorem poisson_angular_compact_identity {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)(hn:2≤n)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (YauGap.Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (YauGap.Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈YauGap.Separation.region M c s→Laplacian.laplacian (f s) q=d)
    {a₀ b Lb:V→ℝ}(ha₀:ContDiff ℝ ∞ a₀)(hb:ContDiff ℝ ∞ b)(hLb:ContDiff ℝ ∞ Lb)(hΔ:YauGap.Green.IsLaplacian M b Lb)
    (hTrace:∀s,EqOn (f s) a₀ M)(hCharge:EqOn b (sphereTraceCharge M c f) M)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {t C:ℝ}(Q:SharpShortHaarApprox μ t)(ht:0<t)(htπ:t≤Real.pi/2)(hC:0≤C)
    [IsInvInvariant (shortHaarProbability μ t)]
    (hI:IntegrableOn (fun l=>shortHaarKernel μ ν w t l*(sphericalRadialAreaRatio V n*Real.sin l^n)) (Icc 0 t))
    (hK:Measurable (radialCompactGreen n (sphericalRadialAreaRatio V n) t (shortHaarKernel μ ν w t)))
    (hK0:∀l,0≤radialCompactGreen n (sphericalRadialAreaRatio V n) t (shortHaarKernel μ ν w t) l)
    (hKsize:∀l∈Ioo 0 t,|radialCompactGreen n (sphericalRadialAreaRatio V n) t (shortHaarKernel μ ν w t) l|≤C*l^(1-(n:ℝ)))
    (hKi:∀y:S,Integrable (fun x:S=>radialCompactGreen n (sphericalRadialAreaRatio V n) t (shortHaarKernel μ ν w t) (sphericalRotationDistance y x)) ρ)
    (hKb:∀y:S,(∫x:S,radialCompactGreen n (sphericalRadialAreaRatio V n) t (shortHaarKernel μ ν w t) (sphericalRotationDistance y x)∂ρ)≤C*t^2)
    (hKD:∀y:S,∀ {φ:V→ℝ},ContDiff ℝ ∞ φ→
      (∫x:S,radialCompactGreen n (sphericalRadialAreaRatio V n) t (shortHaarKernel μ ν w t)
        (sphericalRotationDistance y x)*(-roundLaplacian φ x)∂ρ)=
        φ y-∫U:G,φ (rotationEvaluation y U)∂shortHaarProbability μ t):
    let m:=sphericalSurfaceMeasure M
    let T:=poissonTensorField M c f
    let N:=physicalSurfaceNormal M c
    let I:=shortHaarProbability μ t
    let U(x:S):ℝ:= -(W⁻¹*wedgeActualPotential M (sphericalRadialAreaRatio V n) t (shortHaarKernel μ ν w t) b x)
    ∃ e:ℝ, |e|≤(n:ℝ)*C*t^2*(∫x:S,|b x|∂m)^2∧
      (∫z:AngularPairDomain a,sharpShortHaarDensity μ t (gaugeRotation a w z.1.1 z.1.2 z.2)*
        angularPairCharge (a:=a) w (fun x:S=>b x) (fun x:S=>b x) N N z∂(m.prod m).prod ν)=
        (1/2:ℝ)*(∫U:G,∫x:S,‖covariantCoordinates (T x)-rotateSphereTensor U⁻¹ T x‖^2∂ρ∂I)-
        2*(∫x:S,Lb x*U x∂m)-(n:ℝ)*(∫x:S,b x*U x∂m)+e:=by
  dsimp only
  let m:=sphericalSurfaceMeasure M
  let T:=poissonTensorField M c f
  let N:=physicalSurfaceNormal M c
  let I:=shortHaarProbability μ t
  let k:=shortHaarKernel μ ν w t
  let weight:=sphericalRadialAreaRatio V n
  let U(x:S):ℝ:= -(W⁻¹*wedgeActualPotential M weight t k b x)
  letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  letI:IsProbabilityMeasure I:=shortHaarProbability_isProbability μ Q.ball_measurable (fun h=>by
    have H:=Q.ball_mass_pos
    rw [h,ENNReal.toReal_zero] at H
    exact (lt_irrefl _ H))
  obtain ⟨E,hEB,hDe⟩:=poissonShortDifference_eq_compact hM hc hn hf hE hL hb hTrace hCharge I
    (sphericalRadialAreaRatio_pos n) ht htπ hC hI hK hK0 hKsize hKi hKb hKD
  have hAng:=poisson_angular_scalar_difference hM hc hf hE hL ha₀ hb hLb hΔ hTrace hCharge hw haw (ν:=ν) Q
  dsimp only at hAng
  have hDc:∀x:S,shortScalarDifference I (poissonScalarField M c f) x=U x+E:=hDe
  have hU:Continuous U:=by
    have h:=wedgeActualPotential_continuousOn_sphere hM hn (sphericalRadialAreaRatio_pos n) ht htπ hC hI hKsize (hb.of_le (by simp))
    have hC':Continuous (fun x:S=>wedgeActualPotential M weight t k b x):=
      continuousOn_univ.mp (h.comp continuous_subtypeVal.continuousOn (fun x _=>mem_sphere_zero_iff_norm.mp x.property))
    exact (hC'.const_mul W⁻¹).neg
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hbC:Continuous (fun x:S=>b x):=hb.continuous.comp continuous_subtypeVal
  have hLC:Continuous (fun x:S=>Lb x):=hLb.continuous.comp continuous_subtypeVal
  have hbU:Integrable (fun x:S=>b x*U x) m:=(hbC.mul hU).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbE:Integrable (fun x:S=>b x*E) m:=(hbC.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLU:Integrable (fun x:S=>Lb x*U x) m:=(hLC.mul hU).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLE:Integrable (fun x:S=>Lb x*E) m:=(hLC.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hbPair:(∫x:S,b x*shortScalarDifference I (poissonScalarField M c f) x∂m)=
      (∫x:S,b x*U x∂m)+E*(∫x:S,b x∂m):=by
    simp_rw [hDc,mul_add]
    rw [integral_add hbU hbE,integral_mul_const,mul_comm (∫x:S,b x∂m) E]
  have hLPair:(∫x:S,Lb x*shortScalarDifference I (poissonScalarField M c f) x∂m)=
      ∫x:S,Lb x*U x∂m:=by
    simp_rw [hDc,mul_add]
    rw [integral_add hLU hLE,integral_mul_const,normalized_surface_laplacian_mean_zero hM hb hLb hΔ,zero_mul,add_zero]
  have he:|∫x:S,b x∂m|≤∫x:S,|b x|∂m:=by simpa only [←Real.norm_eq_abs] using (norm_integral_le_integral_norm (fun x:S=>b x) (μ:=m))
  refine ⟨-(n:ℝ)*E*(∫x:S,b x∂m),?_,?_⟩
  · rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg n)]
    have hM0:0≤(∫x:S,|b x|∂m):=integral_nonneg fun _=>abs_nonneg _
    calc
      _≤(n:ℝ)*(C*t^2*(∫x:S,|b x|∂m))*(∫x:S,|b x|∂m):=
        mul_le_mul (mul_le_mul_of_nonneg_left hEB (Nat.cast_nonneg _)) he (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hC (sq_nonneg _)) hM0))
      _=_:=by ring
  · change _=_ 
    -- replace exact D_t terms in the actual angular identity
    change (∫z:AngularPairDomain a,sharpShortHaarDensity μ t (gaugeRotation a w z.1.1 z.1.2 z.2)*
      angularPairCharge (a:=a) w (fun x:S=>b x) (fun x:S=>b x) N N z∂(m.prod m).prod ν)=
      (1/2:ℝ)*(∫Z:G,∫x:S,‖covariantCoordinates (T x)-rotateSphereTensor Z⁻¹ T x‖^2∂ρ∂I)-
      2*(∫x:S,Lb x*shortScalarDifference I (poissonScalarField M c f) x∂m)-
      (n:ℝ)*(∫x:S,b x*shortScalarDifference I (poissonScalarField M c f) x∂m) at hAng
    rw [hLPair,hbPair] at hAng
    rw [hAng]
    ring

end YauGap.Rotation
