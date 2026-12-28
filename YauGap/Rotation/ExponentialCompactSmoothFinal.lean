module
public import YauGap.Rotation.ExponentialCompactActualBundle
public import YauGap.Rotation.ExponentialCompactGradientIdentity
public import YauGap.Rotation.AngularScaleGeometryGauge
public import YauGap.Sampling.LocalPositiveCapGrowth

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 2000000

/-- Literal compact angular identity for all genuine compensated smooth
two-sided Poisson loads. The differentiated term is an actual regularized
trace derivative (not an assumed smooth potential). The only fixed-surface
constant in the proof is for establishing its L²/IBP identity; the stated
error has precisely the universal compact kernel constant. -/
theorem poisson_angular_compact_smooth_gradient {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)(hn:2≤n)
    {f:Bool→V→ℝ}(hf:∀s q,q∈closure (Separation.region M c s)→ContDiffAt ℝ ∞ (f s) q)
    (hE:∀s q,q∈closure (Separation.region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0)
    {d:ℝ}(hL:∀s q,q∈Separation.region M c s→Laplacian.laplacian (f s) q=d)
    {a₀ b:V→ℝ}(ha₀:ContDiff ℝ ∞ a₀)(hb:ContDiff ℝ ∞ b)
    (hTrace:∀s,EqOn (f s) a₀ M)(hCharge:EqOn b (sphereTraceCharge M c f) M)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {t C:ℝ}(B:ActualCompactAngularKernel μ ν w t C)(ht:0<t)(htsmall:t≤1/2)(hC:0≤C):
    let m:=sphericalSurfaceMeasure M
    let wgt:=sphericalRadialAreaRatio V n
    let k:=shortHaarKernel μ ν w t
    let H:=surfaceKernelTraceGradient M c wgt t k b
    let U(x:S):ℝ:= -(W⁻¹*wedgeActualPotential M wgt t k b x)
    let T:=poissonTensorField M c f
    ∃ e:ℝ, |e|≤(n:ℝ)*C*t^2*(∫x:S,|b x|∂m)^2∧
      angularScaleSharpIntegral μ ν w t m (fun x:S=>b x) (physicalSurfaceNormal M c)=
        (1/2:ℝ)*(∫Z:G,∫x:S,‖covariantCoordinates (T x)-rotateSphereTensor Z⁻¹ T x‖^2∂ρ∂shortHaarProbability μ t)-
        2*(W⁻¹)^2*(∫y,⟪surfaceGradient M b y,H y⟫_ℝ∂surfaceMeasure M)-
        (n:ℝ)*(∫x:S,b x*U x∂m)+e:=by
  dsimp only
  let m:=sphericalSurfaceMeasure M
  let wgt:=sphericalRadialAreaRatio V n
  let k:=shortHaarKernel μ ν w t
  let H:=surfaceKernelTraceGradient M c wgt t k b
  let U(x:S):ℝ:= -(W⁻¹*wedgeActualPotential M wgt t k b x)
  let T:=poissonTensorField M c f
  haveI:IsInvInvariant (shortHaarProbability μ t):=⟨B.inv.map_eq⟩
  obtain ⟨Lb,hLb,hΔ⟩:=YauGap.Green.exists_smooth_laplacian hM hb
  obtain ⟨e,hEB,hEq⟩:=poisson_angular_compact_identity hM hc hn hf hE hL ha₀ hb hLb hΔ hTrace hCharge
    hw haw B.sharp ht B.t_pi hC B.radial_integrable B.kernel_measurable B.nonnegative B.size B.row_integrable
    B.row_bound B.distribution
  let κ:=Real.exp ((n:ℝ)/4)*2^n*(surfaceMeasure M).real univ
  have hκ:0≤κ:=by positivity
  have hRow:∀x∈M,∀s,0<s→s≤t→((surfaceMeasure M).restrict univ) (ball x s)≤ENNReal.ofReal (κ*s^n):=by
    intro x hx s hs hst
    simpa only [Measure.restrict_univ,one_smul,κ] using
      actualSurface_global_ball_growth hM 1 (by simp) x s hs (hst.trans htsmall)
  have hKd(l:ℝ)(hl:l∈Ioo 0 t):|deriv (radialCompactGreen n wgt t k) l|≤C/l^n:=
    (B.deriv l hl).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hC (edgeWeight_le_one n (div_nonneg hl.1.le ht.le))) (pow_nonneg hl.1.le _))
  have hPair:=compactTrace_gradient_normalized hM hn hc (sphericalRadialAreaRatio_pos n) ht B.t_pi hC hC hκ
    B.radial_integrable B.size hKd hb hLb hΔ (P:=univ) MeasurableSet.univ (fun y _ h=>False.elim (h (mem_univ y))) hRow
  change -(∫x:S,Lb x*U x∂m)= -(W⁻¹)^2*(∫y,⟪surfaceGradient M b y,H y⟫_ℝ∂surfaceMeasure M) at hPair
  have hPair':(∫x:S,Lb x*U x∂m)=(W⁻¹)^2*(∫y,⟪surfaceGradient M b y,H y⟫_ℝ∂surfaceMeasure M):=by linarith only [hPair]
  change angularScaleSharpIntegral μ ν w t m (fun x:S=>b x) (physicalSurfaceNormal M c)=
    (1/2:ℝ)*(∫Z:G,∫x:S,‖covariantCoordinates (T x)-rotateSphereTensor Z⁻¹ T x‖^2∂ρ∂shortHaarProbability μ t)-
      2*(∫x:S,Lb x*U x∂m)-(n:ℝ)*(∫x:S,b x*U x∂m)+e at hEq
  refine ⟨e,hEB,?_⟩
  rw [hEq,hPair']
  ring

end YauGap.Rotation
