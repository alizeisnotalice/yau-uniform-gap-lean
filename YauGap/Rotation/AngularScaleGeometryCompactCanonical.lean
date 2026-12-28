module
public import YauGap.Rotation.AngularScaleGeometryCompactCanonicalLp
public import YauGap.Rotation.SurfaceDivergenceContinuity

@[expose] public noncomputable section
open Set Filter Function Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "H" => CovariantTensor n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 4000000

/-- The full actual compact angular identity for an arbitrary genuine
smooth scalar charge, with the canonical regular-Hessian tensor of
its compensated Poisson solution. This removes the auxiliary smooth
two-sided Poisson representative hypothesis by actual fixed-M strong
approximation, using the true sharp Haar charge and derivative limits. -/
theorem poisson_angular_compact_canonical_physical {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)(hn:2≤n)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {t C:ℝ}(B:ActualCompactAngularKernel μ ν w t C)(ht:0<t)(htsmall:t≤1/2)(hC:0≤C)
    [IsProbabilityMeasure (shortHaarProbability μ t)]:
    let m:=sphericalSurfaceMeasure M
    let wgt:=sphericalRadialAreaRatio V n
    let k:=shortHaarKernel μ ν w t
    let L:=surfaceKernelTraceGradient M c wgt t k b
    let U:=wedgeActualPotential M wgt t k b
    let I:=shortHaarProbability μ t
    let T:=normalizedVolumeL2 (actualCanonicalPoissonT hM hc (by omega : 0<n) b hb)
    ∃ ε:ℝ,|ε|≤(n:ℝ)*C*t^2*(W⁻¹)^2*(∫x,|b x|∂surfaceMeasure M)^2∧
      angularScaleSharpIntegral μ ν w t m (fun x:S=>b x) (physicalSurfaceNormal M c)=
        (1/2:ℝ)*incrementTensorEnergy I T-
        2*(W⁻¹)^2*(∫y,⟪surfaceGradient M b y,L y⟫_ℝ∂surfaceMeasure M)+
        (n:ℝ)*(W⁻¹)^2*(∫y,b y*U y∂surfaceMeasure M)+ε:=by
  dsimp only
  let m:=sphericalSurfaceMeasure M
  let m₀:=surfaceMeasure M
  haveI:IsFiniteMeasure m₀:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let wgt:=sphericalRadialAreaRatio V n
  let k:=shortHaarKernel μ ν w t
  let I:=shortHaarProbability μ t
  let U(b':V→ℝ):=wedgeActualPotential M wgt t k b'
  let L(b':V→ℝ):=surfaceKernelTraceGradient M c wgt t k b'
  let J(b':V→ℝ):=surfaceGradient M b'
  let Q(b':V→ℝ):=angularScaleSharpIntegral μ ν w t m (fun x:S=>b' x) (physicalSurfaceNormal M c)
  let T:=normalizedVolumeL2 (actualCanonicalPoissonT hM hc (by omega : 0<n) b hb)
  obtain ⟨F,hbF,hJF,_,hTF⟩:=actualCanonicalPoissonT_approx hM hc (by omega : 0<n) hb
  let bF(j:ℕ):=(F j).b
  have hsm(j:ℕ):ContDiff ℝ ∞ (bF j):=(F j).hb
  have hba(j:ℕ):(F j).bL2 hM=ᵐ[m₀]bF j:=surfaceL2_ae hM _ (hsm j).continuous
  have hja(j:ℕ):(F j).J hM=ᵐ[m₀]J (bF j):=surfaceGradientL2_ae hM _ ((hsm j).of_le (by simp))
  have hbb:surfaceL2 hM b hb.continuous=ᵐ[m₀]b:=surfaceL2_ae hM _ hb.continuous
  have hjb:surfaceGradientL2 hM b (hb.of_le (by simp))=ᵐ[m₀]J b:=surfaceGradientL2_ae hM _ (hb.of_le (by simp))
  have hVal:=angularScale_Lp_strong_real hba hbb hbF
  have hGrad:=angularScale_Lp_strong_real hja hjb hJF
  have hKd(l:ℝ)(hl:l∈Ioo 0 t):|deriv (radialCompactGreen n wgt t k) l|≤C/l^n:=
    (B.deriv l hl).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hC (edgeWeight_le_one n (div_nonneg hl.1.le ht.le))) (pow_nonneg hl.1.le _))
  obtain ⟨hUlim,hLlim⟩:=angularScale_compactTrace_strong hM hn hc (sphericalRadialAreaRatio_pos n)
    ht B.t_pi hC hC B.radial_integrable B.size hKd bF b (fun j=>(hsm j).of_le (by simp)) (hb.of_le (by simp)) hVal hGrad
  obtain ⟨κ,hκ,hGrowth⟩:=surfaceDivergence_global_growth hM
  have hRow:∀x∈M,∀s,0<s→s≤t→((surfaceMeasure M).restrict univ) (ball x s)≤ENNReal.ofReal (κ*s^n):=by
    intro x hx s hs hst
    simpa only [Measure.restrict_univ] using hGrowth x s hs
  have hULp(b':V→ℝ)(hb':ContDiff ℝ 1 b'):MemLp (U b') 2 m₀∧MemLp (L b') 2 m₀:=
    compactTrace_memLp hM hn hc (sphericalRadialAreaRatio_pos n) ht B.t_pi hC hC hκ B.radial_integrable B.size hKd
      hb' MeasurableSet.univ (fun y _ h=>False.elim (h (mem_univ y))) hRow
  have hbLp(j:ℕ):MemLp (bF j) 2 m₀:=MemLp.ae_eq (hba j) (Lp.memLp _)
  have hbLp₀:MemLp b 2 m₀:=MemLp.ae_eq hbb (Lp.memLp _)
  have hJLp(j:ℕ):MemLp (J (bF j)) 2 m₀:=MemLp.ae_eq (hja j) (Lp.memLp _)
  have hJLp₀:MemLp (J b) 2 m₀:=MemLp.ae_eq hjb (Lp.memLp _)
  have hPairJ:Tendsto (fun j=>∫y,⟪J (bF j) y,L (bF j) y⟫_ℝ∂m₀) atTop
      (𝓝 (∫y,⟪J b y,L b y⟫_ℝ∂m₀)):=
    angularScale_strong_pairing_limit hJLp (fun j=>(hULp (bF j) ((hsm j).of_le (by simp))).2)
      hJLp₀ (hULp b (hb.of_le (by simp))).2 hGrad hLlim
  have hPairU':=angularScale_strong_pairing_limit hbLp (fun j=>(hULp (bF j) ((hsm j).of_le (by simp))).1)
    hbLp₀ (hULp b (hb.of_le (by simp))).1 hVal hUlim
  have hPairU:Tendsto (fun j=>∫y,bF j y*U (bF j) y∂m₀) atTop (𝓝 (∫y,b y*U b y∂m₀)):=by
    simpa only [Real.inner_apply,mul_comm] using hPairU'
  have hQ:Tendsto (fun j=>Q (bF j)) atTop (𝓝 (Q b)):=
    actualPoissonAngular_charge_limit hM hc F hb hbF μ ν w t B.sharp.ball_measurable
  have hMass:=angularScale_Lp_abs_mass_limit hba hbb hbF
  have hT:Tendsto (fun j=>(F j).TNormalized hM hc) atTop (𝓝 T):=
    ((normalizedVolumeL2_continuous).tendsto _).comp hTF
  let Et(j:ℕ):=incrementTensorEnergy I ((F j).TNormalized hM hc)
  let E₀:=incrementTensorEnergy I T
  have hE:Tendsto Et atTop (𝓝 E₀):=((incrementTensorEnergy_continuous I).tendsto _).comp hT
  let α:ℝ:=2*(W⁻¹)^2
  let β:ℝ:=(n:ℝ)*(W⁻¹)^2
  let γ:ℝ:=(n:ℝ)*C*t^2*(W⁻¹)^2
  let ε(j:ℕ):=Q (bF j)-(1/2:ℝ)*Et j+α*(∫y,⟪J (bF j) y,L (bF j) y⟫_ℝ∂m₀)-
    β*(∫y,bF j y*U (bF j) y∂m₀)
  let ε₀:=Q b-(1/2:ℝ)*E₀+α*(∫y,⟪J b y,L b y⟫_ℝ∂m₀)-β*(∫y,b y*U b y∂m₀)
  have hε(j:ℕ):|ε j|≤γ*(∫y,|bF j y|∂m₀)^2:=by
    obtain ⟨e,he,hEq⟩:=poisson_angular_compact_profile_physical hM hc hn (F j) hw haw B ht htsmall hC
    have hEq':Q (bF j)=(1/2:ℝ)*Et j-α*(∫y,⟪J (bF j) y,L (bF j) y⟫_ℝ∂m₀)+β*(∫y,bF j y*U (bF j) y∂m₀)+e:=hEq
    have heq:ε j=e:=by dsimp only [ε];rw [hEq'];ring
    rw [heq]
    exact he
  have hεlim:Tendsto ε atTop (𝓝 ε₀):=
    ((hQ.sub (hE.const_mul _)).add (hPairJ.const_mul _)).sub (hPairU.const_mul _)
  have hBound:Tendsto (fun j=>γ*(∫y,|bF j y|∂m₀)^2) atTop
      (𝓝 (γ*(∫y,|b y|∂m₀)^2)):=(hMass.pow 2).const_mul _
  refine ⟨ε₀,le_of_tendsto_of_tendsto hεlim.abs hBound (Eventually.of_forall hε),?_⟩
  change Q b=(1/2:ℝ)*E₀-α*(∫y,⟪J b y,L b y⟫_ℝ∂m₀)+β*(∫y,b y*U b y∂m₀)+ε₀
  dsimp only [ε₀]
  ring

end YauGap.Rotation
