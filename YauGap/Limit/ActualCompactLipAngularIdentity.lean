module
public import YauGap.Limit.ActualCompactLipStrong
public import YauGap.Limit.ActualCompactLipAngularCharge

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "H" => CovariantTensor n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V
local notation "W" => Measure.real (roundVolume n) univ

set_option maxHeartbeats 3500000 in
/-- Literal compact angular identity for an arbitrary actual sphere-Lip
charge. The weak trace derivative is the true transported Green kernel
with intrinsic source derivative; all scalar and derivative pairings
are actual strong graph limits, and the same canonical H¹ tensor is used
in the sharp Haar increment. The error retains the original mass bound. -/
theorem actualCompactLip_angular_identity
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:2≤n)
    {b:V→ℝ}{K:ℝ≥0}(hb:LipschitzOnWith K b (unitSphere n))
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    {t C:ℝ}(B:ActualCompactAngularKernel μ ν w t C)(ht:0<t)(htsmall:t≤1/2)(hC:0≤C)
    [IsProbabilityMeasure (shortHaarProbability μ t)]:
    let m:=sphericalSurfaceMeasure M
    let wgt:=sphericalRadialAreaRatio V n
    let k:=shortHaarKernel μ ν w t
    let L:=actualCompactLipTrace M c wgt t k b (intrinsicTraceGradient M b)
    let U:=wedgeActualPotential M wgt t k b
    let I:=shortHaarProbability μ t
    let T:=actualPoissonH1TN hM hc (by omega : 0<n) (actualLipschitzGraph hM hc b hb)
    ∃ ε:ℝ,|ε|≤(n:ℝ)*C*t^2*(W⁻¹)^2*(∫x,|b x|∂surfaceMeasure M)^2∧
      angularScaleSharpIntegral μ ν w t m (fun x:S=>b x) (physicalSurfaceNormal M c)=
        (1/2:ℝ)*incrementTensorEnergy I T-
        2*(W⁻¹)^2*(∫y,⟪intrinsicTraceGradient M b y,L y⟫_ℝ∂surfaceMeasure M)+
        (n:ℝ)*(W⁻¹)^2*(∫y,b y*U y∂surfaceMeasure M)+ε:=by
  dsimp only
  let m:=sphericalSurfaceMeasure M
  let m₀:=surfaceMeasure M
  letI:IsFiniteMeasure m₀:=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let wgt:=sphericalRadialAreaRatio V n
  let k:=shortHaarKernel μ ν w t
  let I:=shortHaarProbability μ t
  let U(b':V→ℝ):=wedgeActualPotential M wgt t k b'
  let L(b':V→ℝ):=surfaceKernelTraceGradient M c wgt t k b'
  let J(b':V→ℝ):=surfaceGradient M b'
  let Q(b':V→ℝ):=angularScaleSharpIntegral μ ν w t m (fun x:S=>b' x) (physicalSurfaceNormal M c)
  let Bg:=actualLipschitzGraph hM hc b hb
  let T:=actualPoissonH1TN hM hc (by omega : 0<n) Bg
  let L₀:=actualCompactLipTrace M c wgt t k b (intrinsicTraceGradient M b)
  let J₀:=intrinsicTraceGradient M b
  obtain ⟨P⟩:=actualProduct_scalar_data_sphere hM hc b hb
  obtain ⟨hv,hGrad⟩:=actualLipschitzGraph_approx hM hc hb P
  obtain ⟨hT,_,_⟩:=actualPoissonH1_fields_tendsto hM hc (by omega : 0<n) Bg P.smooth hv hGrad
  have hKd(l:ℝ)(hl:l∈Ioo 0 t):|deriv (radialCompactGreen n wgt t k) l|≤C/l^n:=
    (B.deriv l hl).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hC (edgeWeight_le_one n (div_nonneg hl.1.le ht.le))) (pow_nonneg hl.1.le _))
  obtain ⟨Z,Z₀,hZV,hZJ,hZa,hZb,hZ⟩:=actualCompactLip_graph_limit hM hc hn
    (sphericalRadialAreaRatio_pos n) ht B.t_pi hC hC B.radial_integrable B.size hKd P
  have hUV:Tendsto (fun j=>(Z j).val.fst) atTop (𝓝 Z₀.val.fst):=
    ((fstL M).continuous.tendsto _).comp (continuous_subtypeVal.tendsto _ |>.comp hZ)
  have hJL:Tendsto (fun j=>(Z j).val.snd) atTop (𝓝 Z₀.val.snd):=
    ((WithLp.sndL 2 ℝ (ScalarL2 M) (VectorL2 M)).continuous.tendsto _).comp (continuous_subtypeVal.tendsto _ |>.comp hZ)
  have hba(j:ℕ):surfaceL2 hM (P.u j) (P.smooth j).continuous=ᵐ[m₀]P.u j:=
    surfaceL2_ae hM _ (P.smooth j).continuous
  have hja(j:ℕ):surfaceGradientL2 hM (P.u j) ((P.smooth j).of_le (by simp))=ᵐ[m₀]J (P.u j):=
    surfaceGradientL2_ae hM _ ((P.smooth j).of_le (by simp))
  obtain ⟨hbb,hjb⟩:=actualLipschitzGraph_ae hM hc hb
  have hPairJ:Tendsto (fun j=>∫y,⟪J (P.u j) y,L (P.u j) y⟫_ℝ∂m₀) atTop (𝓝 (∫y,⟪J₀ y,L₀ y⟫_ℝ∂m₀)):=by
    have h:=hGrad.inner (𝕜:=ℝ) hJL
    have he(j:ℕ):⟪surfaceGradientL2 hM (P.u j) ((P.smooth j).of_le (by simp)),(Z j).val.snd⟫_ℝ=
        ∫y,⟪J (P.u j) y,L (P.u j) y⟫_ℝ∂m₀:=by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hja j,hZJ j] with y h1 h2
      rw [h1,h2]
    have he₀:⟪Bg.val.snd,Z₀.val.snd⟫_ℝ=∫y,⟪J₀ y,L₀ y⟫_ℝ∂m₀:=by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hjb,hZb] with y h1 h2
      rw [h1,h2]
    rw [←he₀]
    exact h.congr he
  have hPairU:Tendsto (fun j=>∫y,P.u j y*U (P.u j) y∂m₀) atTop (𝓝 (∫y,b y*U b y∂m₀)):=by
    have h:=hv.inner (𝕜:=ℝ) hUV
    have he(j:ℕ):⟪surfaceL2 hM (P.u j) (P.smooth j).continuous,(Z j).val.fst⟫_ℝ=
        ∫y,P.u j y*U (P.u j) y∂m₀:=by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hba j,hZV j] with y h1 h2
      rw [h1,h2,Real.inner_apply]
    have he₀:⟪Bg.val.fst,Z₀.val.fst⟫_ℝ=∫y,b y*U b y∂m₀:=by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hbb,hZa] with y h1 h2
      rw [h1,h2,Real.inner_apply]
    rw [←he₀]
    exact h.congr he
  have hQ:Tendsto (fun j=>Q (P.u j)) atTop (𝓝 (Q b)):=
    actualCompactLip_sharp_charge_limit hM hc hb P μ ν w t B.sharp.ball_measurable
  have hMass:=angularScale_Lp_abs_mass_limit hba hbb hv
  let Et(j:ℕ):=incrementTensorEnergy I (actualCanonicalTensorN hM hc (by omega : 0<n) (P.u j) (P.smooth j))
  let E₀:=incrementTensorEnergy I T
  have hE:Tendsto Et atTop (𝓝 E₀):=((incrementTensorEnergy_continuous I).tendsto _).comp hT
  let α:ℝ:=2*(W⁻¹)^2
  let β:ℝ:=(n:ℝ)*(W⁻¹)^2
  let γ:ℝ:=(n:ℝ)*C*t^2*(W⁻¹)^2
  let ε(j:ℕ):=Q (P.u j)-(1/2:ℝ)*Et j+α*(∫y,⟪J (P.u j) y,L (P.u j) y⟫_ℝ∂m₀)-
    β*(∫y,P.u j y*U (P.u j) y∂m₀)
  let ε₀:=Q b-(1/2:ℝ)*E₀+α*(∫y,⟪J₀ y,L₀ y⟫_ℝ∂m₀)-β*(∫y,b y*U b y∂m₀)
  have hε(j:ℕ):|ε j|≤γ*(∫y,|P.u j y|∂m₀)^2:=by
    obtain ⟨e,he,hEq⟩:=poisson_angular_compact_canonical_physical hM hc hn (P.smooth j) hw haw B ht htsmall hC
    have hEq':Q (P.u j)=(1/2:ℝ)*Et j-α*(∫y,⟪J (P.u j) y,L (P.u j) y⟫_ℝ∂m₀)+β*(∫y,P.u j y*U (P.u j) y∂m₀)+e:=hEq
    have heq:ε j=e:=by dsimp only [ε];rw [hEq'];ring
    rw [heq]
    exact he
  have hεlim:Tendsto ε atTop (𝓝 ε₀):=
    ((hQ.sub (hE.const_mul _)).add (hPairJ.const_mul _)).sub (hPairU.const_mul _)
  have hBound:Tendsto (fun j=>γ*(∫y,|P.u j y|∂m₀)^2) atTop (𝓝 (γ*(∫y,|b y|∂m₀)^2)):=(hMass.pow 2).const_mul _
  refine ⟨ε₀,le_of_tendsto_of_tendsto hεlim.abs hBound (Eventually.of_forall hε),?_⟩
  change Q b=(1/2:ℝ)*E₀-α*(∫y,⟪J₀ y,L₀ y⟫_ℝ∂m₀)+β*(∫y,b y*U b y∂m₀)+ε₀
  dsimp only [ε₀]
  ring

end YauGap.Limit
