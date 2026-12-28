module
public import YauGap.Limit.ActualSamplingFamilyIdentities
public import YauGap.Hodge.ActualProductTestProfileConstants

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling YauGap.Normalization YauGap.Frequency
namespace YauGap.Limit
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "vol" => sphereVolume n
local notation "W" => Measure.real (roundVolume n) univ

namespace ActualSamplingFixedFamily
set_option maxHeartbeats 4000000

/-- Exact mainpair for the same selected family with the actual
compact graph, not a free product or an independently chosen trace.
The four size/energy inputs here are the literal §5.3/5.6 estimates. -/
theorem selected_mainpair {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:0<n)
    (F:ActualSamplingFixedFamily n)(hQ:F.Q=P.filtered hn)
    {C₀ B:ℝ}(hC₀:0≤C₀)(hB:0≤B)(N:ℕ)
    (hOverlap:∀i,∀x∈M (P.k i),((univ:Finset (F.Index i)).filter
      (fun j=>F.χ i j.1 x≠0)).card≤N)
    (hBand:∀i,∀x∈M (P.k i),∀j:F.Index i,F.χ i j.1 x≠0→F.Q.f i x∈Icc (1/4:ℝ) 4)
    (hSize:∀i,∀x∈M (P.k i),∀j:F.Index i,F.χ i j.1 x≠0→|F.coefficient i j x|≤C₀)
    (hCutGrad:∀ᶠ i in atTop,∑j:F.Index i,∫x,‖intrinsicTraceGradient (F.Q.M i) (F.χ i j.1) x‖^2∂F.Q.area i≤B)
    (hCutVal:∀ᶠ i in atTop,∑j:F.Index i,∫x,(F.χ i j.1 x)^2∂F.Q.area i≤B)
    (hGrad:∀ᶠ i in atTop,∑j:F.Index i,∫x,‖F.traceDerivative i j x‖^2∂F.Q.area i≤B)
    (hBulk:∀ᶠ i in atTop,P.σ i*(∫x,‖actualProductForm (F.coefficient i) (F.volumeFactor i) x‖^2∂vol)≤B)
    (hExt:∀ᶠ i in atTop,P.σ i*(∫x,actualProductExteriorEnergy (F.coefficient i) (F.volumeFactor i) x∂vol)≤B):
    Tendsto (fun i=>F.traceMain i-(n:ℝ)/2*F.volumeMain i) atTop (𝓝 0):=by
  let I:=F.Index
  let χ(i:ℕ)(j:I i):V→ℝ:=F.χ i j.1
  let φ(i:ℕ)(j:I i):ℝ→ℝ:=F.φ j.2
  let t(i:ℕ)(j:I i):ℝ:=F.b*F.r i j.1
  let K(i:ℕ)(j:I i):ℝ≥0:=F.Kχ i j.1
  let weight(i:ℕ)(j:I i):ℝ:=sphericalRadialAreaRatio V n
  let k(i:ℕ)(j:I i):ℝ→ℝ:=shortHaarKernel F.μ F.ν F.w (t i j)
  let sc(i:ℕ)(j:I i):ℝ:=-(F.Q.κ i/(F.Q.σ i*W))
  let e(i:ℕ)(j:I i):ℝ:=0
  obtain ⟨L,hL,hp,hq,hpL,hqL⟩:=actualProduct_fixed_profile_constants (fun j:↥F.J=>F.φ j)
    (fun j=>F.φ_smooth _ j.property) (fun j=>F.φ_support _ j.property)
  have ht(i:ℕ)(j:I i):0<t i j:=mul_pos F.hb (F.hr i _ j.1.property).1
  have hK(i:ℕ)(j:I i)(l:ℝ)(hl:l∈Ioo 0 (t i j)):
      |deriv (radialCompactGreen n (weight i j) (t i j) (k i j)) l|≤F.C/l^n:=
    ((F.kernel i _ j.1.property).deriv l hl).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right F.hC (edgeWeight_le_one n (div_nonneg hl.1.le (ht i j).le))) (pow_nonneg hl.1.le _))
  have hQκ(i:ℕ):F.Q.κ i=P.κ i:=by rw [hQ];rfl
  have hQσ(i:ℕ):F.Q.σ i=P.σ i:=by rw [hQ];rfl
  let Q:=P.filtered hn
  have hQM(i:ℕ):F.Q.M i=M (P.k i):=by rw [hQ];rfl
  have hG(i:ℕ)(j:I i):F.charge i j=(fun x=>χ i j x*φ i j (Q.f i x)):=by
    funext x
    change F.χ i j.1 x*F.φ j.2 (F.Q.f i x)=_
    rw [hQ]
  have hA(i:ℕ):F.coefficient i=(fun j x=>sc i j*wedgeActualPotential (Q.M i)
      (weight i j) (t i j) (k i j) (fun y=>χ i j y*φ i j (Q.f i y)) x+e i j):=by
    funext j x
    change sc i j*wedgeActualPotential (F.Q.M i) (weight i j) (t i j) (k i j) (F.charge i j) x=_
    rw [hG i j,hQ]
    simp [e,Q]
  have hD(i:ℕ):F.traceDerivative i=(fun j x=>sc i j•actualCompactLipTrace (Q.M i) (Q.c i)
      (weight i j) (t i j) (k i j) (fun y=>χ i j y*φ i j (Q.f i y))
      (intrinsicTraceGradient (Q.M i) (fun y=>χ i j y*φ i j (Q.f i y))) x):=by
    funext j x
    change sc i j•actualCompactLipTrace (F.Q.M i) (F.Q.c i) (weight i j) (t i j) (k i j)
      (F.charge i j) (intrinsicTraceGradient (F.Q.M i) (F.charge i j)) x=_
    rw [hG i j,hQ]
  have hBF(i:ℕ):F.traceFactor i=(fun j x=>χ i j x*deriv (φ i j) (Q.f i x)):=by
    funext j x
    change F.χ i j.1 x*deriv (F.φ j.2) (F.Q.f i x)=_
    rw [hQ]
  have hBW(i:ℕ):F.volumeFactor i=(fun j x=>χ i j x*deriv (φ i j) ((Q.A i).value x)):=by
    funext j x
    change F.χ i j.1 x*deriv (F.φ j.2) ((F.Q.A i).value x)=_
    rw [hQ]
  have hMain:=actualProduct_compact_physical_mainpair P F.hn I χ K
    (fun i j=>F.hχ i _ j.1.property) φ (fun i j=>F.φ_smooth _ j.2.property)
    weight t (fun _ _=>F.C) (fun _ _=>F.C) k
    (fun _ _=>sphericalRadialAreaRatio_pos n) ht (fun i j=>(F.kernel i _ j.1.property).t_pi)
    (fun _ _=>F.hC) (fun _ _=>F.hC)
    (fun i j=>(F.kernel i _ j.1.property).radial_integrable)
    (fun i j=>(F.kernel i _ j.1.property).size) hK sc e
    hC₀ hL hB N (fun i j=>F.χ_range i _ j.1.property) hOverlap
    (by rw [←hQ];exact hBand) (fun i j=>hp j.2) (fun i j=>hq j.2)
    (fun i j=>hpL j.2) (fun i j=>hqL j.2)
    (by
      filter_upwards [hCutGrad] with i hi
      change (∑j:I i,∫x,‖intrinsicTraceGradient (M (P.k i)) (χ i j) x‖^2∂Q.area i)≤B
      rw [←hQM i]
      have hp:F.Q.area i=Q.area i:=congrArg (fun R:PhysicalNormalSequence n=>R.area i) hQ
      rw [←hp]
      exact hi) (by simpa only [hQ,χ] using hCutVal)
  -- Expose the actual finite graph functions before the application.
  change (∀i,∀x∈M (P.k i),∀j:I i,χ i j x≠0→
      |(fun j x=>sc i j*wedgeActualPotential (Q.M i) (weight i j) (t i j) (k i j)
        (fun y=>χ i j y*φ i j (Q.f i y)) x+e i j) j x|≤C₀)→_ at hMain
  have hS:=hMain (by
    intro i x hx j hχ
    rw [←hA i]
    exact hSize i x hx j hχ)
  have hD₀:(∀ᶠ i in atTop,∑j:I i,∫x,‖(fun j x=>sc i j•actualCompactLipTrace (Q.M i) (Q.c i)
      (weight i j) (t i j) (k i j) (fun y=>χ i j y*φ i j (Q.f i y))
      (intrinsicTraceGradient (Q.M i) (fun y=>χ i j y*φ i j (Q.f i y))) x) j x‖^2∂Q.area i≤B):=by
    filter_upwards [hGrad] with i hi
    have hp:F.Q.area i=Q.area i:=congrArg (fun R:PhysicalNormalSequence n=>R.area i) hQ
    rw [hD i,hp] at hi
    exact hi
  have hResult:=hS hD₀
    (by simpa only [hA,hBW] using hBulk)
    (by simpa only [hA,hBW] using hExt)
  apply hResult.congr
  intro i
  change (∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,
      actualProductTraceOther (fun j x=>sc i j*wedgeActualPotential (Q.M i) (weight i j) (t i j) (k i j)
        (fun y=>χ i j y*φ i j (Q.f i y)) x+e i j)
      (fun j x=>sc i j•actualCompactLipTrace (Q.M i) (Q.c i) (weight i j) (t i j) (k i j)
        (fun y=>χ i j y*φ i j (Q.f i y)) (intrinsicTraceGradient (Q.M i)
          (fun y=>χ i j y*φ i j (Q.f i y))) x)
      (fun j x=>χ i j x*deriv (φ i j) (Q.f i x)) x⟫_ℝ∂Q.area i)-
      (n:ℝ)/2*P.σ i*(∫x,⟪glueSphereRegions (Q.M i) (Q.c i) (roundGradient∘(Q.A i).chambers) x,
        actualProductFormOther (fun j x=>sc i j*wedgeActualPotential (Q.M i) (weight i j) (t i j) (k i j)
          (fun y=>χ i j y*φ i j (Q.f i y)) x+e i j)
        (fun j x=>χ i j x*deriv (φ i j) ((Q.A i).value x)) x⟫_ℝ∂vol)=_
  rw [←hA i,←hD i,←hBF i,←hBW i]
  have hT:=congrArg (fun R:PhysicalNormalSequence n=>∫x,⟪surfaceGradient (R.M i) (R.f i) x,
    actualProductTraceOther (F.coefficient i) (F.traceDerivative i) (F.traceFactor i) x⟫_ℝ∂R.area i) hQ
  have hV:=congrArg (fun R:PhysicalNormalSequence n=>∫x,⟪glueSphereRegions (R.M i) (R.c i)
    (roundGradient∘(R.A i).chambers) x,actualProductFormOther (F.coefficient i) (F.volumeFactor i) x⟫_ℝ∂vol) hQ
  change F.traceMain i=(∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,actualProductTraceOther
    (F.coefficient i) (F.traceDerivative i) (F.traceFactor i) x⟫_ℝ∂Q.area i) at hT
  change (∫x,⟪glueSphereRegions (F.Q.M i) (F.Q.c i) (roundGradient∘(F.Q.A i).chambers) x,
    actualProductFormOther (F.coefficient i) (F.volumeFactor i) x⟫_ℝ∂vol)=
    ∫x,⟪glueSphereRegions (Q.M i) (Q.c i) (roundGradient∘(Q.A i).chambers) x,
    actualProductFormOther (F.coefficient i) (F.volumeFactor i) x⟫_ℝ∂vol at hV
  rw [←hT,←hV,←hQσ i]
  unfold volumeMain
  ring

/-- The literal final finite-list implication. Every angular and weak
identity is derived from the actual selected family. Its numerical
inputs are precisely the separate proved analytic bounds, not (6.5). -/
theorem fixed_sampling (F:ActualSamplingFixedFamily n)
    [IsProbabilityMeasure F.μ][IsHaarMeasure F.μ][IsMulRightInvariant F.μ]
    [IsProbabilityMeasure F.ν][IsHaarMeasure F.ν][IsMulLeftInvariant F.ν]
    (hb1:F.b≤1)
    {Cinc Ctrace Cvol Cpot Cmean:ℝ}
    (hCinc:0≤Cinc)(hCtrace:0≤Ctrace)(hCvol:0≤Cvol)(hCpot:0≤Cpot)(hCmean:0≤Cmean)
    (hMain:Tendsto (fun i=>F.traceMain i-(n:ℝ)/2*F.volumeMain i) atTop (𝓝 0))
    (hUnrot:Tendsto (fun i=>actualProfileSamplingUnrotated F.Q F.I F.χ F.J F.φ i-
      actualProfileSamplingLHS F.Q F.I F.χ F.J F.φ i) atTop (𝓝 0))
    (eInc eTrace:ℕ→ℝ)(heInc:Tendsto eInc atTop (𝓝 0))(heTrace:Tendsto eTrace atTop (𝓝 0))
    (hInc:∀ᶠ i in atTop,(∑j:F.Index i,F.increment i j)≤Cinc*F.b+eInc i)
    (hTrace:∀ᶠ i in atTop,|F.traceCut i|≤Ctrace*F.b+eTrace i)
    (hVol:∀ᶠ i in atTop,|F.volumeCut i|≤Cvol*F.b)
    (hPot:∀ᶠ i in atTop,|F.scalarPair i|≤Cpot*F.b)
    (hMean:∀ᶠ i in atTop,F.meanBound i≤Cmean*F.b^2):
    ∃e:ℕ→ℝ,Tendsto e atTop (𝓝 0)∧
      ∀ᶠ i in atTop,actualProfileSamplingLHS F.Q F.I F.χ F.J F.φ i≤
        actualProfileSamplingRHS F.Q F.μ F.I F.r F.χ F.J F.φ F.b i+
        (Cinc/(2*(n:ℝ))+2*Ctrace/(n:ℝ)+Cvol+Cpot+Cmean/(n:ℝ))*F.b+e i:=by
  have hn:0<n:=by have h:=F.hn;omega
  have hMean0(i:ℕ):0≤F.meanBound i:=by
    unfold meanBound
    apply sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) F.hC)
      (mul_nonneg (roundVolume_mass_pos n).le (F.Q.hσ i).le)) (sq_nonneg _)) (sq_nonneg _)
  exact (actualSampling_endgame_algebra hn F.hb hb1
    (actualProfileSamplingLHS F.Q F.I F.χ F.J F.φ)
    (actualProfileSamplingRHS F.Q F.μ F.I F.r F.χ F.J F.φ F.b)
    (actualProfileSamplingUnrotated F.Q F.I F.χ F.J F.φ)
    F.traceMain F.traceCut F.volumeMain F.volumeCut
    (fun i=>∑j:F.Index i,F.increment i j) F.scalarPair F.meanBound
    hCinc hCtrace hCvol hCpot hCmean
    (Eventually.of_forall F.weak_decomposition) (Eventually.of_forall F.angular_sum)
    hMain hUnrot eInc eTrace heInc heTrace hInc hTrace hVol hPot
    (hMean.mono fun i hi=>by rw [abs_of_nonneg (hMean0 i)];exact hi)).2

end ActualSamplingFixedFamily
end YauGap.Limit
