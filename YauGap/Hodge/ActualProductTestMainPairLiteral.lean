module
public import YauGap.Hodge.ActualProductTestReplacementSequence

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
  YauGap.Resolvent YauGap.Normal YauGap.Frequency YauGap.Normalization YauGap.Intrinsic
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The literal differentiated profile main pairing of §6.2. Both
intrinsic profile replacement errors are now derived, not assumed.
The hypotheses are the actual physical coefficient and cutoff energy
estimates of §5 and §6.1, with the genuine fixed-surface graph data. -/
theorem actualProduct_literal_mainpair {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:0<n)
    (ι:ℕ→Type*)[∀i,Fintype (ι i)]
    (a χ:∀i,ι i→V→ℝ)(d:∀i,ι i→V→V)
    (A:∀i k,ActualProductTraceData (M (P.k i)) (a i k) (d i k))
    (ha:∀i k,∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension (a i k)) x)
    (K:∀i,ι i→ℝ≥0)(hχ:∀i k,LipschitzOnWith (K i k) (χ i k) (unitSphere n))
    (φ:∀i,ι i→ℝ→ℝ)(hφ:∀i k,ContDiff ℝ ∞ (φ i k))
    {C L W₀:ℝ}(hC:0≤C)(hL:0≤L)(hW₀:0≤W₀)(N:ℕ)
    (hRange:∀i k x,0≤χ i k x∧χ i k x≤1)
    (hOverlap:∀i,∀x∈M (P.k i),((univ:Finset (ι i)).filter (fun k=>χ i k x≠0)).card≤N)
    (hBand:∀i,∀x∈M (P.k i),∀k,χ i k x≠0→(P.filtered hn).f i x∈Icc (1/4:ℝ) 4)
    (haSize:∀i,∀x∈M (P.k i),∀k,χ i k x≠0→|a i k x|≤C)
    (hP:∀i k (v u:ℝ),|deriv (φ i k) v-deriv (φ i k) u|≤L*min 1 |v-u|)
    (hQ:∀i k (v u:ℝ),|deriv (deriv (φ i k)) v-deriv (deriv (φ i k)) u|≤L*min 1 |v-u|)
    (hV:∀i k u,|deriv (deriv (φ i k)) u|≤L)
    (hCutGrad:∀ᶠ i in atTop,∑k,∫x,‖intrinsicTraceGradient (M (P.k i)) (χ i k) x‖^2∂(P.filtered hn).area i≤W₀)
    (hCutVal:∀ᶠ i in atTop,∑k,∫x,(χ i k x)^2∂(P.filtered hn).area i≤W₀)
    (hTrace:∀i,P.κ i*(∫x,‖actualProductTrace (M (P.k i)) (a i)
      (fun k y=>χ i k y*deriv (φ i k) (((P.filtered hn).A i).value y)) x‖^2∂surfaceMeasure (M (P.k i)))≤W₀)
    (hValue:∀i,P.σ i*(∫x,‖actualProductForm (a i)
      (fun k y=>χ i k y*deriv (φ i k) (((P.filtered hn).A i).value y)) x‖^2∂sphereVolume n)≤W₀)
    (hExterior:∀i,P.σ i*(∫x,actualProductExteriorEnergy (a i)
      (fun k y=>χ i k y*deriv (φ i k) (((P.filtered hn).A i).value y)) x∂sphereVolume n)≤W₀)
    (hResid:∀i,P.κ i*(∫x,‖actualProductTrace (M (P.k i)) (a i) (fun k y=>χ i k y*deriv (φ i k) ((P.filtered hn).f i y)) x+
       actualProductTraceOther (a i) (d i) (fun k y=>χ i k y*deriv (φ i k) ((P.filtered hn).f i y)) x‖^2∂surfaceMeasure (M (P.k i)))≤W₀):
    let Q:=P.filtered hn
    let bf(i:ℕ)(k:ι i)(x:V):=χ i k x*deriv (φ i k) (Q.f i x)
    let bw(i:ℕ)(k:ι i)(x:V):=χ i k x*deriv (φ i k) ((Q.A i).value x)
    Tendsto (fun i=>(∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,actualProductTraceOther (a i) (d i) (bf i) x⟫_ℝ∂Q.area i)-
      (n:ℝ)/2*P.σ i*(∫x,⟪glueSphereRegions (Q.M i) (Q.c i)
        (roundGradient∘(Q.A i).chambers) x,actualProductFormOther (a i) (bw i) x⟫_ℝ∂sphereVolume n)) atTop (𝓝 0):=by
  let Q:=P.filtered hn
  let bf(i:ℕ)(k:ι i)(x:V):=χ i k x*deriv (φ i k) (Q.f i x)
  let bw(i:ℕ)(k:ι i)(x:V):=χ i k x*deriv (φ i k) ((Q.A i).value x)
  have hY:∀ᶠ i in atTop,∫x,‖actualProductTrace (Q.M i) (a i) (bw i) x‖^2∂Q.area i≤W₀:=by
    filter_upwards with i
    change (∫x,‖actualProductTrace (Q.M i) (a i) (bw i) x‖^2∂ENNReal.ofReal (P.κ i)•surfaceMeasure (Q.M i))≤_
    rw[integral_smul_measure,ENNReal.toReal_ofReal (P.hκ i).le,smul_eq_mul]
    exact hTrace i
  have hR:=actualProduct_selected_replacement P hn ι a χ (fun i k=>(A i k).toActualProductWeakCoefficientData)
    K hχ φ hφ hC hL hW₀ N hRange hOverlap hBand haSize hP hQ hV hCutGrad hCutVal hY
  choose Kf hKf using fun i k=>(actualProduct_profile_cutoff_deriv_lip (hf:=Q.hf i) (Q.A i) (hχ i k) (hφ i k)).1
  choose Kw hKw using fun i k=>(actualProduct_profile_cutoff_deriv_lip (hf:=Q.hf i) (Q.A i) (hχ i k) (hφ i k)).2
  exact actualProduct_selected_mainpair P hn ι a bf bw d A ha Kf Kw hKf hKw hW₀ hTrace hValue hExterior hResid hR.1 hR.2

end YauGap.Hodge
