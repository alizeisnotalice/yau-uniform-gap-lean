module
public import YauGap.Limit.ActualSamplingScalarBounds
public import YauGap.Limit.ActualRotationSamplingLimit

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit

/-- The final (6.5) algebra with the literal n/2 coefficient.
All list-dependent errors vanish at fixed finite list. The leading
constant is formed only from the separate quantitative constants,
so neither derivatives nor list cardinality enter it. This is an
algebraic receiver, not a proof of the preceding analytic estimates. -/
theorem actualSampling_endgame_algebra {n:ℕ}(hn:0<n){b:ℝ}(hb:0<b)(hb1:b≤1)
    (lhs rhs unrot surfMain surfCut volMain volCut E pot mean:ℕ→ℝ)
    {Cinc Ctrace Cvol Cpot Cmean:ℝ}
    (hCinc:0≤Cinc)(hCtrace:0≤Ctrace)(hCvol:0≤Cvol)(hCpot:0≤Cpot)(hCmean:0≤Cmean)
    (hWeak:∀ᶠ i in atTop,rhs i-unrot i=volMain i+volCut i)
    (hAngular:∀ᶠ i in atTop,0≤(1/2:ℝ)*E i+2*(surfMain i+surfCut i)-(n:ℝ)*pot i+mean i)
    (hMain:Tendsto (fun i=>surfMain i-(n:ℝ)/2*volMain i) atTop (𝓝 0))
    (hUnrot:Tendsto (fun i=>unrot i-lhs i) atTop (𝓝 0))
    (eInc eTrace:ℕ→ℝ)(heInc:Tendsto eInc atTop (𝓝 0))(heTrace:Tendsto eTrace atTop (𝓝 0))
    (hInc:∀ᶠ i in atTop,E i≤Cinc*b+eInc i)
    (hTrace:∀ᶠ i in atTop,|surfCut i|≤Ctrace*b+eTrace i)
    (hVol:∀ᶠ i in atTop,|volCut i|≤Cvol*b)
    (hPot:∀ᶠ i in atTop,|pot i|≤Cpot*b)
    (hMean:∀ᶠ i in atTop,|mean i|≤Cmean*b^2):
    let C:=Cinc/(2*(n:ℝ))+2*Ctrace/(n:ℝ)+Cvol+Cpot+Cmean/(n:ℝ)
    0≤C∧∃e:ℕ→ℝ,Tendsto e atTop (𝓝 0)∧
      ∀ᶠ i in atTop,lhs i≤rhs i+C*b+e i:=by
  dsimp only
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  let e(i:ℕ):ℝ:=eInc i/(2*(n:ℝ))+2*eTrace i/(n:ℝ)+
    (2/(n:ℝ))*(surfMain i-(n:ℝ)/2*volMain i)-(unrot i-lhs i)
  -- The unrotated error has the positive sign if lhs exceeds unrot.
  refine ⟨by positivity,e,?_,?_⟩
  · have h:=(((heInc.div_const (2*(n:ℝ))).add ((heTrace.const_mul 2).div_const (n:ℝ))).add
      (hMain.const_mul (2/(n:ℝ)))).sub hUnrot
    simpa only [zero_div,mul_zero,add_zero,sub_zero] using h
  · filter_upwards [hWeak,hAngular,hInc,hTrace,hVol,hPot,hMean] with i hw ha hE ht hv hp hm
    have hTr:surfCut i≤Ctrace*b+eTrace i:=(le_abs_self _).trans ht
    have hV:-volCut i≤Cvol*b:=(neg_le_abs _).trans hv
    have hP:-pot i≤Cpot*b:=(neg_le_abs _).trans hp
    have hM:mean i≤Cmean*b:=(le_abs_self _).trans (hm.trans
      (mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left hb1 hb.le]) hCmean))
    apply (mul_le_mul_iff_right₀ hnR).mp
    dsimp only [e]
    field_simp
    nlinarith only [hw,ha,hE,hTr,hV,hP,hM, mul_le_mul_of_nonneg_left hV hnR.le,
      mul_le_mul_of_nonneg_left hP hnR.le]

end YauGap.Limit
