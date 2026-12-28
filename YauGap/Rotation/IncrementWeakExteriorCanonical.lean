module
public import YauGap.Rotation.IncrementWeakExteriorProfile

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}{M:Set (LocalAmbient n)}{c:Round n→Bool}
local notation "V" => LocalAmbient n

theorem incrementMappedPair_tendsto {Ω A B:Type*}[MeasurableSpace Ω]
    [NormedAddCommGroup A][InnerProductSpace ℝ A][NormedAddCommGroup B][InnerProductSpace ℝ B]
    {μ:Measure Ω}(L:A→L[ℝ]B){g:Ω→B}(hg:MemLp g 2 μ)
    {u:ℕ→Lp A 2 μ}{v:Lp A 2 μ}(hU:Tendsto u atTop (𝓝 v)):
    Tendsto (fun j=>incrementMappedPair L (u j) hg) atTop (𝓝 (incrementMappedPair L v hg)):=by
  simpa only [incrementMappedPair_eq] using actualL2_mapped_pair_tendsto L hg hU

/-- Strong canonical L² limit of the actual compensated exterior equation.
The true wall mismatch error vanishes under the original common multiplier
relation, even though independent approximants need not share it. -/
theorem incrementExterior_canonical_pair
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {G F ξ:V→ℝ}(hG:ContDiff ℝ ∞ G)(hF:ContDiff ℝ ∞ F)(hξ:ContDiff ℝ ∞ ξ)
    (hMult:EqOn G (fun q=>ξ q*F q) M)
    {N X Y:V→V}(hN:ContDiff ℝ ∞ N)(hNTrace:EqOn N (outwardSphereNormal M c) M)
    (hX:ContDiff ℝ ∞ X)(hY:ContDiff ℝ ∞ Y)(e:V):
    let D:=incrementExteriorTests hM hc hξ hN hX hY e
    let pg:=sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM G hG.continuous))
    let pf:=sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM F hF.continuous))
    let Tg:=actualCanonicalPoissonT hM hc hn G hG
    let Tf:=actualCanonicalPoissonT hM hc hn F hF
    let Jg:=surfaceGradientL2 hM G (hG.of_le (by simp))
    let Jf:=surfaceGradientL2 hM F (hF.of_le (by simp))
    D.bulk e pg pf Tg Tf=
      incrementMappedPair (ContinuousLinearMap.id ℝ V) Jg D.hGj+
      incrementMappedPair (ContinuousLinearMap.id ℝ V) Jf D.hFj:=by
  let D:=incrementExteriorTests hM hc hξ hN hX hY e
  let pg:=sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM G hG.continuous))
  let pf:=sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM F hF.continuous))
  let Tg:=actualCanonicalPoissonT hM hc hn G hG
  let Tf:=actualCanonicalPoissonT hM hc hn F hF
  let Jg:=surfaceGradientL2 hM G (hG.of_le (by simp))
  let Jf:=surfaceGradientL2 hM F (hF.of_le (by simp))
  let bg:=surfaceL2 hM G hG.continuous
  let bf:=surfaceL2 hM F hF.continuous
  obtain ⟨A,hAb,hAj,hAp,hAt⟩:=actualCanonicalPoissonT_approx hM hc hn hG
  obtain ⟨B,hBb,hBj,hBp,hBt⟩:=actualCanonicalPoissonT_approx hM hc hn hF
  have hL:Tendsto (fun j=>D.bulk e ((A j).p hM hc) ((B j).p hM hc) ((A j).T hM hc) ((B j).T hM hc)) atTop
      (𝓝 (D.bulk e pg pf Tg Tf)):=by
    unfold IncrementExteriorTests.bulk
    exact (((incrementMappedPair_tendsto _ D.hGp hAp).add (incrementMappedPair_tendsto _ D.hFp hBp)).add
      (incrementMappedPair_tendsto _ D.hGt hAt)).add (incrementMappedPair_tendsto _ D.hFt hBt)
  have hR:Tendsto (fun j=>D.boundary ((A j).J hM) ((B j).J hM) ((A j).bL2 hM) ((B j).bL2 hM)) atTop
      (𝓝 (D.boundary Jg Jf bg bf)):=by
    unfold IncrementExteriorTests.boundary
    exact (((incrementMappedPair_tendsto _ D.hGj hAj).add (incrementMappedPair_tendsto _ D.hFj hBj)).add
      (incrementMappedPair_tendsto _ D.hGb hAb)).add (incrementMappedPair_tendsto _ D.hFb hBb)
  have hEq:=tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun j=>
    (incrementExterior_profile_pair hM hc (A j) (B j) hξ hN hNTrace hX hY e).symm))
  have hZero:incrementMappedPair (ContinuousLinearMap.id ℝ ℝ) bg D.hGb+
      incrementMappedPair (ContinuousLinearMap.id ℝ ℝ) bf D.hFb=0:=by
    rw [incrementMappedPair_eq,incrementMappedPair_eq,←integral_add
      (incrementL2_mapped_integrable _ _ D.hGb) (incrementL2_mapped_integrable _ _ D.hFb)]
    have hAE:∀ᵐ q∂surfaceMeasure M,q∈M:=ae_restrict_mem hM.1.measurableSet
    refine (integral_congr_ae (g:=fun _ : V => (0:ℝ)) ?_).trans (integral_zero V ℝ)
    filter_upwards [hAE,surfaceL2_ae hM G hG.continuous,surfaceL2_ae hM F hF.continuous] with q hq hbg hbf
    change bg q=G q at hbg
    change bf q=F q at hbf
    dsimp [D,incrementExteriorTests]
    rw [hbg,hbf,hMult hq]
    simp [ContinuousLinearMap.id_apply,Real.inner_apply]
    ring
  unfold IncrementExteriorTests.boundary at hEq
  exact hEq.trans (by linarith)

end YauGap.Rotation
