module

public import YauGap.Hodge.GlobalTangentialApproxAtlas
public import YauGap.Hodge.StressPairBound

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic YauGap.Resolvent

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n→Bool}

/-- Actual fixed-surface smooth approximation of a piecewise smooth
one-form with common tangential trace. The exact tangential trace is
preserved, the true bulk value converges strongly in L², and the true
regular exterior energy converges to the glued chamber integral. -/
theorem exists_globalTangentialSmoothApprox (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (V : Bool→LocalAmbient n→LocalAmbient n) (hV : ∀ s,ContDiff ℝ ∞ (V s))
    (hCommon : ∀ y∈M,surfaceTangent M y (radialTangentField (V false) y)=
      surfaceTangent M y (radialTangentField (V true) y)) :
    ∃ (A : ℕ→LocalAmbient n→LocalAmbient n) (hA : ∀ j,ContDiff ℝ ∞ (A j))
      (ζ : Lp (LocalAmbient n) 2 (sphereVolume n)),
      (ζ : LocalAmbient n→LocalAmbient n)=ᵐ[sphereVolume n]
        glueSphereRegions M c (fun s=>radialTangentField (V s)) ∧
      (∀ j,surfaceTangentFieldL2 hM (A j) (hA j)=surfaceTangentFieldL2 hM (V false) (hV false)) ∧
      Tendsto (fun j=>oneFormValueL2 n (oneFormJetL2 (A j) (hA j))) atTop (𝓝 ζ) ∧
      Tendsto (fun j=>∫ y,exteriorEnergy (A j) y ∂sphereVolume n) atTop
        (𝓝 (∫ y,glueSphereRegions M c (fun s=>exteriorEnergy (V s)) y ∂sphereVolume n)) := by
  obtain ⟨A,C,D,hA,hC,hD,hB,hExt,hTrace,hAway⟩ := exists_globalTangentialSmoothAtlas hM hc V hV hCommon
  let μ := sphereVolume n
  let : IsFiniteMeasure μ := finite_sphereVolume n
  let p := glueSphereRegions M c (fun s=>radialTangentField (V s))
  let K := glueSphereRegions M c (fun s=>exteriorEnergy (V s))
  let U j := oneFormValueL2 n (oneFormJetL2 (A j) (hA j))
  have hSupp : ∀ᵐ q ∂μ,q∈sphere (0:LocalAmbient n) 1 \ M := by
    change ∀ᵐ q ∂sphereVolume n,q∈sphere (0:LocalAmbient n) 1 \ M
    rw [sphereVolume_eq_chamberVolume hM]
    exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
  have hAE : ∀ᵐ y ∂μ,∀ᶠ j in atTop,radialTangentField (A j) y=p y ∧ exteriorEnergy (A j) y=K y := by
    filter_upwards [hSupp] with y hy
    have hReg : y∈region M c false∪region M c true := by rwa [region_union]
    have hOne (s:Bool) (hs:y∈region M c s) :
        ∀ᶠ j in atTop,radialTangentField (A j) y=p y ∧ exteriorEnergy (A j) y=K y := by
      filter_upwards [hAway s y hs] with j hj
      refine ⟨hj.self_of_nhds.trans ?_,?_⟩
      · exact (eqOn_glueSphereRegions (fun s=>radialTangentField (V s)) s hs).symm
      · change alternatingNormSquared (covariantDerivative (A j) y)=K y
        rw [covariantDerivative,hj.fderiv_eq (𝕜:=ℝ)]
        change exteriorEnergy (V s) y=K y
        exact (eqOn_glueSphereRegions (fun s=>exteriorEnergy (V s)) s hs).symm
    exact hReg.elim (hOne false) (hOne true)
  have hUae (j : ℕ) : (U j : LocalAmbient n→LocalAmbient n)=ᵐ[μ] radialTangentField (A j) :=
    oneFormValueL2_smooth_ae (hA j)
  have hpLim : ∀ᵐ y ∂μ,Tendsto (fun j=>U j y) atTop (𝓝 (p y)) := by
    filter_upwards [hAE,ae_all_iff.mpr hUae] with y hy hU
    apply tendsto_const_nhds.congr'
    filter_upwards [hy] with j hj
    exact (hU j).trans hj.1 |>.symm
  have hpMeas : AEStronglyMeasurable p μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => Lp.aestronglyMeasurable (U j)) hpLim
  have hpBd : ∀ᵐ y ∂μ,‖p y‖≤C := by
    filter_upwards [hAE,hSupp] with y hy hyS
    obtain ⟨j,hj⟩ := hy.exists
    have hy₁ : ‖y‖=1 := mem_sphere_zero_iff_norm.mp hyS.1
    rw [← hj.1]
    exact hB j y hy₁
  let hp : MemLp p 2 μ := MemLp.of_bound hpMeas C hpBd
  let ζ := hp.toLp p
  have hζ : (ζ:LocalAmbient n→LocalAmbient n)=ᵐ[μ] p := hp.coeFn_toLp
  have hTraceL2 (j : ℕ) : surfaceTangentFieldL2 hM (A j) (hA j)=surfaceTangentFieldL2 hM (V false) (hV false) := by
    apply Lp.ext
    filter_upwards [surfaceTangentFieldL2_ae hM (A j) (hA j),surfaceTangentFieldL2_ae hM (V false) (hV false),
      (ae_restrict_mem hM.1.measurableSet : ∀ᵐ y ∂surfaceMeasure M,y∈M)] with y h1 h2 hy
    rw [h1,h2,hTrace j y hy]
  have hUb (j : ℕ) : ∀ᵐ y ∂μ,‖U j y‖≤C := by
    filter_upwards [hUae j,hSupp] with y hUy hy
    rw [hUy]
    exact hB j y (mem_sphere_zero_iff_norm.mp hy.1)
  have hSqLim : Tendsto (fun j=>∫ y,‖U j y-p y‖^2 ∂μ) atTop (𝓝 0) := by
    have h0 : (∫ _ : LocalAmbient n,(0:ℝ) ∂μ)=0 := integral_zero _ _
    rw [← h0]
    apply tendsto_integral_of_dominated_convergence (fun _ => (2*C)^2)
    · intro j
      exact (((Lp.aestronglyMeasurable (U j)).sub hpMeas).norm.aemeasurable.pow_const (2:ℕ)).aestronglyMeasurable
    · exact integrable_const _
    · intro j
      filter_upwards [hUb j,hpBd] with y hy hpy
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) _
    · filter_upwards [hpLim] with y hy
      have h := (hy.sub (tendsto_const_nhds (x:=p y))).norm.pow 2
      simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using h
  have hnSq (j : ℕ) : ‖U j-ζ‖^2=∫ y,‖U j y-p y‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U j) ζ,hζ] with y h1 h2
    rw [h1,Pi.sub_apply,h2,real_inner_self_eq_norm_sq]
  have hNormSq := hSqLim.congr (fun j=>(hnSq j).symm)
  have hNorm : Tendsto (fun j=>‖U j-ζ‖) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hNormSq
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h
  have hULim : Tendsto U atTop (𝓝 ζ) := tendsto_sub_nhds_zero_iff.mp (tendsto_zero_iff_norm_tendsto_zero.mpr hNorm)
  have hExtLim : Tendsto (fun j=>∫ y,exteriorEnergy (A j) y ∂μ) atTop (𝓝 (∫ y,K y ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _=>D)
    · intro j
      have hCont : ContinuousOn (exteriorEnergy (A j)) (unitSphere n) := by
        intro y hy
        have hy₀ : y≠0 := by intro h; change ‖y‖=1 at hy; simp[h] at hy
        apply ContinuousAt.continuousWithinAt
        change ContinuousAt (fun x=>(1/2:ℝ)*∑ i:Fin (n+2),∑ j':Fin (n+2),
          (exteriorComponent (A j) (coordinateVector i) (coordinateVector j') x)^2) y
        refine continuousAt_const.mul (tendsto_finsetSum _ fun i _=>tendsto_finsetSum _ fun j' _=>?_ )
        exact (contDiffAt_exteriorComponent_one hy₀ (hA j) (coordinateVector i) (coordinateVector j')).pow 2
      have hμ : μ=(μHE[n+1] : Measure (LocalAmbient n)).restrict (unitSphere n) := by
        rw [unitSphere_eq_sphere]
        exact sphereVolume_eq_hausdorff_restrict n
      rw [hμ]
      exact hCont.aestronglyMeasurable (isCompact_unitSphere n).measurableSet
    · exact integrable_const _
    · intro j
      filter_upwards [hSupp] with y hy
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤exteriorEnergy (A j) y from alternatingNormSquared_nonneg _)]
      exact hExt j y (mem_sphere_zero_iff_norm.mp hy.1)
    · filter_upwards [hAE] with y hy
      exact tendsto_const_nhds.congr' (hy.mono fun _ hj=>hj.2.symm)
  exact ⟨A,hA,ζ,hζ,hTraceL2,hULim,hExtLim⟩

end YauGap.Hodge
