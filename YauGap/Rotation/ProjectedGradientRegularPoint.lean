module
public import YauGap.Rotation.ProjectedGradientRegularAbsGreen
public import YauGap.Sampling.LocalSphereAnnulusPositive
public import YauGap.Sampling.LocalAbsorptionBulkDeficit

@[expose] public noncomputable section
open scoped ENNReal Topology ContDiff InnerProductSpace Classical
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Spectral Limit

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n→Bool}

theorem projectedRegular_glue_comp_integrable (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    (F:Bool→E (n+2)→ℝ) (hF:∀s,Continuous (F s))
    (g:ℝ→ℝ) (hg:Continuous g) (k:E (n+2)→ℝ) (hk:Continuous k) :
    Integrable (fun y=>g (glueSphereRegions M c F y)*k y) (sphereVolume n) := by
  have he : (fun y=>g (glueSphereRegions M c F y)*k y)=
      glueSphereRegions M c (fun s y=>g (F s y)*k y) := by
    funext y
    by_cases h:y∈region M c false <;> simp [glueSphereRegions,h]
  rw [he]
  exact local_glued_sphere_integrable hM hc _ (fun s=>(hg.comp (hF s)).mul hk)

theorem projectedRegular_abs_annulus_point (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    (F:Bool→E (n+2)→ℝ) (hF:∀s,ContDiff ℝ ∞ (F s))
    (u:ℝ) (p:E (n+2)) (hp:‖p‖=1)
    (hNear:ContinuousWithinAt (glueSphereRegions M c F) (unitSphere n) p)
    {c₀ d:ℝ} (hc₀:0<c₀) (hcd:c₀<d) (hd:d≤1) :
    let G:=glueSphereRegions M c F
    let K:=localInversePower (X:=E (n+2)) (n:ℝ) (Real.sqrt d/2)
    let O:=localSphereAnnulusTest n p c₀ d
    ENNReal.ofReal |(∫ y,|G y-u| * O y ∂sphereVolume n)-
      |G p-u| *(∫ y,O y ∂sphereVolume n)| ≤
      4*localKernelAction (sphereVolume n) K
        (fun y=>ENNReal.ofReal ‖glueSphereRegions M c (roundGradient∘F) y‖) p+
      4*localKernelAction (surfaceMeasure M) K
        (fun y=>ENNReal.ofReal |F false y-F true y|) p := by
  dsimp only
  let G:=glueSphereRegions M c F
  let K:=localInversePower (X:=E (n+2)) (n:ℝ) (Real.sqrt d/2)
  let O:=localSphereAnnulusTest n p c₀ d
  let ν:=sphereVolume n
  let P:=4*localKernelAction ν K
        (fun y=>ENNReal.ofReal ‖glueSphereRegions M c (roundGradient∘F) y‖) p+
      4*localKernelAction (surfaceMeasure M) K
        (fun y=>ENNReal.ofReal |F false y-F true y|) p
  let m:=∫ y,O y ∂ν
  let D:=∫ y,|G y-u| * O y ∂ν
  change ENNReal.ofReal |D-|G p-u| *m|≤P
  by_cases hP:P=⊤
  · simp [hP]
  have hO:Continuous O := ((contDiff_localRadialAnnulusDensity n hc₀ hcd (by linarith : d<4)).comp
      (contDiff_localChordCoordinate p)).continuous
  have hOm:Integrable O ν:=integrable_localSphereAnnulusTest p hc₀ hcd (by linarith)
  have hm:0≤m:=integral_nonneg (localSphereAnnulusTest_nonneg p hcd)
  have hVOn : ∀ᵐ y ∂ν,y∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hDint:Integrable (fun y=>|G y-u| * O y) ν:=
    projectedRegular_glue_comp_integrable hM hc F (fun s=>(hF s).continuous) _ (continuous_id.sub continuous_const).abs _ hO
  have hA (ε:ℝ) (hε:0<ε) : |D-|G p-u| *m| ≤ P.toReal+3*ε*m := by
    obtain ⟨δ,hδ,hNG⟩:=Metric.continuousWithinAt_iff.mp hNear ε hε
    let b:=min (δ^2/2) (c₀/2)
    let a:=b/2
    have hb:0<b:=lt_min (by positivity) (by positivity)
    have ha:0<a:=by positivity
    have hab:a<b:=by dsimp [a];linarith
    have hbc:b≤c₀:=(min_le_right _ _).trans (by linarith)
    have hbδ:b<δ^2:=(min_le_left _ _).trans_lt (by nlinarith)
    let I:=localSphereAnnulusTest n p a b
    have hI:Continuous I:=((contDiff_localRadialAnnulusDensity n ha hab (by linarith : b<4)).comp
      (contDiff_localChordCoordinate p)).continuous
    have hIm:Integrable I ν:=integrable_localSphereAnnulusTest p ha hab (by linarith)
    have hMass:(∫ y,I y ∂ν)=m:=localSphereAnnulus_mass_eq_disjoint p hp ha hab hbc hcd (by linarith)
    let Q:=fun y=>unmaskedPositiveScalar ε (G y-u)
    have hQI:Integrable (fun y=>Q y*I y) ν:=
      projectedRegular_glue_comp_integrable hM hc F (fun s=>(hF s).continuous) _
        ((unmaskedPositiveScalar_smooth hε).continuous.comp (continuous_id.sub continuous_const)) _ hI
    have hQO:Integrable (fun y=>Q y*O y) ν:=
      projectedRegular_glue_comp_integrable hM hc F (fun s=>(hF s).continuous) _
        ((unmaskedPositiveScalar_smooth hε).continuous.comp (continuous_id.sub continuous_const)) _ hO
    have hOuter: |(∫ y,Q y*O y ∂ν)-D|≤ε*m:=by
      have hL:D≤∫ y,Q y*O y ∂ν:=integral_mono hDint hQO (fun y=>mul_le_mul_of_nonneg_right
        (unmaskedPositiveScalar_bounds hε _).2.1 (localSphereAnnulusTest_nonneg p hcd y))
      have hU:(∫ y,Q y*O y ∂ν)≤D+ε*m:=by
        rw [←integral_const_mul,←integral_add hDint (hOm.const_mul ε)]
        apply integral_mono hQO (hDint.add (hOm.const_mul ε))
        intro y
        change Q y*O y≤ |G y-u| * O y+ε*O y
        rw [←add_mul]
        exact mul_le_mul_of_nonneg_right (unmaskedPositiveScalar_bounds hε _).2.2 (localSphereAnnulusTest_nonneg p hcd y)
      exact abs_le.mpr ⟨by linarith [mul_nonneg hε.le hm],by linarith⟩
    have hInner: |(∫ y,Q y*I y ∂ν)-|G p-u| *m|≤2*ε*m:=by
      have hPt : ∀ᵐ y ∂ν, abs (Q y-|G p-u|) * I y≤(2*ε)*I y := by
        filter_upwards [hVOn] with y hy
        by_cases hC:localChordCoordinate p y≤b
        · have hDB:dist y p<δ:=by
            rw [localChordCoordinate_eq p y hp hy,volumeSquaredChord,←dist_eq_norm] at hC
            nlinarith [dist_nonneg (x:=y) (y:=p)]
          have hNear':|G y-G p|<ε:=by
            simpa only [Real.dist_eq] using hNG hy hDB
          have hQBound : abs (Q y-|G y-u|) ≤ ε := by
            rw [abs_of_nonneg (sub_nonneg.mpr (unmaskedPositiveScalar_bounds hε _).2.1)]
            linarith [(unmaskedPositiveScalar_bounds hε (G y-u)).2.2]
          have hAbs:abs (|G y-u|-|G p-u|)≤|G y-G p| := by
            have h:=abs_abs_sub_abs_le_abs_sub (G y-u) (G p-u)
            rw [show G y-u-(G p-u)=G y-G p by ring] at h
            exact h
          have hQ : abs (Q y-|G p-u|)≤2*ε:=by
            calc
              _=|(Q y-|G y-u|)+(|G y-u|-|G p-u|)|:=by congr 1;ring
              _≤_:= (abs_add_le _ _).trans (by linarith)
          exact mul_le_mul_of_nonneg_right hQ (localSphereAnnulusTest_nonneg p hab y)
        · have h0:I y=0:=localRadialAnnulusDensity_zero_off n hab (Or.inr (lt_of_not_ge hC))
          simp [h0]
      rw [←hMass,←integral_const_mul,←integral_sub hQI (hIm.const_mul _)]
      calc
        _≤∫ y,|Q y*I y-|G p-u| *I y| ∂ν:=by
          simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ:=ν) (fun y=>Q y*I y-|G p-u| *I y))
        _≤∫ y,(2*ε)*I y ∂ν:=by
          apply integral_mono_ae (hQI.sub (hIm.const_mul _)).abs (hIm.const_mul _)
          filter_upwards [hPt] with y hy
          rw [Pi.sub_apply,←sub_mul,abs_mul,abs_of_nonneg (localSphereAnnulusTest_nonneg p hab y)]
          exact hy
        _=2*ε*(∫ y,I y ∂ν):=integral_const_mul _ _
    have hB := projectedRegular_abs_green_bound hM hc F hF u hε p hp ha hab hbc hcd hd
    change ENNReal.ofReal |(∫ y,Q y*O y ∂ν)-(∫ y,Q y*I y ∂ν)|≤P at hB
    have hMid:=ENNReal.toReal_mono hP hB
    rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hMid
    have hOuter' := abs_le.mp hOuter
    have hInner' := abs_le.mp hInner
    have hMid' := abs_le.mp hMid
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  by_contra! hbad
  have hLT := ENNReal.toReal_lt_toReal hP ENNReal.ofReal_ne_top |>.mpr hbad
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hLT
  let ε:=(abs (D-|G p-u| *m)-P.toReal)/(4*(1+m))
  have hε:0<ε:=div_pos (by linarith) (by positivity)
  have hh:=hA ε hε
  have he:3*ε*m<abs (D-|G p-u| *m)-P.toReal := by
    dsimp [ε]
    have hf:0<4*(1+m):=by positivity
    field_simp [hf.ne']
    nlinarith [mul_nonneg hm (show 0≤abs (D-|G p-u| *m)-P.toReal by linarith)]
  linarith

end YauGap.Rotation
