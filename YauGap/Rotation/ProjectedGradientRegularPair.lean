module
public import YauGap.Rotation.ProjectedGradientRegularPoint
public import YauGap.Sampling.LocalNormalizedSourceStep

@[expose] public noncomputable section
open scoped ENNReal Topology ContDiff InnerProductSpace Classical
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Spectral Limit

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n→Bool}

theorem projectedRegular_annulus_domination (n:ℕ) (hn:1≤n) :
    ∃ C>0,∀ (p x z:E (n+2)),‖p‖=1→‖x‖=1→‖z‖=1→
      ∀ {h:ℝ},0<h→5*h≤1→dist x p≤h→
      localSphereAnnulusTest n x (4*h^2) (9*h^2) z≤
        C*localSphereAnnulusTest n p (h^2/2) (25*h^2) z := by
  obtain ⟨A,hA,hU⟩:=localRadialAnnulusDensity_scale_upper n hn
    (by norm_num : 0<(4:ℝ)) (by norm_num : (4:ℝ)<9)
  obtain ⟨B,hB,hL⟩:=localRadialAnnulusDensity_scale_lower n hn
    (by norm_num : 0<(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1) (by norm_num : (1:ℝ)≤16) (by norm_num : (16:ℝ)<25)
  refine ⟨A/B,div_pos hA hB,?_⟩
  intro p x z hp hx hz h hh hh1 hxp
  have hh2:25*h^2≤1:=by nlinarith
  have hh9:9*h^2≤1:=by nlinarith [sq_nonneg h]
  have hxb:localChordCoordinate x z=(dist z x)^2:=by
    rw [localChordCoordinate_eq x z hx hz,volumeSquaredChord,←dist_eq_norm]
  have hpb:localChordCoordinate p z=(dist z p)^2:=by
    rw [localChordCoordinate_eq p z hp hz,volumeSquaredChord,←dist_eq_norm]
  by_cases hzB : localChordCoordinate x z∈Icc (4*h^2) (9*h^2)
  · have hz₂:2*h≤dist z x:=by
      rw [hxb] at hzB
      by_contra! hf
      nlinarith [hzB.1,dist_nonneg (x:=z) (y:=x)]
    have hz₃:dist z x≤3*h:=by
      rw [hxb] at hzB
      by_contra! hf
      nlinarith [hzB.2,dist_nonneg (x:=z) (y:=x)]
    have hzp : dist z p∈Icc h (4*h):=⟨by linarith [dist_triangle z p x,dist_comm p x],by linarith [dist_triangle z x p]⟩
    have hpB : localChordCoordinate p z∈Icc (1*h^2) (16*h^2):=by
      rw [hpb]
      constructor <;> nlinarith [hzp.1,hzp.2,dist_nonneg (x:=z) (y:=p)]
    have hLower:=hL hh hh2 (localChordCoordinate p z) hpB
    have hUpper:=hU hh hh9 (localChordCoordinate x z)
    change localRadialAnnulusDensity n (4*h^2) (9*h^2) (localChordCoordinate x z)≤
      A/B*localRadialAnnulusDensity n (h^2/2) (25*h^2) (localChordCoordinate p z)
    rw [show h^2/2=(1/2)*h^2 by ring]
    calc
      _≤A/h^(n+1):=hUpper
      _=A/B*(B/h^(n+1)):=by field_simp [hB.ne']
      _≤_:=mul_le_mul_of_nonneg_left hLower (by positivity)
  · have hhOff:localChordCoordinate x z<4*h^2∨9*h^2<localChordCoordinate x z:=by
      by_contra! hh'
      exact hzB hh'
    rw [localSphereAnnulusTest,localRadialAnnulusDensity_zero_off n (by nlinarith [sq_pos_of_pos hh]) hhOff]
    exact mul_nonneg (by positivity) (localSphereAnnulusTest_nonneg p (by nlinarith [sq_pos_of_pos hh]) z)

noncomputable def projectedRegular_potential (M:Set (E (n+2))) (c:Round n→Bool)
    (F:Bool→E (n+2)→ℝ) (r:ℝ) (p:E (n+2)) : ℝ≥0∞ :=
      4*localKernelAction (sphereVolume n) (localInversePower (n:ℝ) r)
        (fun y=>ENNReal.ofReal ‖glueSphereRegions M c (roundGradient∘F) y‖) p+
      4*localKernelAction (surfaceMeasure M) (localInversePower (n:ℝ) r)
        (fun y=>ENNReal.ofReal |F false y-F true y|) p

theorem projectedRegular_potential_mono (F:Bool→E (n+2)→ℝ) (p:E (n+2)) {r R:ℝ} (h:r≤R) :
    projectedRegular_potential M c F r p≤projectedRegular_potential M c F R p := by
  unfold projectedRegular_potential localKernelAction
  gcongr <;> exact localInversePower_lt_radius_mono (n:ℝ) h _ _

/-- True two-point estimate without unjustified segment smoothing:
compare actual overlapping smooth annular means to the pointwise values at the
two centers. The averaging shells at x lie in the uniformly positive region
of the larger averaging density at p. The only source of error is the actual
regular-gradient plus jump potential. -/
theorem projectedRegular_scalar_pair (n:ℕ) (hn:1≤n) :
    ∃ C>0,∀ (M:Set (E (n+2))) (c:Round n→Bool) (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    (F:Bool→E (n+2)→ℝ) (hF:∀s,ContDiff ℝ ∞ (F s))
    (p x:E (n+2)),‖p‖=1→‖x‖=1→
    ContinuousWithinAt (glueSphereRegions M c F) (unitSphere n) p→
    ContinuousWithinAt (glueSphereRegions M c F) (unitSphere n) x→
    ∀ {h:ℝ},0<h→5*h≤1→dist x p≤h→
      ENNReal.ofReal |glueSphereRegions M c F x-glueSphereRegions M c F p|≤
        ENNReal.ofReal C*(projectedRegular_potential M c F (5*h/2) p+
          projectedRegular_potential M c F (5*h/2) x) := by
  obtain ⟨D,hD,hDom⟩:=projectedRegular_annulus_domination n hn
  obtain ⟨m,hm,hMass⟩:=localSphereAnnulus_mass_uniform_positive n
  let C:=(D+1)/m
  have hC:0<C:=by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro M c hM hc F hF p x hp hx hpC hxC h hh hh1 hxp
  let G:=glueSphereRegions M c F
  let u:=G p
  let ν:=sphereVolume n
  let a:=h^2/2
  let b:=25*h^2
  let e:=4*h^2
  let f:=9*h^2
  have ha:0<a:=by positivity
  have hab:a<b:=by dsimp [a,b];nlinarith [sq_pos_of_pos hh]
  have hb:b≤1:=by dsimp [b];nlinarith
  have he:0<e:=by positivity
  have hef:e<f:=by dsimp [e,f];nlinarith [sq_pos_of_pos hh]
  have hf:f≤1:=by dsimp [f];nlinarith [sq_nonneg h]
  let I:=localSphereAnnulusTest n x e f
  let O:=localSphereAnnulusTest n p a b
  let X:=∫ y,|G y-u| * I y ∂ν
  let Y:=∫ y,|G y-u| * O y ∂ν
  let P:=projectedRegular_potential M c F (5*h/2) p
  let Q:=projectedRegular_potential M c F (5*h/2) x
  have hPmono:projectedRegular_potential M c F (Real.sqrt b/2) p≤P:=by
    apply projectedRegular_potential_mono
    dsimp [b]
    rw [show 25*h^2=(5*h)^2 by ring,Real.sqrt_sq (by positivity)]
  have hQmono:projectedRegular_potential M c F (Real.sqrt f/2) x≤Q:=by
    apply projectedRegular_potential_mono
    dsimp [f]
    rw [show 9*h^2=(3*h)^2 by ring,Real.sqrt_sq (by positivity)]
    linarith
  have hPY:=projectedRegular_abs_annulus_point hM hc F hF u p hp hpC ha hab hb
  change ENNReal.ofReal (abs (Y-|G p-u| * (∫ y,O y ∂ν)))≤_ at hPY
  have hY0:0≤Y:=integral_nonneg (fun y=>mul_nonneg (abs_nonneg _) (localSphereAnnulusTest_nonneg p hab y))
  have hY:ENNReal.ofReal Y≤P:=by
    rw [show G p-u=0 by simp [u],abs_zero,zero_mul,sub_zero,abs_of_nonneg hY0] at hPY
    exact hPY.trans hPmono
  have hQX:=projectedRegular_abs_annulus_point hM hc F hF u x hx hxC he hef hf
  change ENNReal.ofReal (abs (X-|G x-u| * (∫ y,I y ∂ν)))≤_ at hQX
  have hX':ENNReal.ofReal (abs (X-|G x-u| * (∫ y,I y ∂ν)))≤Q:=hQX.trans hQmono
  change ENNReal.ofReal |G x-u| ≤ ENNReal.ofReal C*(P+Q)
  by_cases hPQ:P+Q=⊤
  · rw [hPQ,ENNReal.mul_top (by simpa using hC)];exact le_top
  have hpT:P≠⊤:=by exact (ENNReal.add_ne_top.mp hPQ).1
  have hqT:Q≠⊤:=by exact (ENNReal.add_ne_top.mp hPQ).2
  have hYR:=ENNReal.toReal_mono hpT hY
  rw [ENNReal.toReal_ofReal hY0] at hYR
  have hXR:=ENNReal.toReal_mono hqT hX'
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at hXR
  have hI:Continuous I:=((contDiff_localRadialAnnulusDensity n he hef (by linarith : f<4)).comp
      (contDiff_localChordCoordinate x)).continuous
  have hO:Continuous O:=((contDiff_localRadialAnnulusDensity n ha hab (by linarith : b<4)).comp
      (contDiff_localChordCoordinate p)).continuous
  have hIntI:Integrable (fun y=>|G y-u| * I y) ν:=
    projectedRegular_glue_comp_integrable hM hc F (fun s=>(hF s).continuous) _ (continuous_id.sub continuous_const).abs _ hI
  have hIntO:Integrable (fun y=>|G y-u| * O y) ν:=
    projectedRegular_glue_comp_integrable hM hc F (fun s=>(hF s).continuous) _ (continuous_id.sub continuous_const).abs _ hO
  have hXY:X≤D*Y:=by
    rw [←integral_const_mul]
    apply integral_mono_ae hIntI (hIntO.const_mul D)
    filter_upwards [ae_restrict_mem (μ:=(μHE[n+1]:Measure (E (n+2)))) (isCompact_unitSphere n).measurableSet] with y hy
    change |G y-u| * I y≤D*(|G y-u| * O y)
    rw [←mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hDom p x y hp hx hy hh hh1 hxp) (abs_nonneg _)
  have hmI:=hMass x hx he hef (by linarith : f<4)
  have hA:=mul_le_mul_of_nonneg_left hmI (abs_nonneg (G x-u))
  have hAX:= (abs_le.mp hXR).1
  have hDy:=mul_le_mul_of_nonneg_left hYR hD.le
  have hReal: |G x-u| ≤ C*(P.toReal+Q.toReal):=by
    dsimp [C]
    rw [div_mul_eq_mul_div,le_div_iff₀ hm]
    nlinarith [mul_nonneg (ENNReal.toReal_nonneg : 0≤P.toReal) hD.le,
      mul_nonneg (ENNReal.toReal_nonneg : 0≤Q.toReal) hD.le,ENNReal.toReal_nonneg (a:=P)]
  have hOf:=ENNReal.ofReal_le_ofReal hReal
  rwa [ENNReal.ofReal_mul hC.le,ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hpT,ENNReal.ofReal_toReal hqT] at hOf

end YauGap.Rotation
