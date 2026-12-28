module
public import YauGap.Rotation.AngularGlobalLocalIdentity
public import YauGap.Rotation.AngularGlobalMass
public import YauGap.Rotation.ExponentialCompactActualBundle

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric Finset YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 4000000

/-- Original angular supremum assembly on the actual finite physical
radius family. The norm-increment budget is the genuine separate
fixed-rotation/Haar estimate, not an assumed angular bound. The only
remaining data are literal cutoff, growth, mass and derivative budgets. -/
theorem angularGlobal_actual_sum (hn:2≤n)
    {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (μ:Measure G)[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]
    (ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν][IsMulLeftInvariant ν]:
    ∃ δ D:ℝ,0<δ∧0<D∧∀ {M:Set V}(hM:Hypersurface M)
      {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
      {d σ b K₀:ℝ},0<d→0<σ→0<b→b≤1→b<δ→0≤K₀→
      ∀ {ι:Type*}(I:Finset ι)(r κ Inc Eerr:ι→ℝ)(P:ι→Set V)(A e:ι→V→ℝ)
        (L:ι→ℝ≥0)(hA:∀j,LipschitzOnWith (L j) (A j) (unitSphere n)),
      let μM:=ENNReal.ofReal d•surfaceMeasure M
      let s:=d*W
      (∀j∈I,0<r j∧r j≤1/8∧0≤κ j∧κ j*r j≤K₀*σ∧0≤Inc j∧0≤Eerr j)→
      (∀j∈I,MeasurableSet (P j)∧P j⊆M∧Measurable (A j)∧Measurable (e j))→
      (∀j∈I,∀x, (0≤A j x∧A j x≤1)∧0≤e j x)→
      (∀j∈I,∀ᵐ x∂surfaceMeasure M,x∉P j→A j x=0∧intrinsicTraceGradient M (A j) x=0)→
      (∀j∈I,∀ᵐ x∂surfaceMeasure M,‖intrinsicTraceGradient M (A j) x‖≤Real.sqrt (A j x)*e j x)→
      (∀j∈I,∀x ρ,0<ρ→ρ≤6*(b*r j)→(μM.restrict (P j)) (ball x ρ)≤ENNReal.ofReal (κ j*ρ^n))→
      (∀j∈I,∀x∈P j,∀ρ,0<ρ→ρ≤6*(b*r j)→μM (ball x ρ)≤ENNReal.ofReal (κ j*ρ^n))→
      (∀j∈I,(∫⁻x,ENNReal.ofReal (e j x)^2∂μM)≤ENNReal.ofReal (Eerr j))→
      (∀j∈I,∀ (t:ℝ) [IsProbabilityMeasure (shortHaarProbability μ t)],0<t→t≤b*r j→s^2*incrementTensorEnergy (shortHaarProbability μ t)
        (actualPoissonH1TN hM hc (by omega : 0<n) (actualLipschitzGraph hM hc (A j) (hA j)))≤Inc j)→
      ∃ B:ι→ℝ,(∀j∈I,0≤B j)∧
        (∀j∈I,∀t,0<t→t≤b*r j→(ENNReal.ofReal d*(roundVolume n univ))^2*
          ENNReal.ofReal (angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure M)
            (fun x:S=>A j x.val) (physicalSurfaceNormal M c))≤ENNReal.ofReal (B j))∧
        ∑j∈I,B j≤(∑j∈I,Inc j)+D*K₀*b*σ*(
          (∑j∈I,((∫x,‖A j x‖^2∂μM)+(∫x,‖intrinsicTraceGradient M (A j) x‖^2∂μM)))+
          ∑j∈I,Eerr j):=by
  obtain ⟨δK,C,hδK,hC,hKernel⟩:=exists_actualCompactAngularKernel hn μ hw haw ν
  obtain ⟨δX,CX,hδX,hCX,hCross⟩:=angularScale_actualCross_real n hn
  obtain ⟨δS,hδS,hSup⟩:=angularScale_actualSup_spec n hn
  obtain ⟨CM,hCM,hMass⟩:=angularGlobal_actual_mass_square n
  let δ:=min δK (min δX (min δS (1/2)))
  let D₀:=angularGlobalOrderConstant n*C+(n:ℝ)*C*CM
  let D:=2*D₀+4*CX*C^2
  have hD₀:0<D₀:=add_pos_of_pos_of_nonneg (mul_pos (angularGlobalOrderConstant_pos n) hC) (by positivity)
  have hδ:0<δ:=lt_min hδK (lt_min hδX (lt_min hδS (by norm_num)))
  refine ⟨δ,D,hδ,by dsimp[D];positivity,?_⟩
  intro M hM c hc d σ b K₀ hd hσ hb hb1 hbδ hK₀ ι I r κ Inc Eerr P A e L hA
  dsimp only
  intro hr hMe hAb hSupp hJ eRow pRow hEn hInc
  let μM:Measure V:=ENNReal.ofReal d•surfaceMeasure M
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure μM:=Measure.smul_finite _ ENNReal.ofReal_ne_top
  let s:=d*W
  have hs:0<s:=mul_pos hd (roundVolume_mass_pos n)
  let m:=sphericalSurfaceMeasure M
  let E(j:ι):ℝ:=(∫x,‖A j x‖^2∂μM)+(∫x,‖intrinsicTraceGradient M (A j) x‖^2∂μM)
  have hE(j:ι):0≤E j:=add_nonneg (integral_nonneg fun _=>sq_nonneg _) (integral_nonneg fun _=>sq_nonneg _)
  let F(j:ι)(t:ℝ):ℝ:=angularScaleSharpIntegral μ ν w t m (fun x:S=>A j x.val) (physicalSurfaceNormal M c)
  let X(j:ι)(t:ℝ):ℝ:=∫x:S,⟪intrinsicTraceGradient M (A j) x,
    angularScaleNormalIntegral M c (sphericalRadialAreaRatio V n) t (shortHaarKernel μ ν w t)
      (angularScaleWeightedMeasure m (fun x:S=>A j x.val)) x⟫_ℝ∂m
  let M₀(j:ι):ℝ:=angularScaleLocalSup (F j) (b*r j)
  let U(j:ι):ℝ:=(Inc j/2+D₀*K₀*b*σ*E j)/s^2
  have hsmall(j:ι)(hj:j∈I):b*r j<δ:=by
    have h1:b*r j≤b:=mul_le_of_le_one_right hb.le ((hr j hj).2.1.trans (by norm_num))
    exact h1.trans_lt hbδ
  have hBall(j:ι)(hj:j∈I)(t:ℝ)(ht:0<t)(htr:t≤b*r j):MeasurableSet (shortRotationBall V t):=by
    obtain ⟨B⟩:=hKernel t ht ((htr.trans_lt (hsmall j hj)).trans_le (min_le_left _ _))
    exact B.sharp.ball_measurable
  obtain ⟨Smax,hSmax,hSpec⟩:=hSup hM hc
  have hSP(j:ι)(hj:j∈I):0≤M₀ j∧M₀ j≤Smax∧∀t,0<t→t≤b*r j→F j t≤M₀ j:=
    hSpec a w hw haw (μ:=μ) (ν:=ν) (fun x:S=>A j x.val) ((hMe j hj).2.2.1.comp measurable_subtypeVal)
      (fun x=>(hAb j hj x.val).1) (mul_pos hb (hr j hj).1)
      ((hsmall j hj).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (hBall j hj)
  have hFn(j:ι)(hj:j∈I)(t:ℝ)(ht:0<t)(htr:t≤b*r j):0≤F j t:=by
    letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
    obtain ⟨hNm,hNu⟩:=physicalSurfaceNormal_measurable_unit hM hc
    exact angularScaleSharpIntegral_nonneg μ ν w t (hBall j hj t ht htr) m (fun x:S=>A j x.val) _
      ((hMe j hj).2.2.1.comp measurable_subtypeVal) hNm (fun x=>(hAb j hj x.val).1) hNu
  have hFin(j:ι)(hj:j∈I):∃ B:ℝ,∀t,0<t→t≤b*r j→0≤F j t∧F j t≤B:=
    ⟨Smax,fun t ht htr=>⟨hFn j hj t ht htr,((hSP j hj).2.2 t ht htr).trans (hSP j hj).2.1⟩⟩
  have hCrossActual(j:ι)(hj:j∈I)(t:ℝ)(ht:0<t)(htr:t≤b*r j):
      (X j t)^2≤(CX*C^2)*(κ j/s)*t*M₀ j*(Eerr j/s):=by
    obtain ⟨B⟩:=hKernel t ht ((htr.trans_lt (hsmall j hj)).trans_le (min_le_left _ _))
    have hGrowW:∀x ρ,0<ρ→ρ≤t→μM.withDensity (fun y=>ENNReal.ofReal (A j y)) (ball x ρ)≤ENNReal.ofReal (κ j*ρ^n):=by
      intro x ρ hρ hρt
      have hL:=angularGlobal_weighted_restrict hd (A j) (hMe j hj).2.2.1
        (fun x=>(hAb j hj x).1) (hMe j hj).1 (hSupp j hj |>.mono fun x hx hp=>(hx hp).1)
      refine (hL (ball x ρ)).trans (eRow j hj x ρ hρ ?_)
      linarith
    have hGrowN:=profileWeighted_ball_physical hM (A j) (hMe j hj).2.2.1 hd (hr j hj).2.2.1 hGrowW
    have hE' := angularGlobal_normalized_energy hM hd (hr j hj).2.2.2.2.2 (e j) (hEn j hj)
    have hF' := actual_normalized_surface_ae_transfer hM (hJ j hj)
    exact hCross hM hc a w hw haw (μ:=μ) (ν:=ν) (fun x:S=>A j x.val) (fun x:S=>e j x.val)
      ((hMe j hj).2.2.1.comp measurable_subtypeVal) ((hMe j hj).2.2.2.comp measurable_subtypeVal)
      (fun x=>(hAb j hj x.val).1) (fun x=>(hAb j hj x.val).2)
      (fun x:S=>intrinsicTraceGradient M (A j) x.val) hF' ht htr
      ((hsmall j hj).trans_le ((min_le_right _ _).trans (min_le_left _ _))) B.t_pi
      (div_nonneg (hr j hj).2.2.1 hs.le) (sphericalRadialAreaRatio_pos n) hC.le
      (div_nonneg (hr j hj).2.2.2.2.2 hs.le) (hBall j hj) _ B.radial_integrable B.deriv hGrowN hE'
  have hPoint(j:ι)(hj:j∈I)(t:ℝ)(ht:0<t)(htr:t≤b*r j):F j t≤U j+2*|X j t|:=by
    obtain ⟨B⟩:=hKernel t ht ((htr.trans_lt (hsmall j hj)).trans_le (min_le_left _ _))
    letI:IsProbabilityMeasure (shortHaarProbability μ t):=shortHaarProbability_isProbability μ B.sharp.ball_measurable
      (fun h=>by have H:=B.sharp.ball_mass_pos;rw [h,ENNReal.toReal_zero] at H;exact lt_irrefl _ H)
    have htR:t≤r j:=htr.trans (mul_le_of_le_one_left (hr j hj).1.le hb1)
    have htSmall:t≤1/2:=((htr.trans_lt (hsmall j hj)).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le
    have hLocal:=angularGlobal_local_physical_bound hM hc hn (hA j) (hMe j hj).2.2.1
      (fun x=>(hAb j hj x).1) (hMe j hj).1 (hSupp j hj) hw haw B ht htSmall hC.le hd
      (hr j hj).2.2.1 (fun x ρ hp hρ=>eRow j hj x ρ hp (by linarith))
    change s^2*F j t≤s^2*(1/2)*incrementTensorEnergy (shortHaarProbability μ t)
      (actualPoissonH1TN hM hc (by omega:0<n) (actualLipschitzGraph hM hc (A j) (hA j)))+
      angularGlobalOrderConstant n*C*κ j*t*E j+(n:ℝ)*C*t^2*(∫x,|A j x|∂μM)^2+s^2*2*|X j t| at hLocal
    have hAlp:MemLp (A j) 2 μM:=(memLp_const (1:ℝ)).mono' (hMe j hj).2.2.1.aestronglyMeasurable
      (ae_of_all _ fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (hAb j hj x).1.1];exact (hAb j hj x).1.2)
    have hMass':=(hMass μM (P j) (hMe j hj).1 ((hMe j hj).2.1.trans hM.2.2.1)
      (b*r j) (κ j) (mul_pos hb (hr j hj).1)
      ((mul_le_of_le_one_left (hr j hj).1.le hb1).trans (hr j hj).2.1) (hr j hj).2.2.1 (pRow j hj) (A j) hAlp
      (Measure.ae_smul_measure ((hSupp j hj).mono fun x hx hp=>(hx hp).1) _))
    have hEG:(∫x,‖A j x‖^2∂μM)≤E j:=le_add_of_nonneg_right (integral_nonneg fun _=>sq_nonneg _)
    have hTκ:κ j*t≤K₀*b*σ:=by
      calc
        _≤κ j*(b*r j):=mul_le_mul_of_nonneg_left htr (hr j hj).2.2.1
        _=b*(κ j*r j):=by ring
        _≤b*(K₀*σ):=mul_le_mul_of_nonneg_left (hr j hj).2.2.2.1 hb.le
        _=_:=by ring
    have hκj:0≤κ j:=(hr j hj).2.2.1
    have hrj:0<r j:=(hr j hj).1
    have hEj:0≤E j:=hE j
    have hMassB:t^2*(∫x,|A j x|∂μM)^2≤CM*K₀*b*σ*E j:=by
      calc
        _≤t^2*(CM*κ j/(b*r j)*E j):=mul_le_mul_of_nonneg_left
          (hMass'.trans (mul_le_mul_of_nonneg_left hEG (by positivity))) (sq_nonneg _)
        _≤(b*r j)^2*(CM*κ j/(b*r j)*E j):=mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ ht.le htr 2) (by positivity)
        _=CM*b*(κ j*r j)*E j:=by field_simp [(hr j hj).1.ne',hb.ne'] <;> ring
        _≤_:=by
          calc
            _≤CM*b*(K₀*σ)*E j:=mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hr j hj).2.2.2.1 (mul_nonneg hCM.le hb.le)) hEj
            _=_:=by ring
    have hInc':=mul_le_mul_of_nonneg_right (hInc j hj t ht htr) (by norm_num:(0:ℝ)≤1/2)
    have hTg:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTκ
      (mul_nonneg (angularGlobalOrderConstant_pos n).le hC.le)) (hE j)
    have hMg:=mul_le_mul_of_nonneg_left hMassB (show 0≤(n:ℝ)*C by positivity)
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
    change F j t*s^2≤(U j+2*|X j t|)*s^2
    rw [show (U j+2*|X j t|)*s^2=Inc j/2+D₀*K₀*b*σ*E j+s^2*2*|X j t| by
      dsimp only [U];field_simp [hs.ne'] <;> ring]
    dsimp only [D₀]
    nlinarith only [hLocal,hInc',hTg,hMg]
  let B(j:ι):ℝ:=s^2*M₀ j
  have hAbs:=angularScale_simultaneous_absorption I F X r (fun j=>κ j/s) (fun j=>Eerr j/s) U
    (b:=b) (σ:=σ/s) (C:=CX*C^2) (K:=K₀) (E₀:=(∑j∈I,Eerr j)/s) (U₀:=∑j∈I,U j)
    hb (div_pos hσ hs) (by positivity) hK₀ (div_nonneg (Finset.sum_nonneg fun j hj=>(hr j hj).2.2.2.2.2) hs.le)
    (fun j hj=>⟨(hr j hj).1,div_nonneg (hr j hj).2.2.1 hs.le,div_nonneg (hr j hj).2.2.2.2.2 hs.le⟩)
    (fun j hj=>by
      rw [div_mul_eq_mul_div,←mul_div_assoc]
      exact div_le_div_of_nonneg_right (hr j hj).2.2.2.1 hs.le)
    (by rw [←Finset.sum_div]) le_rfl hFin hCrossActual hPoint
  refine ⟨B,fun j hj=>mul_nonneg (sq_nonneg _) (hSP j hj).1,?_ ,?_⟩
  · intro j hj t ht htr
    exact angularGlobal_physical_ENNReal hd (hFn j hj t ht htr)
      (mul_le_mul_of_nonneg_left ((hSP j hj).2.2 t ht htr) (sq_nonneg _))
  · have h:=mul_le_mul_of_nonneg_left hAbs (sq_nonneg s)
    rw [Finset.mul_sum] at h
    change ∑j∈I,B j≤_ at h
    have hUS:(∑j∈I,U j)=((∑j∈I,Inc j)/2+D₀*K₀*b*σ*(∑j∈I,E j))/s^2:=by
      dsimp only [U]
      rw [←Finset.sum_div,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum]
    rw [hUS] at h
    have hEq:s^2*(2*((∑j∈I,Inc j)/2+D₀*K₀*b*σ*(∑j∈I,E j))/s^2+
      4*(CX*C^2)*K₀*((∑j∈I,Eerr j)/s)*b*(σ/s))=
      (∑j∈I,Inc j)+2*D₀*K₀*b*σ*(∑j∈I,E j)+4*CX*C^2*K₀*b*σ*(∑j∈I,Eerr j):=by field_simp [hs.ne'] <;> ring
    rw [show s^2*(2*(((∑j∈I,Inc j)/2+D₀*K₀*b*σ*(∑j∈I,E j))/s^2)+
      4*(CX*C^2)*K₀*((∑j∈I,Eerr j)/s)*b*(σ/s))=
      s^2*(2*((∑j∈I,Inc j)/2+D₀*K₀*b*σ*(∑j∈I,E j))/s^2+
      4*(CX*C^2)*K₀*((∑j∈I,Eerr j)/s)*b*(σ/s)) by ring,hEq] at h
    refine h.trans ?_
    have hES:0≤∑j∈I,E j:=Finset.sum_nonneg fun j _=>hE j
    have hRS:0≤∑j∈I,Eerr j:=Finset.sum_nonneg fun j hj=>(hr j hj).2.2.2.2.2
    change _≤(∑j∈I,Inc j)+D*K₀*b*σ*((∑j∈I,E j)+(∑j∈I,Eerr j))
    dsimp only [D]
    nlinarith only [mul_nonneg (show 0≤4*CX*C^2*K₀*b*σ by positivity) hES,
      mul_nonneg (show 0≤2*D₀*K₀*b*σ by positivity) hRS]

end YauGap.Rotation
