module

public import YauGap.Sampling.LocalGreenDerivativeRemainder
public import YauGap.Sampling.LocalGreenDerivativePower
public import YauGap.Sampling.LocalGreenDerivativeAngular
public import YauGap.Sampling.LocalRadialCancellation

/-! # Actual annular Green-gradient integration under one-center growth -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Rotation

section Abstract
variable {Z V : Type*} [PseudoMetricSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A true Bochner integral estimate from the inverse-power row at the
single center, on an arbitrary measurable subset of its off-diagonal support. -/
theorem localGreen_integrable_power_bound (η : Measure Z) (n : ℕ)
    {a R K C : ℝ} (ha : 0≤a) (han : a<(n:ℝ)) (hR : 0<R) (hK : 0≤K) (hC : 0≤C)
    (p : Z) (hGrowth : ∀ s:ℝ,0<s→s≤2*R→η (ball p s)≤ENNReal.ofReal (K*s^n))
    {S : Set Z} (hS : MeasurableSet S) (hSub : ∀y∈S,0<dist y p ∧ dist y p<2*R)
    {f : Z→V} (hf : AEStronglyMeasurable f (η.restrict S))
    (hF : ∀ᵐ y∂η.restrict S,‖f y‖≤C*(dist y p)^(-a)) :
    let B := C*(K*2^n*R^((n:ℝ)-a)/(1-(1/2:ℝ)^((n:ℝ)-a)))
    IntegrableOn f S η ∧ ‖∫ y in S,f y∂η‖≤B := by
  let B := C*(K*2^n*R^((n:ℝ)-a)/(1-(1/2:ℝ)^((n:ℝ)-a)))
  have hQ : 0<1-(1/2:ℝ)^((n:ℝ)-a) :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr han))
  have hB : 0≤B := by dsimp [B]; positivity
  have hm := (measurable_localInversePower (X:=Z) a R).comp (measurable_const.prodMk measurable_id : Measurable (fun y:Z=>(p,y)))
  have hPt : ∀ᵐ y∂η.restrict S,ENNReal.ofReal ‖f y‖≤
      ENNReal.ofReal C*localInversePower a R p y := by
    filter_upwards [ae_restrict_mem hS,hF] with y hy h
    have hy' : (p,y)∈{z:Z×Z | 0<dist z.2 z.1∧dist z.2 z.1<2*R} := hSub y hy
    rw [localInversePower,indicator_of_mem hy',←ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal h
  have hL : (∫⁻ y,ENNReal.ofReal ‖f y‖∂η.restrict S)≤ENNReal.ofReal B := by
    calc
      _≤∫⁻ y,ENNReal.ofReal C*localInversePower a R p y∂η.restrict S := lintegral_mono_ae hPt
      _=ENNReal.ofReal C*(∫⁻ y,localInversePower a R p y∂η.restrict S) :=
        lintegral_const_mul _ hm
      _≤ENNReal.ofReal C*(∫⁻ y,localInversePower a R p y∂η) :=
        by gcongr; exact Measure.restrict_le_self
      _≤ENNReal.ofReal C*ENNReal.ofReal (K*2^n*R^((n:ℝ)-a)/(1-(1/2:ℝ)^((n:ℝ)-a))) :=
        by gcongr; exact localInversePower_center_explicit η n ha han hR hK p hGrowth
      _=_ := (ENNReal.ofReal_mul hC).symm
  refine ⟨⟨hf,(hasFiniteIntegral_iff_norm f).mpr (hL.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  exact (norm_integral_le_lintegral_norm f).trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hL).trans_eq (ENNReal.toReal_ofReal hB))

end Abstract

variable {n : ℕ} {M : Set (E (n+2))}

theorem localGreenTail_continuous (n : ℕ) : Continuous (localGreenTail (E (n+2)) n) := by
  let d := fun l:ℝ=>sphericalRadialAreaRatio (E (n+2)) n*Real.sin l^n
  have hd : Continuous d := continuous_const.mul (Real.continuous_sin.pow _)
  have hP : Continuous (fun a:ℝ=>∫ l in Real.pi..a,d l) :=
    intervalIntegral.continuous_primitive (μ:=volume) (fun a b=>hd.intervalIntegrable a b) Real.pi
  have he : localGreenTail (E (n+2)) n = (fun a=>-(∫ l in Real.pi..a,d l)) := by
    funext a
    change (∫ l in a..Real.pi,d l)=-(∫ l in Real.pi..a,d l)
    exact intervalIntegral.integral_symm Real.pi a
  rw [he]
  exact hP.neg

/-- A jointly defined measurable formula, agreeing with the true
spherical derivative on the whole nonpolar sphere. -/
def localGreenGradientFormula (n : ℕ) (p y : E (n+2)) : E (n+2) :=
  (localGreenTail (E (n+2)) n (localGreenAngle p y)/
    (sphericalRadialAreaRatio (E (n+2)) n*(Real.sin (localGreenAngle p y))^(n+1))) •
    (y-⟪y,p⟫_ℝ • p)

theorem localGreenGradientFormula_measurable (p : E (n+2)) :
    Measurable (localGreenGradientFormula n p) := by
  have hA : Continuous (fun y:E (n+2)=>localGreenAngle p y) :=
    Real.continuous_arccos.comp (continuous_id.inner continuous_const)
  have hT := ((localGreenTail_continuous n).comp hA).measurable
  have hDen : Measurable (fun y:E (n+2)=>sphericalRadialAreaRatio (E (n+2)) n*(Real.sin (localGreenAngle p y))^(n+1)) :=
    (continuous_const.mul ((Real.continuous_sin.comp hA).pow (n+1))).measurable
  have hProj : Continuous (fun y:E (n+2)=>y-⟪y,p⟫_ℝ • p) :=
    continuous_id.sub ((continuous_id.inner (𝕜:=ℝ) (continuous_const (y:=p))).smul continuous_const)
  unfold localGreenGradientFormula
  exact (hT.div hDen).smul hProj.measurable

theorem localGreenLeading_measurable (p : E (n+2)) : Measurable (localGreenLeading n p) := by
  unfold localGreenLeading
  exact ((measurable_const.mul ((measurable_const.dist measurable_id).pow_const _)).inv).smul
    (measurable_id.sub measurable_const)

theorem localGreenLeading_eq_chordPower (p y : E (n+2)) :
    localGreenLeading n p y = (sphericalRadialAreaRatio (E (n+2)) n)⁻¹ •
      ((dist y p)^(-(n:ℝ)-1) • (y-p)) := by
  unfold localGreenLeading
  rw [dist_comm p y,show -(n:ℝ)-1=-((n+1:ℕ):ℝ) by push_cast;ring,
    Real.rpow_neg dist_nonneg,Real.rpow_natCast,smul_smul,mul_inv_rev,mul_comm]

theorem localGreenLeading_norm (p y : E (n+2)) (hr : 0<dist y p) :
    ‖localGreenLeading n p y‖=(sphericalRadialAreaRatio (E (n+2)) n)⁻¹*(dist y p)^(-(n:ℝ)) := by
  have hω : 0<sphericalRadialAreaRatio (E (n+2)) n:=sphericalRadialAreaRatio_pos _
  rw [localGreenLeading_eq_chordPower,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hω.le),
    abs_of_nonneg (Real.rpow_nonneg dist_nonneg _),←dist_eq_norm]
  congr 1
  calc
    _ = (dist y p)^(-(n:ℝ)-1)*(dist y p)^(1:ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [←Real.rpow_add hr]; congr 1; ring

/-- True sharp-annulus gradient of a log-Lipschitz bounded charge on the
minimal hypersurface, using the actual Green derivative and actual
radial cancellation. The bound is independent of the inner radius and
the total surface mass. -/
theorem localGreenGradient_charge_annulus (hn : 2≤n) :
    ∃ C : ℝ,0<C ∧ ∀ {M : Set (E (n+2))} (hM : Hypersurface M)
      (p : E (n+2)) (hp : ‖p‖=1) (c : ℝ≥0∞) (hc : c≠⊤)
      {K R e b B b₀ : ℝ},0≤K→0<R→R≤1→0<e→e<b→b≤R/2→0≤B→|b₀|≤B →
      (∀s:ℝ,0<s→s≤R→(c•surfaceMeasure M).real (closedBall p s)≤K*s^n) →
      ∀ charge : E (n+2)→ℝ,Measurable charge →
      (∀ y∈localCancellationAnnulus p e b∩M, |charge y|≤B ∧
        |charge y-b₀|≤B*(dist y p/R)*(1+Real.log (R/dist y p))) →
      ‖∫ y in localCancellationAnnulus p e b,charge y • localGreenGradient n p y∂(c•surfaceMeasure M)‖≤C*K*B := by
  obtain ⟨C₀,hC₀,hCancel⟩:=local_radial_cancellation hn
  let ω:=sphericalRadialAreaRatio (E (n+2)) n
  let Cg:=localGreenRemainderConst (E (n+2)) n
  let q:ℝ:=(1/2:ℝ)^(1/2:ℝ)
  have hω : 0<ω:=sphericalRadialAreaRatio_pos n
  have hCg : 0<Cg:=localGreenRemainderConst_pos n
  have hq : 0<1-q:=sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
  let C:=ω⁻¹*C₀+2*ω⁻¹*2^n/(1-q)+Cg*2^n
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro M hM p hp c hc K R e b B b₀ hK hR hR1 he heb hb hB hb₀ hGrowth charge hm hCharge
  let η:=c•surfaceMeasure M
  let S:=localCancellationAnnulus p e b
  let ν:=η.restrict S
  letI : IsFiniteMeasure η:=localCancellation_finite_measure hM hc
  have hS : MeasurableSet S:=measurable_localCancellationAnnulus p e b
  have hSub (y : E (n+2)) (hy : y∈S) : 0<dist y p ∧ dist y p<R:=by
    exact ⟨he.trans hy.1,hy.2.trans_le (hb.trans (by linarith))⟩
  have hGr (s : ℝ) (hs : 0<s) (hsR : s≤2*(R/2)) :
      η (ball p s)≤ENNReal.ofReal (K*s^n) := by
    rw [←ENNReal.ofReal_toReal (measure_ne_top η (ball p s))]
    exact ENNReal.ofReal_le_ofReal ((measureReal_mono ball_subset_closedBall).trans
      (hGrowth s hs (by linarith)))
  have hOn : ∀ᵐ y∂ν, y∈S ∧ y∈M ∧ ‖y‖=1:=by
    have hAE : ∀ᵐ y∂surfaceMeasure M,y∈M:=ae_restrict_mem hM.1.measurableSet
    filter_upwards [ae_restrict_mem (μ:=η) hS,ae_restrict_of_ae
      (Measure.ae_smul_measure hAE c)] with y hY hMy
    exact ⟨hY,hMy,hM.2.2.1 y hMy⟩
  have hGFormula : localGreenGradient n p=ᵐ[ν] localGreenGradientFormula n p := by
    filter_upwards [hOn] with y hY
    have hρ:=hSub y hY.1
    rw [localGreenGradient_exact n hp hY.2.2 (by rw [dist_comm]; exact hρ.1) (by rw [dist_comm];linarith[hρ.2]),
      localGreenGradientFormula]
  have hGm : AEStronglyMeasurable (localGreenGradient n p) ν :=
    (localGreenGradientFormula_measurable p).aestronglyMeasurable.congr hGFormula.symm
  have hLm : Measurable (localGreenLeading n p):=localGreenLeading_measurable p
  let F y := (charge y-b₀) • localGreenLeading n p y
  let G y := charge y • (localGreenGradient n p y-localGreenLeading n p y)
  have hFm : AEStronglyMeasurable F ν:=((hm.sub measurable_const).smul hLm).aestronglyMeasurable
  have hGm' : AEStronglyMeasurable G ν:=hm.aestronglyMeasurable.smul (hGm.sub hLm.aestronglyMeasurable)
  have hF : ∀ᵐ y∂ν,‖F y‖≤(2*B*ω⁻¹/R^(1/2:ℝ))*(dist y p)^(-((n:ℝ)-1/2)) := by
    filter_upwards [hOn] with y hY
    have hρ:=hSub y hY.1
    have hMod:=hCharge y ⟨hY.1,hY.2.1⟩
    have hMod' : |charge y-b₀|≤B*(2*(dist y p)^(1/2:ℝ)/R^(1/2:ℝ)) := by
      refine hMod.2.trans ?_
      rw [mul_assoc B]
      exact mul_le_mul_of_nonneg_left (localGreen_log_modulus_scaled hρ.1 hR hρ.2.le) hB
    unfold F
    rw [norm_smul,Real.norm_eq_abs,localGreenLeading_norm p y hρ.1]
    calc
      _≤(B*(2*(dist y p)^(1/2:ℝ)/R^(1/2:ℝ)))*(ω⁻¹*(dist y p)^(-(n:ℝ))) :=
        mul_le_mul_of_nonneg_right hMod' (by positivity)
      _=(2*B*ω⁻¹/R^(1/2:ℝ))*((dist y p)^(1/2:ℝ)*(dist y p)^(-(n:ℝ))) := by ring
      _=_ := by rw [←Real.rpow_add hρ.1]; congr 2; ring
  have hG : ∀ᵐ y∂ν,‖G y‖≤(B*Cg)*(dist y p)^(-((n:ℝ)-1)) := by
    filter_upwards [hOn] with y hY
    have hρ:=hSub y hY.1
    have hRem:=localGreenGradient_remainder n (by omega : 1≤n)
      (EuclideanSpace.basisFun (Fin (n+2)) ℝ) hp hY.2.2 (by rw [dist_comm]; exact hρ.1)
      (by rw [dist_comm];linarith[hρ.2])
    rw [dist_comm p y] at hRem
    unfold G
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _≤B*(Cg/(dist y p)^(n-1)) :=
        mul_le_mul (hCharge y ⟨hY.1,hY.2.1⟩).1 hRem (norm_nonneg _) hB
      _=_ := by
        rw [Real.rpow_neg dist_nonneg,show (n:ℝ)-1=((n-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega : 1≤n)]; norm_num,Real.rpow_natCast]
        ring
  have hF' := localGreen_integrable_power_bound η n
    (a:=(n:ℝ)-1/2) (R:=R/2) (K:=K) (C:=2*B*ω⁻¹/R^(1/2:ℝ))
    (by have := (show (2:ℝ)≤n by exact_mod_cast hn); linarith) (by linarith) (by positivity) hK
    (by positivity) p hGr hS (fun y hy=>⟨(hSub y hy).1,by linarith [(hSub y hy).2]⟩)
    hFm hF
  have hG' := localGreen_integrable_power_bound η n
    (a:=(n:ℝ)-1) (R:=R/2) (K:=K) (C:=B*Cg)
    (by have := (show (2:ℝ)≤n by exact_mod_cast hn); linarith) (by linarith) (by positivity) hK
    (by positivity) p hGr hS (fun y hy=>⟨(hSub y hy).1,by linarith [(hSub y hy).2]⟩)
    hGm' hG
  have hLead : Integrable (localGreenLeading n p) ν := by
    apply Integrable.of_bound hLm.aestronglyMeasurable (ω⁻¹*e^(-(n:ℝ)))
    filter_upwards [hOn] with y hY
    rw [localGreenLeading_norm p y (hSub y hY.1).1]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos he hY.1.1.le (neg_nonpos.mpr (Nat.cast_nonneg _))) (inv_nonneg.mpr hω.le)
  have hSplit (y : E (n+2)) : charge y • localGreenGradient n p y =
      b₀ • localGreenLeading n p y+F y+G y := by
    dsimp [F,G]
    module
  have hEq : (∫ y in S,charge y • localGreenGradient n p y∂η)=
      b₀ • (∫ y in S,localGreenLeading n p y∂η)+(∫ y in S,F y∂η)+(∫ y in S,G y∂η) := by
    change (∫ y,charge y • localGreenGradient n p y∂ν)=_
    simp_rw [hSplit]
    have hBL : Integrable (fun y=>b₀ • localGreenLeading n p y) ν:=Integrable.smul b₀ hLead
    have hSum : Integrable (fun y=>b₀ • localGreenLeading n p y+F y) ν:=hBL.add hF'.1
    rw [integral_add hSum hG'.1,integral_add hBL hF'.1,integral_smul]
  have hLeadInt : ‖∫ y in S,localGreenLeading n p y∂η‖≤ω⁻¹*C₀*K := by
    simp_rw [localGreenLeading_eq_chordPower]
    rw [integral_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hω.le)]
    exact (mul_le_mul_of_nonneg_left (hCancel hM p hp c hc hK hR hR1 he heb
      (hb.trans (by linarith)) hGrowth) (inv_nonneg.mpr hω.le)).trans_eq (by ring)
  have hFb : ‖∫ y in S,F y∂η‖≤2*ω⁻¹*2^n/(1-q)*K*B := by
    apply hF'.2.trans
    rw [show (n:ℝ)-((n:ℝ)-1/2)=1/2 by ring]
    have hRpow : 0<R^(1/2:ℝ) := Real.rpow_pos_of_pos hR _
    have hRp : (R/2)^(1/2:ℝ)≤R^(1/2:ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRp (show 0≤K*2^n by positivity)) hq.le)
      (show 0≤2*B*ω⁻¹/R^(1/2:ℝ) by positivity)
    dsimp [q] at hq
    change _≤_
    refine h.trans_eq ?_
    field_simp [hRpow.ne'] <;> ring
  have hGb : ‖∫ y in S,G y∂η‖≤Cg*2^n*K*B := by
    apply hG'.2.trans
    rw [show (n:ℝ)-((n:ℝ)-1)=1 by ring,Real.rpow_one,Real.rpow_one]
    have h := mul_le_mul_of_nonneg_left hR1 (show 0≤B*Cg*(K*2^n) by positivity)
    convert h using 1 <;> ring
  change ‖∫ y in S,charge y • localGreenGradient n p y∂η‖≤_
  rw [hEq]
  calc
    _ ≤ ‖b₀ • (∫ y in S,localGreenLeading n p y∂η)‖+‖∫ y in S,F y∂η‖+‖∫ y in S,G y∂η‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _≤B*(ω⁻¹*C₀*K)+(2*ω⁻¹*2^n/(1-q)*K*B)+(Cg*2^n*K*B) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add (add_le_add (mul_le_mul hb₀ hLeadInt (norm_nonneg _) hB) hFb) hGb
    _=_ := by dsimp [C];ring

end YauGap.Sampling
