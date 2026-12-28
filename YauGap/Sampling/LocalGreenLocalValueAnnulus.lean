module

public import YauGap.Sampling.LocalGreenLocalValueIntegral

/-! # Genuine conformal primary gradient on the actual surface annulus -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

namespace YauGap.Sampling

open YauGap.Geometry

variable {n : ℕ}

theorem localChordGradient_charge_annulus (hn : 2≤n) :
    ∃ C : ℝ,0<C ∧ ∀ {M : Set (E (n+2))} (hM : Hypersurface M)
      (p : E (n+2)) (hp : ‖p‖=1) (c : ℝ≥0∞) (hc : c≠⊤)
      {K R e b B b₀ : ℝ},0≤K→0<R→R≤1→0<e→e<b→b≤R/2→0≤B→|b₀|≤B →
      (∀s:ℝ,0<s→s≤R→(c•surfaceMeasure M).real (closedBall p s)≤K*s^n) →
      ∀ charge : E (n+2)→ℝ,Measurable charge →
      (∀ y∈localCancellationAnnulus p e b∩M, |charge y|≤B ∧
        |charge y-b₀|≤B*(dist y p/R)*(1+Real.log (R/dist y p))) →
      ‖∫ y in localCancellationAnnulus p e b,charge y • localChordTangentGradient n p y∂(c•surfaceMeasure M)‖≤C*K*B := by
  obtain ⟨C₀,hC₀,hCancel⟩:=local_radial_cancellation hn
  let L:=(n:ℝ)-1
  let Cg:=L/2
  let q:ℝ:=(1/2:ℝ)^(1/2:ℝ)
  have hL : 0<L:=by dsimp [L]; exact sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  have hCg : 0<Cg:=by dsimp [Cg];positivity
  have hq : 0<1-q:=sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num))
  let C:=L*C₀+2*L*2^n/(1-q)+Cg*2^n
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
  have hGm : AEStronglyMeasurable (localChordTangentGradient n p) ν :=
    (localChordTangentGradient_measurable p).aestronglyMeasurable
  have hLm : Measurable (localChordAmbientGradient n p):=localChordAmbientGradient_measurable p
  let F y := (charge y-b₀) • localChordAmbientGradient n p y
  let G y := charge y • (localChordTangentGradient n p y-localChordAmbientGradient n p y)
  have hFm : AEStronglyMeasurable F ν:=((hm.sub measurable_const).smul hLm).aestronglyMeasurable
  have hGm' : AEStronglyMeasurable G ν:=hm.aestronglyMeasurable.smul (hGm.sub hLm.aestronglyMeasurable)
  have hF : ∀ᵐ y∂ν,‖F y‖≤(2*B*L/R^(1/2:ℝ))*(dist y p)^(-((n:ℝ)-1/2)) := by
    filter_upwards [hOn] with y hY
    have hρ:=hSub y hY.1
    have hMod:=hCharge y ⟨hY.1,hY.2.1⟩
    have hMod' : |charge y-b₀|≤B*(2*(dist y p)^(1/2:ℝ)/R^(1/2:ℝ)) := by
      refine hMod.2.trans ?_
      rw [mul_assoc B]
      exact mul_le_mul_of_nonneg_left (localGreen_log_modulus_scaled hρ.1 hR hρ.2.le) hB
    unfold F
    rw [norm_smul,Real.norm_eq_abs,localChordAmbientGradient_norm n (by omega) (by rw [dist_comm];exact hρ.1),dist_comm p y]
    change |charge y-b₀| *(L*dist y p^(-(n:ℝ)))≤_
    calc
      _≤(B*(2*(dist y p)^(1/2:ℝ)/R^(1/2:ℝ)))*(L*(dist y p)^(-(n:ℝ))) :=
        mul_le_mul_of_nonneg_right hMod' (by positivity)
      _=(2*B*L/R^(1/2:ℝ))*((dist y p)^(1/2:ℝ)*(dist y p)^(-(n:ℝ))) := by ring
      _=_ := by rw [←Real.rpow_add hρ.1]; congr 2; ring
  have hG : ∀ᵐ y∂ν,‖G y‖≤(B*Cg)*(dist y p)^(-((n:ℝ)-1)) := by
    filter_upwards [hOn] with y hY
    have hρ:=hSub y hY.1
    have hRem:=localChordTangent_remainder n (by omega : 1≤n)
      hp hY.2.2 (by rw [dist_comm];exact hρ.1)
    rw [dist_comm p y] at hRem
    unfold G
    rw [norm_smul,Real.norm_eq_abs,hRem]
    exact (mul_le_mul_of_nonneg_right (hCharge y ⟨hY.1,hY.2.1⟩).1 (by positivity)).trans_eq (by dsimp [Cg,L];ring)
  have hF' := localGreen_integrable_power_bound η n
    (a:=(n:ℝ)-1/2) (R:=R/2) (K:=K) (C:=2*B*L/R^(1/2:ℝ))
    (by have := (show (2:ℝ)≤n by exact_mod_cast hn); linarith) (by linarith) (by positivity) hK
    (by positivity) p hGr hS (fun y hy=>⟨(hSub y hy).1,by linarith [(hSub y hy).2]⟩)
    hFm hF
  have hG' := localGreen_integrable_power_bound η n
    (a:=(n:ℝ)-1) (R:=R/2) (K:=K) (C:=B*Cg)
    (by have := (show (2:ℝ)≤n by exact_mod_cast hn); linarith) (by linarith) (by positivity) hK
    (by positivity) p hGr hS (fun y hy=>⟨(hSub y hy).1,by linarith [(hSub y hy).2]⟩)
    hGm' hG
  have hLead : Integrable (localChordAmbientGradient n p) ν := by
    apply Integrable.of_bound hLm.aestronglyMeasurable (L*e^(-(n:ℝ)))
    filter_upwards [hOn] with y hY
    rw [localChordAmbientGradient_norm n (by omega) (by rw [dist_comm];exact (hSub y hY.1).1),dist_comm p y]
    change L*dist y p^(-(n:ℝ))≤_
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos he hY.1.1.le (neg_nonpos.mpr (Nat.cast_nonneg _))) hL.le
  have hSplit (y : E (n+2)) : charge y • localChordTangentGradient n p y =
      b₀ • localChordAmbientGradient n p y+F y+G y := by
    dsimp [F,G]
    module
  have hEq : (∫ y in S,charge y • localChordTangentGradient n p y∂η)=
      b₀ • (∫ y in S,localChordAmbientGradient n p y∂η)+(∫ y in S,F y∂η)+(∫ y in S,G y∂η) := by
    change (∫ y,charge y • localChordTangentGradient n p y∂ν)=_
    simp_rw [hSplit]
    have hBL : Integrable (fun y=>b₀ • localChordAmbientGradient n p y) ν:=Integrable.smul b₀ hLead
    have hSum : Integrable (fun y=>b₀ • localChordAmbientGradient n p y+F y) ν:=hBL.add hF'.1
    rw [integral_add hSum hG'.1,integral_add hBL hF'.1,integral_smul]
  have hLeadInt : ‖∫ y in S,localChordAmbientGradient n p y∂η‖≤L*C₀*K := by
    have heLead (y:E (n+2)) : localChordAmbientGradient n p y = L • ((dist y p)^(-(n:ℝ)-1) • (y-p)) := by
      rw [localChordAmbientGradient,dist_comm p y,smul_smul]
    simp_rw [heLead]
    rw [integral_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hL.le]
    exact (mul_le_mul_of_nonneg_left (hCancel hM p hp c hc hK hR hR1 he heb
      (hb.trans (by linarith)) hGrowth) hL.le).trans_eq (by ring)
  have hFb : ‖∫ y in S,F y∂η‖≤2*L*2^n/(1-q)*K*B := by
    apply hF'.2.trans
    rw [show (n:ℝ)-((n:ℝ)-1/2)=1/2 by ring]
    have hRpow : 0<R^(1/2:ℝ) := Real.rpow_pos_of_pos hR _
    have hRp : (R/2)^(1/2:ℝ)≤R^(1/2:ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hRp (show 0≤K*2^n by positivity)) hq.le)
      (show 0≤2*B*L/R^(1/2:ℝ) by positivity)
    dsimp [q] at hq
    change _≤_
    refine h.trans_eq ?_
    field_simp [hRpow.ne'] <;> ring
  have hGb : ‖∫ y in S,G y∂η‖≤Cg*2^n*K*B := by
    apply hG'.2.trans
    rw [show (n:ℝ)-((n:ℝ)-1)=1 by ring,Real.rpow_one,Real.rpow_one]
    have h := mul_le_mul_of_nonneg_left hR1 (show 0≤B*Cg*(K*2^n) by positivity)
    convert h using 1 <;> ring
  change ‖∫ y in S,charge y • localChordTangentGradient n p y∂η‖≤_
  rw [hEq]
  calc
    _ ≤ ‖b₀ • (∫ y in S,localChordAmbientGradient n p y∂η)‖+‖∫ y in S,F y∂η‖+‖∫ y in S,G y∂η‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _≤B*(L*C₀*K)+(2*L*2^n/(1-q)*K*B)+(Cg*2^n*K*B) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add (add_le_add (mul_le_mul hb₀ hLeadInt (norm_nonneg _) hB) hFb) hGb
    _=_ := by dsimp [C];ring

end YauGap.Sampling
