module

public import YauGap.Limit.SupportedTraceJet

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Regularity Extension

/-- Transfer the actual coordinate jet convergence to a rectangular
Euclidean box and recover the zero boundary trace at its lower face. -/
theorem coordinate_box_trace_zero {d:ℕ}{a b:Fin (d+1)→ℝ}{i:Fin (d+1)}
    (hab:a≤b)(hr:0<b i-a i)
    (s:ℕ→E (d+1)→ℝ)(F:E (d+1)→ℝ)
    (hs:∀j z,z∈WithLp.toLp 2 '' Icc a b→ContDiffAt ℝ ∞ (s j) z)
    (hF:ContDiff ℝ ∞ F)
    (hFace:∀j y,y∈Icc (a∘i.succAbove) (b∘i.succAbove)→
      s j (WithLp.toLp 2 (i.insertNth (a i) y))=0)
    (hVal:Tendsto (fun j=>∫ z in WithLp.toLp 2 '' Icc a b,(s j z-F z)^2) atTop (𝓝 0))
    {D:ℝ}(hD:0≤D)
    (hGrad:∀ᶠ j in atTop,(∫ z in WithLp.toLp 2 '' Icc a b,‖gradient (s j) z‖^2)≤D)
    {y:Fin d→ℝ}(hy:∀k,a (i.succAbove k)<y k ∧ y k<b (i.succAbove k)):
    F (WithLp.toLp 2 (i.insertNth (a i) y))=0:=by
  let ψ:=(EuclideanSpace.equiv (Fin (d+1)) ℝ).symm
  let K:=ψ '' Icc a b
  let ss:=fun j=>s j ∘ ψ
  let G:=F ∘ ψ
  have hMap (f:E (d+1)→ℝ):
      (∫x in K,f x)=∫z in Icc a b,f (ψ z):=
    (PiLp.volume_preserving_toLp (Fin (d+1))).setIntegral_image_emb
      ψ.toHomeomorph.measurableEmbedding _ _
  have hVal':Tendsto (fun j=>∫ z in Icc a b,(ss j z-G z)^2) atTop (𝓝 0):=
    hVal.congr fun j=>hMap _
  have hK:IsCompact K:=isCompact_Icc.image ψ.continuous
  have hFInt:IntegrableOn (fun x=>‖gradient F x‖^2) K:=
    (((InnerProductSpace.toDual ℝ (E (d+1))).symm.continuous.comp
      (hF.continuous_fderiv (by simp))).norm.pow 2).continuousOn.integrableOn_compact hK
  let D':=2*D+2*∫x in K,‖gradient F x‖^2
  have hD':0≤D':=add_nonneg (by positivity) (mul_nonneg (by norm_num)
    (setIntegral_nonneg hK.measurableSet (fun _ _=>sq_nonneg _)))
  have hGrad':∀ᶠ j in atTop,(∫ z in Icc a b,(fderiv ℝ (fun x=>ss j x-G x) z (Pi.single i 1))^2)≤D':=by
    filter_upwards[hGrad] with j hj
    have hSs x (hx:x∈K):ContDiffAt ℝ ∞ (s j) x:=hs j x hx
    have hSInt:IntegrableOn (fun x=>‖gradient (s j) x‖^2) K:=
      (show ContinuousOn (fun x=>‖gradient (s j) x‖^2) K from fun x hx=>
        (((InnerProductSpace.toDual ℝ (E (d+1))).symm.continuous.continuousAt.comp
        ((hSs x hx).fderiv_right (m:=1) (by simp)).continuousAt).norm.pow 2).continuousWithinAt).integrableOn_compact hK
    have hPt (z:Fin (d+1)→ℝ)(hz:z∈Icc a b):
        (fderiv ℝ (fun x=>ss j x-G x) z (Pi.single i 1))^2≤
        2*‖gradient (s j) (ψ z)‖^2+2*‖gradient F (ψ z)‖^2:=by
      have hS:ContDiffAt ℝ ∞ (s j) (ψ z):=hSs _ ⟨z,hz,rfl⟩
      have hDiff: DifferentiableAt ℝ (s j-F) (ψ z):=
        (hS.differentiableAt (by simp)).sub ((hF.differentiable (by simp)) _)
      have hEq:fderiv ℝ (fun x=>ss j x-G x) z (Pi.single i 1)=
          fderiv ℝ (s j-F) (ψ z) (coordinateVector i):=by
        change fderiv ℝ ((s j-F)∘ψ) z (Pi.single i 1)=_
        rw[fderiv_comp z hDiff ψ.differentiableAt,ContinuousLinearMap.comp_apply,ψ.hasFDerivAt.fderiv]
        congr 1
        rw[coordinateVector,EuclideanSpace.basisFun_apply]
        rfl
      rw[hEq,←inner_gradient_left]
      have hGradEq:gradient (s j-F) (ψ z)=gradient (s j) (ψ z)-gradient F (ψ z):=by
        unfold gradient
        rw[fderiv_sub (hS.differentiableAt (by simp)) ((hF.differentiable (by simp)) _),map_sub]
      rw[hGradEq,inner_sub_left]
      have hNi:‖coordinateVector (n:=d+1) i‖=1:=by
        unfold coordinateVector
        exact (EuclideanSpace.basisFun _ _).norm_eq_one i
      have hA:=abs_real_inner_le_norm (gradient (s j) (ψ z)) (coordinateVector i)
      have hB:=abs_real_inner_le_norm (gradient F (ψ z)) (coordinateVector i)
      rw[hNi,mul_one] at hA hB
      have ha:=pow_le_pow_left₀ (abs_nonneg _) hA 2
      have hb:=pow_le_pow_left₀ (abs_nonneg _) hB 2
      rw[sq_abs] at ha hb
      nlinarith [sq_nonneg (⟪gradient (s j) (ψ z),coordinateVector i⟫_ℝ+
        ⟪gradient F (ψ z),coordinateVector i⟫_ℝ)]
    have hI:IntegrableOn (fun z=>(fderiv ℝ (fun x=>ss j x-G x) z (Pi.single i 1))^2) (Icc a b):=by
      apply ContinuousOn.integrableOn_Icc
      intro z hz
      have hcd:ContDiffAt ℝ ∞ (fun x=>ss j x-G x) z:=
        ((hSs _ ⟨z,hz,rfl⟩).comp z ψ.contDiff.contDiffAt).sub (hF.contDiffAt.comp z ψ.contDiff.contDiffAt)
      exact (((hcd.fderiv_right (m:=1) (by simp)).continuousAt.clm_apply continuousAt_const).pow 2).continuousWithinAt
    have hIR:IntegrableOn (fun z=>2*‖gradient (s j) (ψ z)‖^2+2*‖gradient F (ψ z)‖^2) (Icc a b):=by
      apply ContinuousOn.integrableOn_Icc
      intro z hz
      have hS:=((InnerProductSpace.toDual ℝ (E (d+1))).symm.continuous.continuousAt.comp
        ((hSs _ ⟨z,hz,rfl⟩).fderiv_right (m:=1) (by simp)).continuousAt).comp ψ.continuous.continuousAt
      have hF':ContinuousAt (fun v:Fin (d+1)→ℝ=>gradient F (ψ v)) z:=(((InnerProductSpace.toDual ℝ (E (d+1))).symm.continuous.comp
        (hF.continuous_fderiv (by simp))).comp ψ.continuous).continuousAt
      exact ((continuousAt_const.mul (hS.norm.pow 2)).add (continuousAt_const.mul (hF'.norm.pow 2))).continuousWithinAt
    refine (setIntegral_mono_on hI hIR measurableSet_Icc hPt).trans ?_
    have hEq:=hMap (fun x=>2*‖gradient (s j) x‖^2+2*‖gradient F x‖^2)
    rw[←hEq,integral_add (hSInt.const_mul _) (hFInt.const_mul _),integral_const_mul,integral_const_mul]
    dsimp[D']
    exact add_le_add (mul_le_mul_of_nonneg_left hj (by norm_num)) le_rfl
  have hTrace:=lowerFace_trace_of_value_limit hab hr ss G
    (fun j z hz=>(((hs j _ ⟨z,hz,rfl⟩).comp z ψ.contDiff.contDiffAt)).of_le (by simp))
    (fun z _=>(hF.contDiffAt.comp z ψ.contDiff.contDiffAt).of_le (by simp))
    hFace hVal' hD' hGrad'
  let F₀: (Fin d→ℝ)→ℝ:=fun v=>G (i.insertNth (a i) v)
  have hF₀:Continuous F₀:=by
    apply (hF.continuous.comp ψ.continuous).comp
    exact continuous_pi fun k=>(by
      by_cases hk:k=i
      · subst k;simpa using (continuous_const (y:=a i))
      · obtain ⟨l,rfl⟩:=Fin.exists_succAbove_eq hk
        simpa using (continuous_apply l))
  have hFV:IntegrableOn (fun v=>F₀ v^2) (Icc (a∘i.succAbove) (b∘i.succAbove)):=
    (hF₀.pow 2).continuousOn.integrableOn_Icc
  have hAE:∀ᵐ v∂volume.restrict (Icc (a∘i.succAbove) (b∘i.succAbove)),F₀ v^2=0:=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _=>sq_nonneg _) hFV).mp hTrace
  by_contra hn
  have hn':F₀ y^2>0:=sq_pos_of_ne_zero hn
  let O:= (Set.pi univ fun k=>Ioo (a (i.succAbove k)) (b (i.succAbove k)))∩{x|0<F₀ x^2}
  have hO:IsOpen O:=(isOpen_set_pi finite_univ (fun _ _=>isOpen_Ioo)).inter
    (isOpen_lt continuous_const (hF₀.pow 2))
  have hyO:y∈O:=⟨fun k _=>hy k,hn'⟩
  have hSub:O⊆Icc (a∘i.succAbove) (b∘i.succAbove):=fun v hv=>
    ⟨fun k=>(hv.1 k (mem_univ _)).1.le,fun k=>(hv.1 k (mem_univ _)).2.le⟩
  have hZ:volume O=0:=by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards[(ae_restrict_iff' measurableSet_Icc).mp hAE] with v hv hm
    exact (ne_of_gt hm.2) (hv (hSub hm))
  exact (ne_of_gt (hO.measure_pos volume ⟨y,hyO⟩)) hZ

end YauGap.Limit
