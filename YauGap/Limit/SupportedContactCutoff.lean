module

public import YauGap.Limit.SupportedGradientBand

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Regularity Extension Resolvent Normalization

variable {n:ℕ}{M O:Set (E (n+2))}

/-- The paper's cutoff g₀(v), realized as an actual smooth ambient
extension of the continuous zero-extension solution v. Its intrinsic
energy is controlled by the genuinely computed positive-band energy. -/
theorem exists_supported_contact_cutoff:
    ∃D:ℝ,0≤D∧∀{n:ℕ}{M O:Set (E (n+2))}(hM:Hypersurface M)(hO:IsOpen O)
      (p:supportedGraph hM O){F v:E (n+2)→ℝ}(hF:ContDiff ℝ ∞ F)
      (hv:ContinuousOn v M)(hIn:∀x∈O,v x=F x)(hOut:∀x∉O,v x=0)
      (hRange:∀x∈M,v x∈Icc (0:ℝ) 1)
      (hRep:p.val.fst=ᵐ[(surfaceMeasure M).restrict O] F),
    ∃(g:E (n+2)→ℝ)(hg:ContDiff ℝ ∞ g),
      (∀x∈M,g x=1-Real.smoothTransition (4*(v x-1/2))) ∧
      (∀x∈M,g x∈Icc (0:ℝ) 1) ∧
      (∀x∈M,v x≤1/2→g x=1) ∧
      (∀x∈M,3/4≤v x→g x=0) ∧
      ‖surfaceGradientL2 hM g (hg.of_le (by simp))‖^2≤D*‖p.val.snd‖^2:=by
  obtain ⟨C,hC,hCd⟩:=smoothTransition_global_derivative
  let D:=(4*C)^2
  refine ⟨D,sq_nonneg _,?_⟩
  intro n M O hM hO p F v hF hv hIn hOut hRange hRep
  let K:=M∩{x|1/4≤v x}
  have hK:IsCompact K:=hM.1.of_isClosed_subset
    (hv.preimage_isClosed_of_isClosed hM.1.isClosed isClosed_Ici) inter_subset_left
  have hKO:K⊆O:=by
    intro x hx
    by_contra hn
    have h:(1/4:ℝ)≤v x:=hx.2
    rw[hOut x hn] at h
    norm_num at h
  obtain ⟨χ,hχ,hχ1,hχO⟩:=Extension.smooth_cutoff hK hO hKO
  let ψ:ℝ→ℝ:=fun y=>Real.smoothTransition (4*(y-1/2))
  have hψ:ContDiff ℝ ∞ ψ:=Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))
  let g:=fun x=>1-χ x*ψ (F x)
  have hg:ContDiff ℝ ∞ g:=contDiff_const.sub (hχ.mul (hψ.comp hF))
  have hG (x:E (n+2))(hx:x∈M):g x=1-ψ (v x):=by
    by_cases ho:x∈O
    · by_cases hk:x∈K
      · dsimp[g]
        rw[hχ1 x hk,one_mul,hIn x ho]
      · have h1:v x<1/4:=lt_of_not_ge (fun h=>hk ⟨hx,h⟩)
        have he:ψ (v x)=0:=Real.smoothTransition.zero_of_nonpos (by linarith)
        simp[g,←hIn x ho,he]
    · have hχ0:χ x=0:=image_eq_zero_of_notMem_tsupport (fun h=>ho (hχO h))
      have hv0:=hOut x ho
      have he:ψ 0=0:=Real.smoothTransition.zero_of_nonpos (by norm_num)
      simp[g,hχ0,hv0,he]
  have hGpsi:∀x∈M∩O,g x=(fun y=>1-ψ y) (F x):=fun x hx=>by
    rw[hG x hx.1,hIn x hx.2]
  have hDer (y:ℝ):deriv ψ y=deriv Real.smoothTransition (4*(y-1/2))*4:=by
    have h1:HasDerivAt (fun z:ℝ=>4*(z-1/2)) 4 y:=by
      have h0:HasDerivAt (fun t:ℝ=>t-(1/2:ℝ)) 1 y:=(hasDerivAt_id y).sub_const _
      simpa only[mul_one] using h0.const_mul (4:ℝ)
    exact (( (show ContDiff ℝ ∞ Real.smoothTransition from Real.smoothTransition.contDiff).differentiable
      (by simp) _).hasDerivAt.comp y h1).deriv
  have hDiff (x:E (n+2))(hx:x∈M∩O):
      surfaceGradient M g x=-(deriv ψ (F x)) • surfaceGradient M F x:=by
    have hZ:ContDiff ℝ ∞ (fun y:ℝ=>1-ψ y):=contDiff_const.sub hψ
    have hD:HasDerivAt (fun y:ℝ=>1-ψ y) (-(deriv ψ (F x))) (F x):=by
      have H:HasDerivAt ((fun _ : ℝ=>(1:ℝ))-ψ) (0-deriv ψ (F x)) (F x):=
        (hasDerivAt_const (F x) (1:ℝ)).sub ((hψ.differentiable (by simp) _).hasDerivAt)
      rw[zero_sub] at H
      exact H
    rw[surfaceGradient_congr_on_open hM hO (hg.differentiable (by simp))
      ((hZ.comp hF).differentiable (by simp)) hGpsi hx,
      surfaceGradient_scalar_comp (hF.differentiable (by simp) x) hD]
  have hDerZero (x:E (n+2))(hx:x∉O):surfaceGradient M g x=0:=by
    have hEq:g=ᶠ[𝓝 x] (fun _=>1):=by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun h=>hx (hχO h))] with y hy
      simp[g,hy]
    unfold surfaceGradient
    rw[hEq.gradient_eq]
    have h:gradient (fun _ : E (n+2)=> (1:ℝ)) x=0:=gradient_const x 1
    rw[h,map_zero]
  have hEnergy:=supported_positive_band_energy hM hO p hF hv hIn hOut hRange hRep
    (show (0:ℝ)<1/2 by norm_num) (show (1/2:ℝ)≤1 by norm_num)
  have hE:‖surfaceGradientL2 hM g (hg.of_le (by simp))‖^2≤D*‖p.val.snd‖^2:=by
    let S:=O∩{x|F x∈Icc (1/2:ℝ) 1}
    have hS:MeasurableSet S:=hO.measurableSet.inter (isClosed_Icc.measurableSet.preimage hF.continuous.measurable)
    rw[surfaceGradientL2_norm_sq,dirichletEnergy]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hEnergy (sq_nonneg _))
    rw[←integral_const_mul,←integral_indicator hS]
    apply integral_mono_ae (integrable_surfaceGradient_sq hM (hg.of_le (by simp)))
      (((integrable_surfaceGradient_sq hM (hF.of_le (by simp))).const_mul D).indicator hS)
    filter_upwards[ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet] with x hx
    by_cases hs:x∈S
    · rw[hDiff x ⟨hx,hs.1⟩,indicator_of_mem hs,norm_smul,Real.norm_eq_abs,abs_neg,hDer,abs_mul,
        abs_of_nonneg (by norm_num:(0:ℝ)≤4),mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right (hCd _) (by norm_num:(0:ℝ)≤4)).trans_eq (mul_comm _ _)) _
    · rw[indicator_of_notMem hs]
      by_cases ho:x∈O
      · have hF1:F x≤1:=(hIn x ho) ▸ (hRange x hx).2
        have hF0:F x<1/2:=lt_of_not_ge (fun h=>hs ⟨ho,⟨h,hF1⟩⟩)
        have hZ:deriv ψ (F x)=0:=by
          have he:ψ=ᶠ[𝓝 (F x)] (fun _=>0):=
            (gt_mem_nhds hF0).mono (fun y hy=>Real.smoothTransition.zero_of_nonpos (by linarith))
          rw[he.deriv_eq,deriv_const]
        rw[hDiff x ⟨hx,ho⟩,hZ,neg_zero,zero_smul,norm_zero,zero_pow (by norm_num:2≠0)]
      · rw[hDerZero x ho,norm_zero,zero_pow (by norm_num:2≠0)]
  refine ⟨g,hg,hG,?_,?_,?_,hE⟩
  · intro x hx
    rw[hG x hx]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      by dsimp[ψ];linarith[Real.smoothTransition.nonneg (4*(v x-1/2))]⟩
  · intro x hx h
    rw[hG x hx]
    exact sub_eq_self.mpr (Real.smoothTransition.zero_of_nonpos (by linarith:4*(v x-1/2)≤0))
  · intro x hx h
    rw[hG x hx]
    exact sub_eq_zero.mpr ((Real.smoothTransition.one_of_one_le (by linarith:1≤4*(v x-1/2))).symm)

end YauGap.Limit
