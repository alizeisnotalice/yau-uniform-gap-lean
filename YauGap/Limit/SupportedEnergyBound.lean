module

public import YauGap.Limit.SupportedCompetitor

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Regularity Extension Resolvent Normalization

variable {n:ℕ}{M:Set (E (n+2))}

/-- Actual squared norm of the difference from the sublevel indicator,
with the exact normalized measure. -/
theorem supported_scalar_error_eq (hM:Hypersurface M){O:Set (E (n+2))}(ho:MeasurableSet O)
    (p:ScalarL2 M){v:E (n+2)→ℝ}(hV:p=ᵐ[surfaceMeasure M] v)
    (hZero:∀x∉O,v x=0){κ:ℝ}(hκ:0≤κ):
    κ*‖surfaceIndicator hM O ho-p‖^2=
      ∫ x in O,(1-v x)^2∂(ENNReal.ofReal κ • surfaceMeasure M):=by
  rw[←real_inner_self_eq_norm_sq,L2.inner_def,mul_surface_integral_eq_scaled hM κ hκ,
    ←integral_indicator ho]
  apply integral_congr_ae
  have he:=Measure.ae_smul_measure (Lp.coeFn_sub (surfaceIndicator hM O ho) p) (ENNReal.ofReal κ)
  filter_upwards[he,Measure.ae_smul_measure (surfaceIndicator_ae hM ho) (ENNReal.ofReal κ),
    Measure.ae_smul_measure hV (ENNReal.ofReal κ)] with x hx hi hv
  rw[hx,Pi.sub_apply,hi,hv,Real.inner_apply]
  by_cases hc:x∈O
  · rw[indicator_of_mem hc,indicator_of_mem hc,pow_two]
  · rw[indicator_of_notMem hc,indicator_of_notMem hc,hZero x hc,sub_zero,mul_zero]

/-- The original normalized energy bound follows from the actual smooth
supported competitor, and the true minimizer. Both the mass error and
the gradient L² slot are bounded uniformly without total area control. -/
theorem supported_cutoff_energy {ε:ℝ}(hε:0<ε):
    ∃D:ℝ,0≤D∧∀{n:ℕ}{M:Set (E (n+2))}(hM:Hypersurface M)
      {f:E (n+2)→ℝ}(hf:ContDiff ℝ ∞ f){a b t κ Λ B W:ℝ}(hκ:0≤κ)(hΛ:1≤Λ)
      (hB:0≤B)(hW:0≤W)(ha:a≤t-ε)(hb:t≤b),
      let O:={x:E (n+2)|f x<t}
      let μ:=ENNReal.ofReal κ • surfaceMeasure M
      let hO:MeasurableSet O:=measurableSet_lt hf.continuous.measurable measurable_const
      μ.real {x|f x∈Ioo (t-ε) t}≤B →
      (∫x in {x|f x∈Icc a b},‖surfaceGradient M f x‖^2∂μ)≤W →
      ∀p:supportedGraph hM O,
      (∀q:supportedGraph hM O,‖surfaceIndicator hM O hO-p.val.fst‖^2+Λ⁻¹*‖p.val.snd‖^2≤
        ‖surfaceIndicator hM O hO-q.val.fst‖^2+Λ⁻¹*‖q.val.snd‖^2) →
      κ*‖surfaceIndicator hM O hO-p.val.fst‖^2≤B+Λ⁻¹*D*W ∧
      κ*‖p.val.snd‖^2≤Λ*B+D*W:=by
  obtain ⟨D,hD,H⟩:=exists_supported_cutoff hε
  refine ⟨D,hD,?_⟩
  intro n M hM f hf a b t κ Λ B W hκ hΛ hB hW ha hb O μ hO hStrip hBand p hp
  obtain ⟨g,hg,hSup,hRange,hLo,hHi,hG,hGzero⟩:=H hM hf t
  let q:=supportedGraphVector hM g hg (inter_subset_left.trans hSup)
  have hI:κ*‖surfaceIndicator hM O hO-q.val.fst‖^2≤B:=by
    change κ*‖surfaceIndicator hM O hO-surfaceL2 hM g hg.continuous‖^2≤B
    rw[supported_scalar_error_eq hM hO _ (surfaceL2_ae hM g hg.continuous)
      (fun x hx=>image_eq_zero_of_notMem_tsupport (fun h=>hx (hSup h))) hκ]
    let S:={x:E (n+2)|f x∈Ioo (t-ε) t}
    have hS:MeasurableSet S:=isOpen_Ioo.measurableSet.preimage hf.continuous.measurable
    have hSub:S⊆O:=fun x hx=>hx.2
    letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
    letI:IsFiniteMeasure μ:=Measure.smul_finite _ ENNReal.ofReal_ne_top
    have hInt:Integrable (fun x=>(1-g x)^2) μ:=
      (surface_integrable_of_continuousOn hM ((continuous_const.sub hg.continuous).pow 2).continuousOn).smul_measure ENNReal.ofReal_ne_top
    have hEq:(∫ x in O,(1-g x)^2∂μ)=∫ x in S,(1-g x)^2∂μ:=by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO hSub
      intro x hx
      have h:f x≤t-ε:=le_of_not_gt (fun hh=>hx.2 ⟨hh,hx.1⟩)
      rw[hLo _ h,sub_self,zero_pow (by norm_num:2≠0)]
    rw[hEq]
    refine (setIntegral_mono_on hInt.integrableOn (integrable_const (1:ℝ)) hS ?_).trans ?_
    · intro x hx
      have hg0:(0:ℝ)≤1-g x:=sub_nonneg.mpr (hRange x).2
      exact (pow_le_pow_left₀ hg0 (by linarith[(hRange x).1]) 2).trans_eq (one_pow _)
    · have hS':μ.real S≤B:=hStrip
      simpa [integral_const,smul_eq_mul] using hS'
  have hGrad:κ*‖q.val.snd‖^2≤D*W:=by
    change κ*‖surfaceGradientL2 hM g (hg.of_le (by simp))‖^2≤D*W
    rw[surfaceGradientL2_norm_sq,dirichletEnergy,mul_surface_integral_eq_scaled hM κ hκ]
    let S:={x:E (n+2)|f x∈Icc a b}
    have hS:MeasurableSet S:=isClosed_Icc.measurableSet.preimage hf.continuous.measurable
    rw[←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=S)
      (fun x hx=>by
        have hh:f x<t-ε∨t-ε/2<f x:=by
          by_cases h:a≤f x
          · have h':b<f x:=lt_of_not_ge (fun he=>hx ⟨h,he⟩)
            exact Or.inr (by linarith)
          · exact Or.inl (lt_of_not_ge h |>.trans_le ha)
        rw[hGzero x hh,norm_zero,zero_pow (by norm_num:2≠0)])]
    have hGI:Integrable (fun x=>‖surfaceGradient M g x‖^2) μ:=
      (integrable_surfaceGradient_sq hM (hg.of_le (by simp))).smul_measure ENNReal.ofReal_ne_top
    have hFI:Integrable (fun x=>‖surfaceGradient M f x‖^2) μ:=
      (integrable_surfaceGradient_sq hM (hf.of_le (by simp))).smul_measure ENNReal.ofReal_ne_top
    have h:=setIntegral_mono_on hGI.integrableOn (hFI.const_mul D).integrableOn hS
      (fun x _=>hG x)
    rw[integral_const_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left hBand hD)
  have hΛ0:0<Λ:=by linarith
  have h:=mul_le_mul_of_nonneg_left (hp q) hκ
  have h₂:κ*‖surfaceIndicator hM O hO-p.val.fst‖^2+Λ⁻¹*(κ*‖p.val.snd‖^2)≤B+Λ⁻¹*D*W:=by
    calc
      _=κ*(‖surfaceIndicator hM O hO-p.val.fst‖^2+Λ⁻¹*‖p.val.snd‖^2):=by ring
      _≤_:=h
      _=κ*‖surfaceIndicator hM O hO-q.val.fst‖^2+Λ⁻¹*(κ*‖q.val.snd‖^2):=by ring
      _≤B+Λ⁻¹*(D*W):=add_le_add hI (mul_le_mul_of_nonneg_left hGrad (inv_nonneg.mpr hΛ0.le))
      _=_:=by ring
  refine ⟨le_trans (le_add_of_nonneg_right (by positivity)) h₂,?_⟩
  have h3:Λ⁻¹*(κ*‖p.val.snd‖^2)≤B+Λ⁻¹*D*W:=
    (le_add_of_nonneg_left (by positivity)).trans h₂
  have h4:=mul_le_mul_of_nonneg_left h3 hΛ0.le
  have h5:Λ*(Λ⁻¹*(κ*‖p.val.snd‖^2))=κ*‖p.val.snd‖^2:=by rw[←mul_assoc,mul_inv_cancel₀ hΛ0.ne',one_mul]
  have h6:Λ*(B+Λ⁻¹*D*W)=Λ*B+D*W:=by field_simp[hΛ0.ne']
  rw[h5,h6] at h4
  exact h4

end YauGap.Limit
