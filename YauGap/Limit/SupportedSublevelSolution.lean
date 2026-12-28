module

public import YauGap.Limit.SupportedMaximum

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Regularity Extension Resolvent YauGap.Normal

variable {d:ℕ}{M:Set (E ((d+1)+2))}

/-- Literal continuous zero-extension of the genuine regular-sublevel
Dirichlet solution. The value slot is the original minimizer, the
classical Helmholtz equation holds on the open set, and the maximum
principle gives its exact trace range. -/
theorem exists_actual_sublevel_solution (hM:Hypersurface M)
    {f:E ((d+1)+2)→ℝ}(hf:ContDiff ℝ ∞ f){t Λ:ℝ}(hΛ:1≤Λ)
    (hReg:∀x∈M,f x=t→surfaceGradient M f x≠0):
    let O:={x:E ((d+1)+2)|f x<t}
    ∃(p:supportedGraph hM O)(F v:E ((d+1)+2)→ℝ),
      ContDiff ℝ ∞ F ∧ ContinuousOn v M ∧
      (∀x∈M,v x∈Icc (0:ℝ) 1) ∧
      (∀x∈O,v x=F x) ∧ (∀x∉O,v x=0) ∧
      (∀U X,Patch M U X→∀z∈U,X z∈O→localLaplacian X (v∘X) z=Λ*(v (X z)-1)) ∧
      ((p.val.fst:E ((d+1)+2)→ℝ)=ᵐ[surfaceMeasure M] v) ∧
      (∀q:supportedGraph hM O,
        ‖surfaceIndicator hM O (isOpen_lt hf.continuous continuous_const).measurableSet-p.val.fst‖^2+
          Λ⁻¹*‖p.val.snd‖^2≤
        ‖surfaceIndicator hM O (isOpen_lt hf.continuous continuous_const).measurableSet-q.val.fst‖^2+
          Λ⁻¹*‖q.val.snd‖^2):=by
  intro O
  have hO:IsOpen O:=isOpen_lt hf.continuous continuous_const
  obtain ⟨p,hWeak,hMin⟩:=exists_supported_Dirichlet_minimum hM hO.measurableSet hΛ
  obtain ⟨w,hw,hv⟩:=supported_minimizer_helmholtz hM hO p hWeak
  obtain ⟨G,hG,hRep⟩:=w.smooth_sublevel hf hReg
  let F:=fun x=>1+G x
  have hF:ContDiff ℝ ∞ F:=contDiff_const.add hG
  have hFRep:(p.val.fst:E ((d+1)+2)→ℝ)=ᵐ[(surfaceMeasure M).restrict O] F:=by
    have hEq:= (ae_restrict_of_ae (s:=O) (Lp.coeFn_sub p.val.fst (surfaceOneL2 hM)))
    have hOne:=ae_restrict_of_ae (s:=O) (surfaceL2_ae hM (fun _=>1) continuous_const)
    rw[hw] at hRep
    filter_upwards[hRep,hEq,hOne] with x hx he h1
    change (p.val.fst-surfaceOneL2 hM) x=G x at hx
    change (p.val.fst-surfaceOneL2 hM) x=p.val.fst x-surfaceOneL2 hM x at he
    change surfaceOneL2 hM x=1 at h1
    dsimp[F]
    linarith
  have hF0:∀x∈M,f x=t→F x=0:=fun x hx ht=>
    supported_sublevel_trace_zero hM hf p hF hFRep hx ht (hReg x hx ht)
  let v:=O.piecewise F (fun _=>0)
  have hvO:∀x∈O,v x=F x:=fun x hx=>piecewise_eq_of_mem _ _ _ hx
  have hvC:∀x∉O,v x=0:=fun x hx=>piecewise_eq_of_notMem _ _ _ hx
  have hvCont:ContinuousOn v M:=by
    let A:=M∩{x|f x≤t}
    let B:=M∩{x|t≤f x}
    have hA:IsClosed A:=hM.1.isClosed.inter (isClosed_le hf.continuous continuous_const)
    have hB:IsClosed B:=hM.1.isClosed.inter (isClosed_le continuous_const hf.continuous)
    have hvA:EqOn v F A:=by
      intro x hx
      by_cases h:x∈O
      · exact hvO x h
      · rw[hvC x h,hF0 x hx.1 (le_antisymm hx.2 (le_of_not_gt h))]
    have hvB:EqOn v 0 B:=fun x hx=>hvC x (show ¬f x<t from not_lt_of_ge hx.2)
    have hCov:A∪B=M:=by
      ext x
      constructor
      · rintro (h|h) <;> exact h.1
      · intro h
        rcases le_total (f x) t with h'|h'
        · exact Or.inl ⟨h,h'⟩
        · exact Or.inr ⟨h,h'⟩
    rw[←hCov]
    exact (hF.continuous.continuousOn.congr hvA).union_of_isClosed
      (continuous_const.continuousOn.congr hvB) hA hB
  have hGΔ:=w.classical_inside hG hRep
  have hΔ (U X)(hX:Patch M U X)(z)(hz:z∈U)(ho:X z∈O):
      localLaplacian X (F∘X) z=Λ*(F (X z)-1):=by
    have he: F∘X = fun y=>1+(G∘X) y:=rfl
    rw[he,localLaplacian_const_add,hGΔ U X hX z hz ho]
    dsimp[F];ring
  have hvΔ (U X)(hX:Patch M U X)(z)(hz:z∈U)(ho:X z∈O):
      localLaplacian X (v∘X) z=Λ*(v (X z)-1):=by
    have hEq:(v∘X)=ᶠ[𝓝 z] F∘X:=by
      filter_upwards[(hX.2.1.continuousOn.continuousAt (hX.1.mem_nhds hz)).tendsto
        (hO.mem_nhds ho)] with y hy
      exact hvO _ hy
    rw[localLaplacian_congr hEq,hΔ U X hX z hz ho,hvO _ ho]
  have hRange:∀x∈M,v x∈Icc (0:ℝ) 1:=by
    have hUpper:∀x∈M,v x≤1:=by
      obtain ⟨x,hx,hmax⟩:=hM.1.exists_isMaxOn hM.2.1.nonempty hvCont
      suffices H:v x≤1 from fun y hy=>(hmax hy).trans H
      by_contra hn
      have hIn:x∈O:=by
        by_contra ho
        rw[hvC x ho] at hn
        norm_num at hn
      obtain ⟨U,X,hX,z,hz,rfl⟩:=hM.2.2.2.1 x hx
      have hMax:IsLocalMax (F∘X) z:=by
        change ∀ᶠ y in 𝓝 z,F (X y)≤F (X z)
        filter_upwards[hX.1.mem_nhds hz,
          (hX.2.1.continuousOn.continuousAt (hX.1.mem_nhds hz)).tendsto
            (hO.mem_nhds hIn)] with y hy hyO
        rw[←hvO _ hyO,←hvO _ hIn]
        exact hmax (Area.patch_image_subset hX Subset.rfl ⟨y,hy,rfl⟩)
      have hL:=localLaplacian_nonpos_of_localMax (hX.2.2.1 z hz)
        ((hF.comp_contDiffOn hX.2.1).contDiffAt (hX.1.mem_nhds hz) |>.of_le (by simp)) hMax
      rw[hΔ U X hX z hz hIn,←hvO _ hIn] at hL
      exact (not_lt_of_ge hL) (mul_pos (by linarith) (sub_pos.mpr (lt_of_not_ge hn)))
    have hLower:∀x∈M,0≤v x:=by
      obtain ⟨x,hx,hmin⟩:=hM.1.exists_isMinOn hM.2.1.nonempty hvCont
      suffices H:0≤v x from fun y hy=>H.trans (hmin hy)
      by_contra hn
      have hIn:x∈O:=by
        by_contra ho
        rw[hvC x ho] at hn
        exact hn le_rfl
      obtain ⟨U,X,hX,z,hz,rfl⟩:=hM.2.2.2.1 x hx
      have hMin:IsLocalMin (F∘X) z:=by
        change ∀ᶠ y in 𝓝 z,F (X z)≤F (X y)
        filter_upwards[hX.1.mem_nhds hz,
          (hX.2.1.continuousOn.continuousAt (hX.1.mem_nhds hz)).tendsto
            (hO.mem_nhds hIn)] with y hy hyO
        rw[←hvO _ hyO,←hvO _ hIn]
        exact hmin (Area.patch_image_subset hX Subset.rfl ⟨y,hy,rfl⟩)
      have hL:=localLaplacian_nonneg_of_localMin (hX.2.2.1 z hz)
        ((hF.comp_contDiffOn hX.2.1).contDiffAt (hX.1.mem_nhds hz) |>.of_le (by simp)) hMin
      rw[hΔ U X hX z hz hIn,←hvO _ hIn] at hL
      exact (not_lt_of_ge hL) (mul_neg_of_pos_of_neg (by linarith) (by linarith [lt_of_not_ge hn]))
    exact fun x hx=>⟨hLower x hx,hUpper x hx⟩
  have hvAE:(p.val.fst:E ((d+1)+2)→ℝ)=ᵐ[surfaceMeasure M] v:=by
    filter_upwards[(ae_restrict_iff' hO.measurableSet).mp hFRep,
      supportedGraph_fst_zero hM O p] with x hx h0
    by_cases ho:x∈O
    · rw[hvO _ ho];exact hx ho
    · rw[hvC _ ho];exact h0 ho
  exact ⟨p,F,v,hF,hvCont,hRange,hvO,hvC,hvΔ,hvAE,hMin⟩

end YauGap.Limit
