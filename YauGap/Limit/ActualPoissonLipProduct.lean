module
public import YauGap.Limit.ActualPoissonLipGraph
public import YauGap.Limit.ActualPoissonH1Weak
public import YauGap.Hodge.ActualProductTestMaskSite

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

/-- The actual intrinsic Leibniz rule for the same physical Lipschitz
functions. Prove it through genuine smooth products in the closed graph;
the scalar equality determines the true trace derivative uniquely. -/
theorem actualLipschitzGraph_product (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f ξ:V→ℝ}{K L D:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n))
    (hξ:LipschitzOnWith L ξ (unitSphere n))
    (hg:LipschitzOnWith D (fun x=>ξ x*f x) (unitSphere n)):
    ∀ᵐ x∂surfaceMeasure M,intrinsicTraceGradient M (fun x=>ξ x*f x) x=
      ξ x • intrinsicTraceGradient M f x+f x • intrinsicTraceGradient M ξ x:=by
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  obtain ⟨P⟩:=actualProduct_scalar_data_sphere hM hc f hf
  obtain ⟨Q⟩:=actualProduct_scalar_data_sphere hM hc ξ hξ
  let g(j:ℕ)(x:V):ℝ:=Q.u j x*P.u j x
  have hs(j:ℕ):ContDiff ℝ ∞ (g j):=(Q.smooth j).mul (P.smooth j)
  let v(j:ℕ):ScalarL2 M:=surfaceL2 hM (g j) (hs j).continuous
  let J(j:ℕ):VectorL2 M:=surfaceGradientL2 hM (g j) ((hs j).of_le (by simp))
  have hMem:∀ᵐ x∂surfaceMeasure M,x∈M:=ae_restrict_mem hM.1.measurableSet
  have hvRep:∀ᵐ x∂surfaceMeasure M,∀j,v j x=g j x:=
    ae_all_iff.mpr fun j=>surfaceL2_ae hM _ (hs j).continuous
  have hJRep:∀ᵐ x∂surfaceMeasure M,∀j,J j x=
      Q.u j x • intrinsicTraceGradient M (P.u j) x+P.u j x • intrinsicTraceGradient M (Q.u j) x:=by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [hMem,surfaceGradientL2_ae hM _ ((hs j).of_le (by simp))] with x hx hJ
    rw [hJ,←Sampling.actualSpatial_intrinsic_smooth_eq hM (hs j) hx]
    exact actualProduct_intrinsic_smooth_local_mul hM hx ((Q.smooth j).differentiable (by simp) x)
      ((P.smooth j).differentiable (by simp) x)
  obtain ⟨v0,hv0,hv⟩:=actualProduct_L2_of_uniform_ae v (fun x=>ξ x*f x)
    (by filter_upwards [hMem,hvRep] with x hx hR
        exact ((Q.value_limit x (hM.2.2.1 x hx)).mul (P.value_limit x (hM.2.2.1 x hx))).congr (fun j=>(hR j).symm))
    (C:=Q.B*P.B) (by intro j; filter_upwards [hMem,hvRep] with x hx hR
                     rw [hR,norm_mul]
                     exact mul_le_mul (Q.value_bound j x (hM.2.2.1 x hx))
                       (P.value_bound j x (hM.2.2.1 x hx)) (norm_nonneg _) Q.nonneg)
  let A(x:V):V:=ξ x • intrinsicTraceGradient M f x+f x • intrinsicTraceGradient M ξ x
  obtain ⟨J0,hJ0,hJ⟩:=actualProduct_L2_of_uniform_ae J A
    (by filter_upwards [hMem,hJRep,P.trace_limit,Q.trace_limit] with x hx hR hp hq
        exact (((Q.value_limit x (hM.2.2.1 x hx)).smul hp).add
          ((P.value_limit x (hM.2.2.1 x hx)).smul hq)).congr (fun j=>(hR j).symm))
    (C:=Q.B*P.B+P.B*Q.B) (by
      intro j
      filter_upwards [hMem,hJRep] with x hx hR
      rw [hR]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul,norm_smul]
      exact add_le_add (mul_le_mul (Q.value_bound j x (hM.2.2.1 x hx)) (P.trace_bound j x hx)
        (norm_nonneg _) Q.nonneg) (mul_le_mul (P.value_bound j x (hM.2.2.1 x hx))
          (Q.trace_bound j x hx) (norm_nonneg _) P.nonneg))
  let q:PairL2 M:=WithLp.toLp 2 (v0,J0)
  have hT:Tendsto (fun j=>smoothPair hM (g j) (hs j)) atTop (𝓝 q):=
    ((WithLp.prod_continuous_toLp 2 (ScalarL2 M) (VectorL2 M)).tendsto _).comp (hv.prodMk_nhds hJ)
  have hq:q∈graphClosure hM:=
    (smoothGraph hM).isClosed_topologicalClosure.mem_of_tendsto hT
      (Eventually.of_forall fun j=>(smoothGraph hM).le_topologicalClosure ⟨g j,hs j,rfl⟩)
  let B:graphClosure hM:=⟨q,hq⟩
  have he:=actualLipschitzGraph_eq_of_value hM hc hg B hv0
  have hJ_eq:J0=(actualLipschitzGraph hM hc _ hg).val.snd:=congrArg (fun B:graphClosure hM=>B.val.snd) he
  exact (actualLipschitzGraph_ae hM hc hg).2.symm.trans (hJ_eq ▸ hJ0)

theorem actualPoissonH1JN_lipschitz_ae (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:V→ℝ}{K:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n)):
    (actualPoissonH1JN hM (actualLipschitzGraph hM hc f hf):S→V)=ᵐ[sphericalSurfaceMeasure M]
      fun x:S=>intrinsicTraceGradient M f x:=by
  refine (normalizedSurfaceL2_ae hM _).trans ?_
  exact normalizedPullback_transfer measurable_subtypeVal (sphericalSurfaceMeasure_map hM)
    (actualLipschitzGraph_ae hM hc hf).2

theorem actualPoissonH1JN_product_ae (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f ξ:V→ℝ}{K L D:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n))
    (hξ:LipschitzOnWith L ξ (unitSphere n))
    (hg:LipschitzOnWith D (fun x=>ξ x*f x) (unitSphere n)):
    ∀ᵐ x:S ∂sphericalSurfaceMeasure M,
      actualPoissonH1JN hM (actualLipschitzGraph hM hc _ hg) x=
        ξ x • actualPoissonH1JN hM (actualLipschitzGraph hM hc f hf) x+
        f x • actualPoissonH1JN hM (actualLipschitzGraph hM hc ξ hξ) x:=by
  have hp:=normalizedPullback_transfer measurable_subtypeVal (sphericalSurfaceMeasure_map hM)
    (actualLipschitzGraph_product hM hc hf hξ hg)
  filter_upwards [actualPoissonH1JN_lipschitz_ae hM hc hf,actualPoissonH1JN_lipschitz_ae hM hc hξ,
    actualPoissonH1JN_lipschitz_ae hM hc hg,hp] with x hx hy hz hh
  rw [hx,hy,hz]
  exact hh

end YauGap.Limit
