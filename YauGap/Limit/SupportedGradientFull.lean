module

public import YauGap.Limit.SupportedGradientBand

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Regularity Extension Resolvent Normalization

variable {n:ℕ}{M O:Set (E (n+2))}

/-- On the open sublevel the classical gradient vanishes at a
nonnegative solution's zero, by the actual chart local minimum. -/
theorem surfaceGradient_zero_at_nonnegative_zero (hM:Hypersurface M)(hO:IsOpen O)
    {F:E (n+2)→ℝ}(hF:ContDiff ℝ ∞ F)
    (hNonneg:∀x∈M∩O,0≤F x){x:E (n+2)}(hx:x∈M∩O)(hZ:F x=0):
    surfaceGradient M F x=0:=by
  obtain ⟨U,X,hX,z,hz,rfl⟩:=hM.2.2.2.1 x hx.1
  have hMin:IsLocalMin (F∘X) z:=by
    change ∀ᶠ y in 𝓝 z,F (X z)≤F (X y)
    filter_upwards[hX.1.mem_nhds hz,(hX.2.1.continuousOn.continuousAt
      (hX.1.mem_nhds hz)).tendsto (hO.mem_nhds hx.2)] with y hy hyO
    rw[hZ]
    exact hNonneg _ ⟨Area.patch_image_subset hX Subset.rfl ⟨y,hy,rfl⟩,hyO⟩
  let R:=LinearMap.range (fderiv ℝ X z).toLinearMap
  have hR:surfaceGradient M F (X z)∈R:=by
    rw[surfaceGradient,surfaceTangent_eq_chart hX hz]
    exact Submodule.starProjection_apply_mem _ _
  obtain ⟨a,ha⟩:=hR
  apply (inner_self_eq_zero (𝕜:=ℝ)).mp
  nth_rw 2 [←ha]
  change ⟪surfaceGradient M F (X z),fderiv ℝ X z a⟫_ℝ=0
  rw[inner_surfaceGradient_chartDiff hX hz (hF.differentiable (by simp) _) a,hMin.fderiv_eq_zero,zero_apply]

/-- Full actual intrinsic energy of the zero extension (the classical
gradient on the open sublevel, zero outside) is bounded by the genuine
normalized variational gradient slot. Proved by increasing positive bands. -/
theorem supported_full_gradient_energy (hM:Hypersurface M)(hO:IsOpen O)
    (p:supportedGraph hM O){F v:E (n+2)→ℝ}(hF:ContDiff ℝ ∞ F)
    (hv:ContinuousOn v M)(hIn:∀x∈O,v x=F x)(hOut:∀x∉O,v x=0)
    (hRange:∀x∈M,v x∈Icc (0:ℝ) 1)
    (hRep:p.val.fst=ᵐ[(surfaceMeasure M).restrict O] F):
    (∫x in O,‖surfaceGradient M F x‖^2∂surfaceMeasure M)≤‖p.val.snd‖^2:=by
  let S (j:ℕ):Set (E (n+2)):=O∩{x|F x∈Icc (1/((j:ℝ)+1)) 1}
  have hSm:∀j,MeasurableSet (S j):=fun _=>hO.measurableSet.inter
    (isClosed_Icc.measurableSet.preimage hF.continuous.measurable)
  have hSmono:Monotone S:=by
    intro j k hjk x hx
    refine ⟨hx.1,⟨?_,hx.2.2⟩⟩
    exact (one_div_le_one_div_of_le (by positivity)
      (show (j:ℝ)+1≤(k:ℝ)+1 by exact add_le_add (by exact_mod_cast hjk) le_rfl)).trans hx.2.1
  have hSbd (j:ℕ):(∫x in S j,‖surfaceGradient M F x‖^2∂surfaceMeasure M)≤‖p.val.snd‖^2:=
    supported_positive_band_energy hM hO p hF hv hIn hOut hRange hRep
      (by positivity:0<(1:ℝ)/((j:ℝ)+1)) ((div_le_one (by positivity:0<(j:ℝ)+1)).2 (by linarith[show (0:ℝ)≤j by positivity]))
  have hInt:=integrable_surfaceGradient_sq hM (hF.of_le (by simp))
  have hT:=tendsto_setIntegral_of_monotone hSm hSmono hInt.integrableOn
  have hL:∫x in ⋃j,S j,‖surfaceGradient M F x‖^2∂surfaceMeasure M≤‖p.val.snd‖^2:=
    le_of_tendsto hT (Eventually.of_forall hSbd)
  have hEq:(∫x in O,‖surfaceGradient M F x‖^2∂surfaceMeasure M)=
      ∫x in ⋃j,S j,‖surfaceGradient M F x‖^2∂surfaceMeasure M:=by
    rw[←integral_indicator hO.measurableSet,←integral_indicator (MeasurableSet.iUnion hSm)]
    apply integral_congr_ae
    filter_upwards[ae_restrict_mem (μ:=μHE[n]) hM.1.measurableSet] with x hx
    by_cases ho:x∈O
    · have hF0:0≤F x:=(hIn x ho) ▸ (hRange x hx).1
      have hF1:F x≤1:=(hIn x ho) ▸ (hRange x hx).2
      by_cases h:F x=0
      · have hZ:=surfaceGradient_zero_at_nonnegative_zero hM hO hF
          (fun y hy=>(hIn y hy.2) ▸ (hRange y hy.1).1) ⟨hx,ho⟩ h
        rw[indicator_of_mem ho,hZ,norm_zero,zero_pow (by norm_num:2≠0)]
        by_cases hs:x∈⋃j,S j <;> simp[hs,hZ]
      · have hPos:0<F x:=lt_of_le_of_ne hF0 (Ne.symm h)
        obtain ⟨j,hj⟩:=exists_nat_one_div_lt hPos
        have hS:x∈⋃j,S j:=mem_iUnion.mpr ⟨j,⟨ho,⟨hj.le,hF1⟩⟩⟩
        rw[indicator_of_mem ho,indicator_of_mem hS]
    · have hS:x∉⋃j,S j:=fun h=>by obtain ⟨j,hj⟩:=mem_iUnion.mp h;exact ho hj.1
      rw[indicator_of_notMem ho,indicator_of_notMem hS]
  rw[hEq]
  exact hL

end YauGap.Limit
