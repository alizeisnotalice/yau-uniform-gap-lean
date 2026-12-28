module
public import YauGap.Hodge.ActualProductTestSelectedResidual
public import YauGap.Hodge.ActualProductTestProfileFamily

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
  YauGap.Resolvent YauGap.Normal YauGap.Frequency YauGap.Normalization YauGap.Intrinsic
variable {n:ℕ} {M:Set (E (n+2))} {ι:Type*}[Fintype ι]
local notation "V" => LocalAmbient n

theorem actualProduct_sphereLip_radial_diff {f:V→ℝ}{K:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n)):
    ∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension f) x:=by
  obtain ⟨g,hg,hEq⟩:=hf.extend_real
  filter_upwards[projectedDistance_ae_radialDiff hg,
    (ae_restrict_mem (isCompact_unitSphere n).measurableSet:∀ᵐ x∂sphereVolume n,x∈unitSphere n)] with x hx hxS
  have hx0:x≠0:=by intro h;rw[h] at hxS;norm_num at hxS
  have he:radialExtension f=ᶠ[𝓝 x] radialExtension g:=by
    filter_upwards[isOpen_compl_singleton.mem_nhds hx0] with y hy
    exact hEq (norm_radialRetraction hy)
  exact hx.congr_of_eventuallyEq he

/-- The other derivative in the exact scalar product differentiation. -/
def actualProductTraceOther (a:ι→V→ℝ)(d:ι→V→V)(b:ι→V→ℝ)(x:V):V:=∑i,b i x•d i x

def actualProductFormOther (a b:ι→V→ℝ)(x:V):V:=∑i,b i x•gradient (radialExtension (a i)) x

def actualProductScalarSum (a b:ι→V→ℝ)(x:V):ℝ:=∑i,a i x*b i x

/-- Actual product derivative identification, with the varying compact
potential derivatives on the physical sphere. -/
theorem actualProduct_scalarSum_radial {a b:ι→V→ℝ}
    (ha:∀i,∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension (a i)) x)
    (hb:∀i,∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension (b i)) x):
    (gradient (radialExtension (actualProductScalarSum a b)))=ᵐ[sphereVolume n]
      (fun x=>actualProductForm a b x+actualProductFormOther a b x):=by
  filter_upwards[ae_all_iff.mpr ha,ae_all_iff.mpr hb,
    (ae_restrict_mem (isCompact_unitSphere n).measurableSet:∀ᵐ x∂sphereVolume n,x∈unitSphere n)] with x hp hq hx
  unfold actualProductScalarSum actualProductForm actualProductFormOther
  change gradient (fun y=>∑i,radialExtension (fun z=>a i z*b i z) y) x=_
  have hDiff(i:ι):DifferentiableAt ℝ (radialExtension (fun z=>a i z*b i z)) x:=(hp i).mul (hq i)
  rw[actualProduct_gradient_sum (fun i=>radialExtension (fun z=>a i z*b i z)) x hDiff]
  simp_rw[actualProduct_radial_mul hx (hp _) (hq _),sum_add_distrib]

theorem actualProduct_scalarSum_radial_diff {a b:ι→V→ℝ}
    (ha:∀i,∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension (a i)) x)
    (hb:∀i,∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension (b i)) x):
    ∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension (actualProductScalarSum a b)) x:=by
  filter_upwards[ae_all_iff.mpr ha,ae_all_iff.mpr hb] with x hp hq
  change DifferentiableAt ℝ (fun y=>∑i,radialExtension (a i) y*radialExtension (b i) y) x
  apply DifferentiableAt.fun_sum
  intro i _
  exact (hp i).mul (hq i)

theorem actualProduct_scalarSum_data (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (a b:ι→V→ℝ)(d:ι→V→V)(P:∀i,ActualProductTraceData M (a i) (d i))
    (ha:∀i,∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension (a i)) x)
    (K:ι→ℝ≥0)(hB:∀i,LipschitzOnWith (K i) (b i) (unitSphere n)):
    Nonempty (ActualProductTraceData M (actualProductScalarSum a b)
      (fun x=>actualProductTrace M a b x+actualProductTraceOther a d b x)):=by
  let Q(i:ι):=Classical.choice (actualProduct_scalar_data_sphere hM hc (b i) (hB i))
  let A(i:ι):=Classical.choice (actualProduct_trace_scalar_product hM (P i) (Q i) (ha i)
    (actualProduct_sphereLip_radial_diff (hB i)))
  have he:=actualProduct_trace_sum_data (fun i x=>a i x*b i x)
    (fun i x=>a i x•intrinsicTraceGradient M (b i) x+b i x•d i x) A (fun i=>by
      filter_upwards[ha i,actualProduct_sphereLip_radial_diff (hB i)] with x h1 h2
      exact h1.mul h2)
  change Nonempty (ActualProductTraceData M (fun y=>∑i,a i y*b i y) (fun x=>_))
  simpa only[actualProductTrace,actualProductTraceOther,sum_add_distrib] using he

theorem actualProduct_weak_radial_memLp {f:V→ℝ}(P:ActualProductWeakCoefficientData M f):
    MemLp (gradient (radialExtension f)) 2 (sphereVolume n):=by
  have hMeas(j:ℕ):AEStronglyMeasurable (gradient (radialExtension (P.u j))) (sphereVolume n):=by
    have hC:ContinuousOn (gradient (radialExtension (P.u j))) (unitSphere n):=by
      intro x hx
      have hx0:x≠0:=by intro h;rw[h] at hx;norm_num at hx
      apply ContinuousAt.continuousWithinAt
      unfold gradient
      exact (InnerProductSpace.toDual ℝ V).symm.continuous.continuousAt.comp
        ((contDiffAt_radialExtension hx0 (P.smooth j).contDiffAt).continuousAt_fderiv (by simp))
    rw[sphereVolume_eq_hausdorff_restrict n,←unitSphere_eq_sphere]
    exact hC.aestronglyMeasurable (isCompact_unitSphere n).measurableSet
  have hLimM:=aestronglyMeasurable_of_tendsto_ae atTop hMeas P.radial_limit
  refine P.G_memLp.mono' hLimM ?_
  filter_upwards[P.radial_limit,ae_all_iff.mpr P.radial_bound] with x hx hB
  exact le_of_tendsto hx.norm (Eventually.of_forall hB)

theorem actualProduct_memLp_inner_integrable {X:Type*}[MeasurableSpace X] {μ:Measure X}
    {f g:X→V}(hf:MemLp f 2 μ)(hg:MemLp g 2 μ):
    Integrable (fun x=>⟪f x,g x⟫_ℝ) μ:=by
  apply ((L2.integrable_inner (hf.toLp f) (hg.toLp g))).congr
  filter_upwards[hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
  rw[hx,hy]

end YauGap.Hodge
