module
public import YauGap.Limit.ActualSamplingEndgameAlgebra
public import YauGap.Hodge.ActualProductTestMainPairPhysical

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "vol" => sphereVolume n

theorem actualSampling_sphereLip_radial_memLp (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:V→ℝ}{K:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n)):
    MemLp (gradient (radialExtension f)) 2 vol:=by
  letI:IsFiniteMeasure vol:=finite_sphereVolume n
  obtain ⟨Q⟩:=actualProduct_scalar_data_sphere hM hc f hf
  let P:ActualProductWeakCoefficientData M f:=
    ⟨Q.u,Q.B,Q.nonneg,Q.smooth,Q.value_bound,(fun _=>Q.B),memLp_const _,
      (fun j=>(ae_restrict_mem (isCompact_unitSphere n).measurableSet).mono fun x hx=>Q.radial_bound j x hx),
      Q.value_limit,Q.radial_limit⟩
  exact actualProduct_weak_radial_memLp P

theorem actualSampling_trace_memLp (hM:Hypersurface M){f:V→ℝ}{d:V→V}
    (P:ActualProductTraceData M f d):
    MemLp d 2 (surfaceMeasure M):=by
  obtain ⟨_,J,_,hJ,_,_⟩:=actualProduct_trace_strong hM P
  exact (memLp_congr_ae hJ).mp (Lp.memLp J)

/-- A bounded scalar coefficient times an actual L² vector inner
pairing is integrable; used to justify every finite rearrangement. -/
theorem actualSampling_bounded_inner_integrable {X:Type*}[MeasurableSpace X]
    {μ:Measure X}{f: X→ℝ}{v w:X→V}
    (hfm:AEStronglyMeasurable f μ){C:ℝ}(hf:∀ᵐ x∂μ,‖f x‖≤C)
    (hv:MemLp v 2 μ)(hw:MemLp w 2 μ):
    Integrable (fun x=>f x*⟪v x,w x⟫_ℝ) μ:=
  (actualProduct_memLp_inner_integrable hv hw).bdd_mul hfm hf

/-- Exact finite profile differentiation and summation in a fixed
measure. The named vector fields come from the same chamber and
intrinsic chain formulas, not from independently chosen gradients. -/
theorem actualSampling_pair_sum {X:Type*}[MeasurableSpace X]{μ:Measure X}
    {ι:Type*}[Fintype ι]
    (v:X→V)(d q g:ι→X→V)(f b:ι→X→ℝ)
    (hDiff:∀j,∀ᵐ x∂μ,g j x=b j x•v x+f j x•q j x)
    (hMain:∀j,Integrable (fun x=>b j x*⟪v x,d j x⟫_ℝ) μ)
    (hCut:∀j,Integrable (fun x=>f j x*⟪q j x,d j x⟫_ℝ) μ):
    (∑j,∫x,⟪g j x,d j x⟫_ℝ∂μ)=
      (∫x,⟪v x,∑j,b j x•d j x⟫_ℝ∂μ)+
      ∑j,∫x,f j x*⟪q j x,d j x⟫_ℝ∂μ:=by
  have he(j:ι):(∫x,⟪g j x,d j x⟫_ℝ∂μ)=
      (∫x,b j x*⟪v x,d j x⟫_ℝ∂μ)+∫x,f j x*⟪q j x,d j x⟫_ℝ∂μ:=by
    rw [←integral_add (hMain j) (hCut j)]
    apply integral_congr_ae
    filter_upwards [hDiff j] with x hx
    rw [hx,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  simp_rw [he,sum_add_distrib]
  congr 1
  rw [←integral_finsetSum _ (fun j _=>hMain j)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (∑i,b i x*⟪v x,d i x⟫_ℝ)=⟪v x,∑j,b j x•d j x⟫_ℝ
  rw [inner_sum]
  apply sum_congr rfl
  intro j _
  rw [real_inner_smul_right]

/-- Actual surface version of the decomposition in (6.4) plus the
main pair, for a fixed finite family of compact coefficients. -/
theorem actualSampling_surface_pair (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {ι:Type*}[Fintype ι]
    (κ:ℝ){f:V→ℝ}(hf:ContDiff ℝ ∞ f)
    (χ:ι→V→ℝ)(K:ι→ℝ≥0)(hχ:∀j,LipschitzOnWith (K j) (χ j) (unitSphere n))
    (φ:ι→ℝ→ℝ)(hφ:∀j,ContDiff ℝ ∞ (φ j))
    (a:ι→V→ℝ)(d:ι→V→V)(P:∀j,ActualProductTraceData M (a j) (d j)):
    let μ:=ENNReal.ofReal κ • surfaceMeasure M
    let G(j:ι)(x:V):=χ j x*φ j (f x)
    let bf(j:ι)(x:V):=χ j x*deriv (φ j) (f x)
    (∑j,∫x,⟪intrinsicTraceGradient M (G j) x,d j x⟫_ℝ∂μ)=
      (∫x,⟪surfaceGradient M f x,actualProductTraceOther a d bf x⟫_ℝ∂μ)+
      ∑j,∫x,φ j (f x)*⟪intrinsicTraceGradient M (χ j) x,d j x⟫_ℝ∂μ:=by
  dsimp only
  let μ:=ENNReal.ofReal κ • surfaceMeasure M
  let G(j:ι)(x:V):=χ j x*φ j (f x)
  let bf(j:ι)(x:V):=χ j x*deriv (φ j) (f x)
  let v:=surfaceGradient M f
  have hv:MemLp v 2 μ:=(memLp_surfaceGradient hM (hf.of_le (by simp))).smul_measure ENNReal.ofReal_ne_top
  have hd(j:ι):MemLp (d j) 2 μ:=(actualSampling_trace_memLp hM (P j)).smul_measure ENNReal.ofReal_ne_top
  have hq(j:ι):MemLp (intrinsicTraceGradient M (χ j)) 2 μ:=
    (actualProduct_sphereLip_trace_memLp hM hc (hχ j)).smul_measure ENNReal.ofReal_ne_top
  have hS:∀ᵐ x∂μ,x∈unitSphere n:=Measure.ae_smul_measure
    ((ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet).mono fun x hx=>hM.2.2.1 x hx) _
  have hDiff(j:ι):∀ᵐ x∂μ,intrinsicTraceGradient M (G j) x=
      bf j x•v x+φ j (f x)•intrinsicTraceGradient M (χ j) x:=
    Measure.ae_smul_measure (actualSampling_surface_profile_gradient hM hc (hχ j) hf (hφ j)) _
  have hMain(j:ι):Integrable (fun x=>bf j x*⟪v x,d j x⟫_ℝ) μ:=by
    obtain ⟨g,hg,he⟩:=(hχ j).extend_real
    let F:V→ℝ:=fun x=>g x*deriv (φ j) (f x)
    have hF:Continuous F:=hg.continuous.mul (((contDiff_infty_iff_deriv.mp (hφ j)).2.continuous).comp hf.continuous)
    obtain ⟨B,hB⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hF.continuousOn
    have hE:bf j=ᵐ[μ]F:=hS.mono fun x hx=>by change χ j x*deriv (φ j) (f x)=g x*deriv (φ j) (f x);rw [he hx]
    exact actualSampling_bounded_inner_integrable (hF.aestronglyMeasurable.congr hE.symm)
      (by filter_upwards [hS,hE] with x hx he;rw [he];exact hB _ hx) hv (hd j)
  have hCut(j:ι):Integrable (fun x=>φ j (f x)*⟪intrinsicTraceGradient M (χ j) x,d j x⟫_ℝ) μ:=by
    have hF:Continuous (fun x=>φ j (f x)):=(hφ j).continuous.comp hf.continuous
    obtain ⟨B,hB⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hF.continuousOn
    exact actualSampling_bounded_inner_integrable hF.aestronglyMeasurable (hS.mono hB) (hq j) (hd j)
  exact actualSampling_pair_sum v d (fun j=>intrinsicTraceGradient M (χ j))
    (fun j=>intrinsicTraceGradient M (G j)) (fun j x=>φ j (f x)) bf hDiff hMain hCut

/-- Actual volume version, with the genuinely glued chamber w and
the same derivative of each compact potential. -/
theorem actualSampling_volume_pair (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {ι:Type*}[Fintype ι]
    {f:V→ℝ}{hf:ContDiff ℝ ∞ f}(A:ActualChamberExtension hM hc f hf)
    (χ:ι→V→ℝ)(K:ι→ℝ≥0)(hχ:∀j,LipschitzOnWith (K j) (χ j) (unitSphere n))
    (φ:ι→ℝ→ℝ)(hφ:∀j,ContDiff ℝ ∞ (φ j))
    (a:ι→V→ℝ)(P:∀j,ActualProductWeakCoefficientData M (a j)):
    let bw(j:ι)(x:V):=χ j x*deriv (φ j) (A.value x)
    let ψ(j:ι)(x:V):=χ j x*φ j (A.value x)
    let v:=glueSphereRegions M c (roundGradient∘A.chambers)
    let d(j:ι):=gradient (radialExtension (a j))
    (∑j,∫x,⟪d j x,gradient (radialExtension (ψ j)) x⟫_ℝ∂vol)=
      (∫x,⟪v x,actualProductFormOther a bw x⟫_ℝ∂vol)+
      ∑j,∫x,φ j (A.value x)*⟪gradient (radialExtension (χ j)) x,d j x⟫_ℝ∂vol:=by
  dsimp only
  let bw(j:ι)(x:V):=χ j x*deriv (φ j) (A.value x)
  let ψ(j:ι)(x:V):=χ j x*φ j (A.value x)
  let v:=glueSphereRegions M c (roundGradient∘A.chambers)
  let d(j:ι):=gradient (radialExtension (a j))
  obtain ⟨L,hL⟩:=actualProduct_chamber_sphere_lip A
  have hv:MemLp v 2 vol:=(memLp_congr_ae (actualSampling_chamber_radial_gradient hM hc A)).mp
    (actualSampling_sphereLip_radial_memLp hM hc hL)
  have hd(j:ι):MemLp (d j) 2 vol:=actualProduct_weak_radial_memLp (P j)
  have hq(j:ι):MemLp (gradient (radialExtension (χ j))) 2 vol:=
    actualSampling_sphereLip_radial_memLp hM hc (hχ j)
  have hS:∀ᵐ x∂vol,x∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hDiff(j:ι):∀ᵐ x∂vol,gradient (radialExtension (ψ j)) x=
      bw j x•v x+φ j (A.value x)•gradient (radialExtension (χ j)) x:=
    actualSampling_volume_profile_gradient hM hc (hχ j) A (hφ j)
  have hMain(j:ι):Integrable (fun x=>bw j x*⟪v x,d j x⟫_ℝ) vol:=by
    obtain ⟨K,hK⟩:=actualProduct_profile_sphere_lip hL ((contDiff_infty_iff_deriv.mp (hφ j)).2.of_le (by simp))
    obtain ⟨D,hD⟩:=actualProduct_mul_sphere_lip (hχ j) hK
    obtain ⟨g,hg,he⟩:=hD.extend_real
    obtain ⟨B,hB⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hg.continuous.continuousOn
    have hE:bw j=ᵐ[vol]g:=hS.mono fun x hx=>he hx
    exact actualSampling_bounded_inner_integrable (hg.continuous.aestronglyMeasurable.congr hE.symm)
      (by filter_upwards [hS,hE] with x hx he;rw [he];exact hB _ hx) hv (hd j)
  have hCut(j:ι):Integrable (fun x=>φ j (A.value x)*⟪gradient (radialExtension (χ j)) x,d j x⟫_ℝ) vol:=by
    obtain ⟨K,hK⟩:=actualProduct_profile_sphere_lip hL ((hφ j).of_le (by simp))
    obtain ⟨g,hg,he⟩:=hK.extend_real
    obtain ⟨B,hB⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hg.continuous.continuousOn
    have hE:(fun x=>φ j (A.value x))=ᵐ[vol]g:=hS.mono fun x hx=>he hx
    exact actualSampling_bounded_inner_integrable (hg.continuous.aestronglyMeasurable.congr hE.symm)
      (by filter_upwards [hS,hE] with x hx he;rw [he];exact hB _ hx) (hq j) (hd j)
  have he:=actualSampling_pair_sum v d (fun j=>gradient (radialExtension (χ j)))
    (fun j=>gradient (radialExtension (ψ j))) (fun j x=>φ j (A.value x)) bw hDiff hMain hCut
  have hswap(j:ι):(∫x,⟪d j x,gradient (radialExtension (ψ j)) x⟫_ℝ∂vol)=
      ∫x,⟪gradient (radialExtension (ψ j)) x,d j x⟫_ℝ∂vol:=
    integral_congr_ae (ae_of_all _ fun _=>real_inner_comm _ _)
  change (∑j,∫x,⟪d j x,gradient (radialExtension (ψ j)) x⟫_ℝ∂vol)=_
  simp_rw [hswap]
  exact he

end YauGap.Limit
