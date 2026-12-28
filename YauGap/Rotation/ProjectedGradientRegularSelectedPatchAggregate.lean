module
public import YauGap.Rotation.ProjectedGradientRegularSelectedPatchPoint

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric Finset
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization YauGap.Sampling YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}{T:ActualSpatialContactFamily G a C Lc ε}
variable {ρ τ C₁:ℝ}{i:ℕ}{hi:G.N ≤ i}(F:ActualProductWedgePatches T i hi ρ τ C₁)
set_option maxHeartbeats 4000000

/-- A.e. version of the actual patch overlap, allowing precisely the
Bochner-integrable regular Hessian energy of the chamber representative. -/
theorem projectedRegular_patch_overlap_ae (hρ:0<ρ)(hLc:0<Lc)
    (μ:Measure V)(hμ:∀ᵐx∂μ,x∈unitSphere n)(f:V→ℝ≥0∞)(hf:AEMeasurable f μ):
    (∑j∈T.F.I i,∑x∈F.centers j,∫⁻y in closedBall x (3*ρ*T.F.r i j),f y∂μ)≤
      (4*21^(n+2):ℝ≥0∞)*(∫⁻y in ⋃j∈T.F.I i,support (T.F.Aroot i j),f y∂μ):=by
  have hEq(S:Set V):(∫⁻y in S,f y∂μ)=∫⁻y in S,hf.mk f y∂μ:=
    lintegral_congr_ae (ae_restrict_of_ae hf.ae_eq_mk)
  simp_rw [hEq]
  exact projectedRegular_patch_overlap_lintegral F hρ hLc μ hμ (hf.mk f) hf.measurable_mk

theorem projectedRegular_patch_source_overlap_ae (hρ:0<ρ)(hLc:0<Lc)
    (μ:Measure V)(hμ:∀ᵐx∂μ,x∈unitSphere n)(f:V→ℝ≥0∞)(hf:AEMeasurable f μ):
    (∑j∈T.F.I i,∑x∈F.centers j,∫⁻y in actualProductWedgePatchSource T ρ i j x,f y∂μ)≤
      (4*21^(n+2):ℝ≥0∞)*(∫⁻y in ⋃j∈T.F.I i,support (T.F.Aroot i j),f y∂μ):=by
  have hEq(S:Set V):(∫⁻y in S,f y∂μ)=∫⁻y in S,hf.mk f y∂μ:=
    lintegral_congr_ae (ae_restrict_of_ae hf.ae_eq_mk)
  simp_rw [hEq]
  exact projectedRegular_patch_source_overlap_lintegral F hρ hLc μ hμ (hf.mk f) hf.measurable_mk

theorem projectedRegular_patch_actual_energy_sums (hρ:0<ρ)(hLc:0<Lc)(l:Fin 5)
    {W Mass:ℝ}(hW:0≤W)(hMass:0≤Mass)
    (hTrace:let Q:=P.filtered hn;let D:=actualRegularField G i hi l
      (∫y in actualRegularFieldSupport T i,‖surfaceGradient (Q.M i) D.a.value y‖^2∂Q.area i)≤W)
    (hHess:let D:=actualRegularField G i hi l
      P.σ i*(∫y,D.A.hessianEnergyDensity y∂sphereVolume n)≤W)
    (hArea:∑j∈T.F.I i,((P.filtered hn).area i).real (support (T.F.Aroot i j))≤Mass):
    let Q:=P.filtered hn
    let D:=actualRegularField G i hi l
    let N:ℝ:=4*21^(n+2)
    ((∑j∈T.F.I i,∑x∈F.centers j,∫⁻y in actualProductWedgePatchSource T ρ i j x,
      ENNReal.ofReal (‖surfaceGradient (Q.M i) D.a.value y‖^2)∂Q.area i)≤ENNReal.ofReal (N*W))∧
    ((∑j∈T.F.I i,∑x∈F.centers j,((Q.area i).restrict (actualProductWedgePatchSource T ρ i j x)) univ)≤
      ENNReal.ofReal (N*Mass))∧
    ((∑j∈T.F.I i,∑x∈F.centers j,∫⁻y in closedBall x (3*ρ*T.F.r i j),
      ENNReal.ofReal (D.A.hessianEnergyDensity y)∂sphereVolume n)≤ENNReal.ofReal (N*(W/P.σ i))) :=by
  dsimp only
  let Q:=P.filtered hn
  let D:=actualRegularField G i hi l
  let μ:=Q.area i
  let U:=⋃j∈T.F.I i,support (T.F.Aroot i j)
  let N:ℝ:=4*21^(n+2)
  have hN:0≤N:=by dsimp[N];positivity
  have hNe:ENNReal.ofReal N=(4*21^(n+2):ℝ≥0∞):=by
    dsimp[N]
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤21)]
    norm_num
  haveI:IsFiniteMeasure μ:=Q.area_finite i
  have hμ:∀ᵐy∂μ,y∈Q.M i:=Measure.ae_smul_measure (ae_restrict_mem (μ:=μHE[n]) (Q.hM i).1.measurableSet) _
  have hSphere:∀ᵐ y∂μ,y∈unitSphere n:=Q.area_ae_sphere i
  have hU:MeasurableSet U:=MeasurableSet.biUnion (T.F.I i).countable_toSet
    (fun j _=>(measurableSet_eq_fun (T.F.Aroot_measurable_actual i j hLc) measurable_const).compl)
  let g(y:V):ℝ:=‖surfaceGradient (Q.M i) D.a.value y‖^2
  have hgI:Integrable g μ:=((memLp_surfaceGradient (Q.hM i) (D.a.smooth.of_le (by simp))).smul_measure
    ENNReal.ofReal_ne_top).integrable_norm_pow (by decide)
  have hEq:μ.restrict U=μ.restrict (actualRegularFieldSupport T i):=by
    apply Measure.restrict_congr_set
    filter_upwards [hμ] with y hy
    have hy' : y∈(P.filtered hn).M i := hy
    simp [actualRegularFieldSupport,U,hy']
  have hG: (∫⁻y in U,ENNReal.ofReal (g y)∂μ)≤ENNReal.ofReal W:=by
    rw [hEq,←ofReal_integral_eq_lintegral_ofReal hgI.integrableOn (ae_of_all _ fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hTrace
  have hM:μ U≤ENNReal.ofReal Mass:=by
    refine (measure_biUnion_finset_le (T.F.I i) (fun j=>support (T.F.Aroot i j))).trans ?_
    have hS:∑j∈T.F.I i,μ (support (T.F.Aroot i j))=ENNReal.ofReal (∑j∈T.F.I i,μ.real (support (T.F.Aroot i j))):=by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>measureReal_nonneg)]
      exact Finset.sum_congr rfl (fun j _=>(ENNReal.ofReal_toReal (measure_ne_top _ _)).symm)
    rw [hS]
    exact ENNReal.ofReal_le_ofReal hArea
  have hVI:=D.A.integrable_hessianEnergyDensity
  have hVol:∀ᵐ y∂sphereVolume n,y∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hH:(∫⁻y,ENNReal.ofReal (D.A.hessianEnergyDensity y)∂sphereVolume n)≤ENNReal.ofReal (W/P.σ i):=by
    rw [←ofReal_integral_eq_lintegral_ofReal hVI D.A.ae_hessianEnergyDensity_nonneg]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (P.hσ i)).mpr (by simpa only [mul_comm] using hHess))
  constructor
  · have h:=projectedRegular_patch_source_overlap_ae F hρ hLc μ hSphere (fun y=>ENNReal.ofReal (g y))
      hgI.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    exact h.trans ((mul_le_mul_right hG _).trans_eq (by rw [←hNe,←ENNReal.ofReal_mul hN]))
  constructor
  · have h:=projectedRegular_patch_source_overlap_lintegral F hρ hLc μ hSphere (fun _=>1) measurable_const
    simp only [lintegral_const,one_mul,Measure.restrict_apply_univ] at h
    change (∑j∈T.F.I i,∑x∈F.centers j,((Q.area i).restrict (actualProductWedgePatchSource T ρ i j x)) univ)≤_
    simp only [Measure.restrict_apply_univ]
    exact h.trans ((mul_le_mul_right hM _).trans_eq (by rw [←hNe,←ENNReal.ofReal_mul hN]))
  · have h:=projectedRegular_patch_overlap_ae F hρ hLc (sphereVolume n) hVol (fun y=>ENNReal.ofReal (D.A.hessianEnergyDensity y))
      hVI.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    exact h.trans ((mul_le_mul_right ((lintegral_mono' Measure.restrict_le_self le_rfl).trans hH) _).trans_eq
      (by rw [←hNe,←ENNReal.ofReal_mul hN]))

end YauGap.Rotation
