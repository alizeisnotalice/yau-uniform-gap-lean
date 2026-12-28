module
public import YauGap.Rotation.ExponentialSphereHausdorff
public import YauGap.Geometry.ReillyClassical

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped InnerProductSpace MeasureTheory Topology ENNReal
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

/-- Both physical measures use the same sphere-volume normalizer. The
surface one is not normalized by its own total mass. -/
def sphericalSurfaceMeasure (M:Set V):Measure S:=
  (roundVolume n univ)⁻¹ • (surfaceMeasure M).comap Subtype.val

theorem sphericalSurfaceMeasure_map {M:Set V}(hM:Hypersurface M):
    (sphericalSurfaceMeasure M).map Subtype.val=(roundVolume n univ)⁻¹ • surfaceMeasure M:=by
  unfold sphericalSurfaceMeasure
  rw [Measure.map_smul, map_comap_subtypeVal isClosed_sphere.measurableSet]
  congr 1
  rw [surfaceMeasure,Measure.restrict_restrict isClosed_sphere.measurableSet]
  have hsub:M⊆sphere (0:V) 1:=fun q hq=>mem_sphere_zero_iff_norm.mpr (hM.2.2.1 q hq)
  rw [inter_eq_right.mpr hsub]
  exact measurable_subtypeVal.aemeasurable

theorem sphericalSurfaceMeasure_finite {M:Set V}(hM:Hypersurface M):
    IsFiniteMeasure (sphericalSurfaceMeasure M):=by
  haveI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have h0:roundVolume n univ≠0:=by
    intro h
    have H:=roundVolume_mass_pos n
    simp [Measure.real,h] at H
  constructor
  have he:((sphericalSurfaceMeasure M).map Subtype.val) univ=(sphericalSurfaceMeasure M) univ:=by
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ,preimage_univ]
  rw [←he,sphericalSurfaceMeasure_map hM,Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr h0).lt_top (measure_lt_top _ _)

theorem sphericalSurfaceMeasure_ae {M:Set V}(hM:Hypersurface M):
    ∀ᵐ q:S∂sphericalSurfaceMeasure M,(q:V)∈M:=by
  have hMeas:MeasurableSet M:=hM.1.measurableSet
  have h:∀ᵐ q∂(roundVolume n univ)⁻¹ • surfaceMeasure M,q∈M:=
    ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) hMeas) ((roundVolume n univ)⁻¹)
  rw [←sphericalSurfaceMeasure_map hM] at h
  exact (ae_map_iff (p:=fun q:V=>q∈M) measurable_subtypeVal.aemeasurable hMeas).mp h

theorem integral_sphericalSurfaceMeasure {M:Set V}(hM:Hypersurface M)(f:V→ℝ)(hf:Measurable f):
    (∫ q:S,f q∂sphericalSurfaceMeasure M)=
      ((roundVolume n).real univ)⁻¹*(∫ q,f q∂surfaceMeasure M):=by
  have H:=integral_map (μ:=sphericalSurfaceMeasure M) measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable
  rw [sphericalSurfaceMeasure_map hM,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul] at H
  exact H.symm

/-- Restrict a bounded chamber-continuous representative to the round
sphere. Gluing at the common interface uses either side and is measurable. -/
theorem gluedSphere_measurable_bounded {M:Set V}{c:YauGap.Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {H:Type*}[NormedAddCommGroup H][MeasurableSpace H][BorelSpace H]
    {F:Bool→V→H}(hF:∀ s,ContinuousOn (F s) (closure (YauGap.Separation.region M c s))):
    Measurable (fun x:S=>glueSphereRegions M c F x) ∧
      ∃ A:ℝ,0≤A ∧ ∀x:S,‖glueSphereRegions M c F x‖≤A:=by
  classical
  let D(s:Bool):Set V:=YauGap.Separation.region M c s
  let E:Set S:=Subtype.val ⁻¹' D false
  have hE:MeasurableSet E:=(hc.region_measurable hM false).preimage measurable_subtypeVal
  have hSub(s:Bool):closure (D s)⊆sphere (0:V) 1:=
    closure_minimal ((YauGap.Separation.region_subset M c s).trans sdiff_subset) isClosed_sphere
  have hFalse(x:S)(hx:x∈E):(x:V)∈closure (D false):=subset_closure hx
  have hTrue(x:S)(hx:x∈Eᶜ):(x:V)∈closure (D true):=by
    by_cases h:x.1∈M
    · rw [hc.region_closure hM true]
      exact Or.inr h
    · have H:(x:V)∈sphere (0:V) 1\M:=⟨x.property,h⟩
      rw [←YauGap.Separation.region_union M c] at H
      exact subset_closure (H.resolve_left hx)
  have hM1:ContinuousOn (fun x:S=>F false x) E:=
    (hF false).comp continuous_subtypeVal.continuousOn hFalse
  have hM2:ContinuousOn (fun x:S=>F true x) Eᶜ:=
    (hF true).comp continuous_subtypeVal.continuousOn hTrue
  have hmeas:Measurable (E.piecewise (fun x:S=>F false x) (fun x:S=>F true x)):=
    hM1.measurable_piecewise hM2 hE
  have he:(fun x:S=>glueSphereRegions M c F x)=E.piecewise (fun x:S=>F false x) (fun x:S=>F true x):=by
    funext x
    by_cases hx:x∈E
    · have hx':(x:V)∈YauGap.Separation.region M c false:=hx
      rw [piecewise_eq_of_mem E _ _ hx,glueSphereRegions,piecewise_eq_of_mem _ _ _ hx']
    · have hx':(x:V)∉YauGap.Separation.region M c false:=hx
      rw [piecewise_eq_of_notMem E _ _ hx,glueSphereRegions,piecewise_eq_of_notMem _ _ _ hx']
  refine ⟨he.symm ▸ hmeas,?_⟩
  have hC(s:Bool):IsCompact (closure (D s)):=(isCompact_sphere _ _).of_isClosed_subset isClosed_closure (hSub s)
  obtain ⟨A,hA⟩:=(hC false).bddAbove_image (f:=fun q=>‖F false q‖) (hF false).norm
  obtain ⟨B,hB⟩:=(hC true).bddAbove_image (f:=fun q=>‖F true q‖) (hF true).norm
  refine ⟨max 0 (max A B),le_max_left _ _,?_⟩
  intro x
  rw [show glueSphereRegions M c F (x:V)=(E.piecewise (fun q:S=>F false q) (fun q:S=>F true q)) x from congrFun he x]
  by_cases hx:x∈E
  · rw [piecewise_eq_of_mem E _ _ hx]
    exact (hA (mem_image_of_mem _ (hFalse x hx))).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [piecewise_eq_of_notMem E _ _ hx]
    exact (hB (mem_image_of_mem _ (hTrue x hx))).trans ((le_max_right _ _).trans (le_max_right _ _))

end YauGap.Rotation
