module

public import YauGap.Sampling.VolumeWeightedMinimal
public import YauGap.Sampling.VolumeEnergyIntrinsic
public import YauGap.Limit.ChamberCollarCover

@[expose] public section

namespace YauGap.Sampling

open Filter MeasureTheory Metric Set YauGap.Geometry YauGap.Separation YauGap.Harmonic
open scoped ContDiff ENNReal InnerProductSpace Topology

variable {n : ℕ} {M : Set (E (n+2))} {sides : Round n→Bool}

theorem local_glued_sphere_gradient (hM : Hypersurface M)
    (hc : GlobalSides (wall M) sides) (B : Bool→E (n+2)→ℝ)
    (hB : ∀ s,ContDiff ℝ ∞ (B s)) (Z₀ : E (n+2)→ℝ)
    (hZ : EqOn Z₀ (glueSphereRegions M sides B) (sphere 0 1))
    (hd : ∀ᵐ x ∂samplingSphereVolume (n+1), DifferentiableAt ℝ Z₀ x.1) :
    ∀ᵐ x ∂samplingSphereVolume (n+1),
      sphereVolumeGradient Z₀ x.1=glueSphereRegions M sides (roundGradient ∘ B) x.1 := by
  have hAway : ∀ᵐ (x : sphere (0:E (n+2)) 1) ∂samplingSphereVolume (n+1),x.1∉M :=
    measure_eq_zero_iff_ae_notMem.mp (samplingSphereVolume_hypersurface_preimage_eq_zero hM)
  filter_upwards [hd,hAway] with x hx hxM
  have hxS : ‖x.1‖=1 := by simpa only [mem_sphere,dist_zero_right] using x.2
  have hx' : x.1∈region M sides false ∪ region M sides true := by
    rw [region_union]
    exact ⟨x.2,hxM⟩
  obtain ⟨s,hs⟩ : ∃ s,x.1∈region M sides s := by
    rcases hx' with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨O,hO,hEq⟩ := YauGap.Extension.region_rel_open hc hM s
  have hOx : x.1∈O := (hEq ▸ hs).2
  have hNear : ∀ᶠ y in 𝓝 x.1, ‖y‖=1→ Z₀ y=B s y := by
    filter_upwards [hO.mem_nhds hOx] with y hy hys
    have hReg : y∈region M sides s := hEq.symm ▸ ⟨hys,hy⟩
    exact (hZ (mem_sphere_zero_iff_norm.mpr hys)).trans (eqOn_glueSphereRegions B s hReg)
  rw [sphereVolumeGradient_eq_of_eventuallyEq_on_sphere x.1 hxS _ _ hx
    ((hB s).differentiable (by simp) x.1) hNear,eqOn_glueSphereRegions (roundGradient ∘ B) s hs]
  rfl

/-- The literal weighted volume bound for actual common-trace glued smooth
chamber functions, with the actual one-sided ambient spherical gradient and
actual pointwise interface trace. There is no ambient-a.e. identification of
the trace; the common trace is used directly on M. -/
theorem exists_weighted_volume_cost_glued_chambers (n : ℕ) (hn : 0<n) :
    ∃ d₀ K : ℝ, 0<d₀ ∧ d₀≤1/3 ∧ 0≤K ∧
    ∀ d : ℝ,0<d→d≤d₀→
    ∀ {M : Set (E (n+2))} (hM : Hypersurface M)
      {sides : Round n→Bool} (hc : GlobalSides (wall M) sides)
      (c : ℝ≥0∞) (hfin : c≠(⊤:ℝ≥0∞)) (σ : ℝ) (hσ : 0<σ)
      (B : Bool→E (n+2)→ℝ) (hB : ∀ s,ContDiff ℝ ∞ (B s))
      (hTrace : EqOn (B false) (B true) M),
      let μ := volumeSphereTraceMeasure M c
      let z : sphere (0:E (n+2)) 1→ℝ := fun x=>glueSphereRegions M sides B x.1
      IntegrableOn (fun x=>z x^2/densityRadius μ n σ d x^2)
        {x | densityRadius μ n σ d x<d/4} (samplingSphereVolume (n+1)) ∧
      σ*(∫ x in {x | densityRadius μ n σ d x<d/4},
        z x^2/densityRadius μ n σ d x^2 ∂samplingSphereVolume (n+1))≤
      K*(σ*(∫ x,‖glueSphereRegions M sides (roundGradient∘B) x.1‖^2 ∂samplingSphereVolume (n+1))+
        (∫ x,z x^2 ∂μ)+(∫ x,‖surfaceGradient M (B true) x‖^2 ∂(c • surfaceMeasure M))) := by
  classical
  obtain ⟨d₀,K,hd₀,hs,hK,hvol⟩:=exists_weighted_volume_cost_minimal n hn
  refine ⟨d₀,K,hd₀,hs,hK,?_⟩
  intro d hd hds M hM sides hc c hfin σ hσ B hB hTrace
  let z : sphere (0:E (n+2)) 1→ℝ := fun x=>glueSphereRegions M sides B x.1
  have hzm : Measurable z :=
    (((hB false).continuous.measurable.piecewise (hc.region_measurable hM false)
      (hB true).continuous.measurable).comp measurable_subtypeVal)
  obtain ⟨O,Y,a,b,hO,hCov,hY,ha,hb,hCommon,hRep,hI⟩ :=
    YauGap.Limit.exists_actualChamberCollarCover hM hc B hB hTrace
  have hsphere : unitSphere n=sphere (0:E (n+2)) 1 := unitSphere_eq_sphere
  have hCov' : (sphere (0:E (n+2)) 1)⊆⋃ i,O i := hsphere ▸ hCov
  have hRe (i : unitSphere n) (x : sphere (0:E (n+2)) 1) (hx : x.1∈O i) :
      z x=volumePiecewiseTrace (a i) (b i) (Y i x.1) :=
    hRep i ⟨x.1,hsphere.symm ▸ x.2⟩ hx
  have hIn (i : unitSphere n) (x : sphere (0:E (n+2)) 1) (hx : x.1∈O i) :
      (x.1∈M ↔ (Y i x.1).2=0) :=
    hI i ⟨x.1,hsphere.symm ▸ x.2⟩ hx
  obtain ⟨Z₀,f,hf,hValue,hDiff,hF,hInt,hBound⟩ :=
    hvol d hd hds hM c hfin σ hσ z hzm O hO hCov' Y hY a b ha hb hCommon hRe hIn
  have hZ : EqOn Z₀ (glueSphereRegions M sides B) (sphere 0 1) :=
    fun x hx=>hValue ⟨x,hx⟩
  have hGrad := local_glued_sphere_gradient hM hc B hB Z₀ hZ hDiff
  have hEnergy : (∫ x,‖sphereVolumeGradient Z₀ x.1‖^2 ∂samplingSphereVolume (n+1))=
      ∫ x,‖glueSphereRegions M sides (roundGradient∘B) x.1‖^2 ∂samplingSphereVolume (n+1) :=
    integral_congr_ae (hGrad.mono fun x hx=>by dsimp only; rw [hx])
  have hEq : EqOn f (B true) M := by
    intro x hx
    rw [hF ⟨x,hx⟩]
    change glueSphereRegions M sides B x=B true x
    rw [glueSphereRegions,piecewise_eq_of_notMem _ _ _ (fun h=> (region_subset M sides false h).2 hx)]
  have hTraceEnergy := volumeTraceEnergy_congr hM c f (B true)
    (hf.differentiable (by simp)) ((hB true).differentiable (by simp)) hEq
  rw [hEnergy,hTraceEnergy] at hBound
  exact ⟨hInt,hBound⟩

end YauGap.Sampling
