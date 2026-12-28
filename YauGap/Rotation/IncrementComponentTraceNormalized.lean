module
public import YauGap.Rotation.IncrementFixedComponentReceiver
public import YauGap.Rotation.IncrementFirstOrderPairs
public import YauGap.Rotation.ExponentialPhysicalMeasure

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
set_option maxHeartbeats 1800000

theorem increment_component_trace_normalized (n:ℕ):
    ∃ D:ℝ,0<D∧∀ {M:Set (LocalAmbient n)}(hM:Hypersurface M){P:Set (LocalAmbient n)}
      (hP:MeasurableSet P)(hPM:P⊆M){t κ C:ℝ},0<t→t≤1/8→0≤κ→0≤C→
      (∀q∈P,∀s,0<s→s≤6*t→surfaceMeasure M (ball q s)≤ENNReal.ofReal (κ*s^n))→
      ∀ (b:SmoothSphereTests n)(c:ℝ),IncrementComponentTest t C b c→
      ∀ v:LocalAmbient n,‖v‖≤1→
      let φ:=incrementScalarDivTest b.val v
      let m:=(sphericalSurfaceMeasure M).restrict (Subtype.val ⁻¹' P)
      (∫x:RoundSphere n,‖roundGradient b.val x‖^2∂sphericalProbability (LocalAmbient n))≤D*(1+C)*t^2∧
      (∫x:RoundSphere n,(φ x)^2∂sphericalProbability (LocalAmbient n))≤D*(1+C)*t^2∧
      (∫x:RoundSphere n,‖roundGradient b.val x‖^2∂m)≤D*(1+C)*κ*t∧
      (∫x:RoundSphere n,(φ x)^2∂m)≤D*(1+C)*κ*t:=by
  obtain ⟨D₀,hD₀,hTr⟩:=increment_test_trace n
  let W:=Measure.real (roundVolume n) univ
  let E:=1+W
  let D:=W⁻¹*(1+D₀*E)
  have hW:0<W:=roundVolume_mass_pos n
  have hE:1≤E:=by dsimp[E];linarith
  have hE':W≤E:=by dsimp[E];linarith
  have hD:0<D:=by dsimp[D];positivity
  refine ⟨D,hD,?_⟩
  intro M hM P hP hPM t κ C ht hsmall hκ hC hGrowth b c hb v hv
  dsimp only
  let φ:=incrementScalarDivTest b.val v
  let m:=(sphericalSurfaceMeasure M).restrict (Subtype.val ⁻¹' P)
  have hφ:=increment_scalarDivTest_smooth b.property v
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hPS:P⊆unitSphere n:=fun q hq=>hM.2.2.1 q (hPM hq)
  have hKE:C*t^2≤C*t^2*E:=by exact le_mul_of_one_le_right (by positivity) hE
  obtain ⟨hV,hG,hT,hS⟩:=hTr hP MeasurableSet.univ hPS (surfaceMeasure M)
    ht hsmall hκ hC (by positivity:0≤E) (fun _ _=>subset_univ _) hGrowth b.property v hv
    (hb.grad.trans hKE) (by simpa only [Real.norm_eq_abs,sq_abs] using hb.value.trans hKE)
    (hb.jet.trans (mul_le_mul_of_nonneg_left hE' (by norm_num)))
  have hR:(∫x:RoundSphere n,‖roundGradient b.val x‖^2∂sphericalProbability (LocalAmbient n))=
      W⁻¹*(∫q,‖roundGradient b.val q‖^2∂sphereVolume n):=
    integral_roundProbability_ambient (fun q:LocalAmbient n=>‖roundGradient b.val q‖^2)
      ((continuous_roundGradient ((SmoothSphereTests.smooth b).of_le (by simp))).norm.pow 2).measurable
  have hF:(∫x:RoundSphere n,(φ x)^2∂sphericalProbability (LocalAmbient n))=
      W⁻¹*(∫q,(φ q)^2∂sphereVolume n):=
    integral_roundProbability_ambient (fun q:LocalAmbient n=>(φ q)^2) (hφ.continuous.pow 2).measurable
  have hMmap:m.map Subtype.val=(roundVolume n univ)⁻¹ • (surfaceMeasure M).restrict P:=by
    dsimp[m]
    rw [←Measure.restrict_map measurable_subtypeVal hP, sphericalSurfaceMeasure_map hM,Measure.restrict_smul]
  have hI(f:LocalAmbient n→ℝ)(hf:Measurable f):
      (∫x:RoundSphere n,f x∂m)=W⁻¹*(∫q in P,f q∂surfaceMeasure M):=by
    have h:=integral_map (μ:=m) measurable_subtypeVal.aemeasurable hf.aestronglyMeasurable
    rw [hMmap,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul] at h
    exact h.symm
  have hDD:W⁻¹*(D₀*E)≤D:=by
    dsimp[D]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) (inv_nonneg.mpr hW.le)
  have hDC:W⁻¹≤D:=by
    dsimp[D];have h0:0≤D₀*E:=by positivity
    exact le_mul_of_one_le_right (inv_nonneg.mpr hW.le) (by linarith)
  have hCV:C≤1+C:=by linarith
  have hVE:(∫q,(φ q)^2∂sphereVolume n)≤D₀*(1+C)*t^2*E:=by
    simpa only [φ,Real.norm_eq_abs,sq_abs] using hV
  have hSE:(∫q in P,(φ q)^2∂surfaceMeasure M)≤D₀*(1+C)*κ*t*E:=by
    simpa only [φ,Real.norm_eq_abs,sq_abs] using hS
  refine ⟨?_,?_,?_,?_⟩
  · rw [hR]
    exact (mul_le_mul_of_nonneg_left hb.grad (inv_nonneg.mpr hW.le)).trans (by
      calc
        _=(W⁻¹*C)*t^2:=by ring
        _≤(D*(1+C))*t^2:=by gcongr)
  · rw [hF]
    exact (mul_le_mul_of_nonneg_left hVE (inv_nonneg.mpr hW.le)).trans (by
      calc
        _=(W⁻¹*(D₀*E))*(1+C)*t^2:=by ring
        _≤D*(1+C)*t^2:=by gcongr)
  · rw [hI (fun q=>‖roundGradient b.val q‖^2) ((continuous_roundGradient ((SmoothSphereTests.smooth b).of_le (by simp))).norm.pow 2).measurable]
    exact (mul_le_mul_of_nonneg_left hT (inv_nonneg.mpr hW.le)).trans (by
      calc
        _=(W⁻¹*(D₀*E))*(1+C)*κ*t:=by ring
        _≤D*(1+C)*κ*t:=by gcongr)
  · rw [hI (fun q=>(φ q)^2) (hφ.continuous.pow 2).measurable]
    exact (mul_le_mul_of_nonneg_left hSE (inv_nonneg.mpr hW.le)).trans (by
      calc
        _=(W⁻¹*(D₀*E))*(1+C)*κ*t:=by ring
        _≤D*(1+C)*κ*t:=by gcongr)

end YauGap.Rotation
