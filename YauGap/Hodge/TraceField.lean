module

public import YauGap.Hodge.TraceDecomposition

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Resolvent

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)}

theorem continuousOn_surfaceTangent_apply (hM : Hypersurface M)
    {V : LocalAmbient n → LocalAmbient n} (hV : ContinuousOn V M) :
    ContinuousOn (fun q => surfaceTangent M q (V q)) M := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hG (i : Fin (n+2)) : gradient (fun q : LocalAmbient n => ⟪b i,q⟫_ℝ) = fun _ => b i := by
    funext q
    unfold gradient
    rw [show fderiv ℝ (fun q : LocalAmbient n => ⟪b i,q⟫_ℝ) q = innerSL ℝ (b i)
      from (innerSL ℝ (b i)).fderiv]
    exact (InnerProductSpace.toDual ℝ (LocalAmbient n)).symm_apply_apply (b i)
  have hP (i : Fin (n+2)) : ContinuousOn (fun q => surfaceTangent M q (b i)) M := by
    have h := continuousOn_surfaceGradient hM.2.2.2.1
      (show ContDiff ℝ 1 (fun q : LocalAmbient n => ⟪b i,q⟫_ℝ) from (innerSL ℝ (b i)).contDiff)
    change ContinuousOn (fun q => surfaceTangent M q (gradient (fun z => ⟪b i,z⟫_ℝ) q)) M at h
    rw [hG i] at h
    exact h
  have h := continuousOn_finsetSum (Finset.univ : Finset (Fin (n+2)))
    (fun i _ => by
      have hc : ContinuousOn (fun q => ⟪b i,V q⟫_ℝ) M := continuousOn_const.inner hV
      exact hc.smul (hP i) :
      ∀ i ∈ (Finset.univ : Finset (Fin (n+2))),
        ContinuousOn (fun q => ⟪b i,V q⟫_ℝ • surfaceTangent M q (b i)) M)
  refine h.congr ?_
  intro q _
  change surfaceTangent M q (V q) = ∑ i, ⟪b i,V q⟫_ℝ • surfaceTangent M q (b i)
  simp_rw [← map_smul]
  rw [← map_sum,b.sum_repr']

/-- Actual tangential trace of a smooth ambient vector field in the intrinsic L² space. -/
theorem memLp_surfaceTangentField (hM : Hypersurface M) (V : LocalAmbient n → LocalAmbient n)
    (hV : ContDiff ℝ ∞ V) :
    MemLp (fun q => surfaceTangent M q (traceRadialExtension V q)) 2 (surfaceMeasure M) := by
  let F := fun q => surfaceTangent M q (traceRadialExtension V q)
  have hc : ContinuousOn F M := continuousOn_surfaceTangent_apply hM (contDiff_traceRadialExtension hV).continuous.continuousOn
  have ha := (hc.aemeasurable (μ := surfaceMeasure M) hM.1.measurableSet).aestronglyMeasurable
  have ha' : AEStronglyMeasurable F (surfaceMeasure M) := by
    simpa only [surfaceMeasure, Measure.restrict_restrict_of_subset (Subset.rfl : M ⊆ M)] using ha
  have hi : Integrable (fun q => ‖F q‖^2) (surfaceMeasure M) :=
    surface_integrable_of_continuousOn hM (hc.norm.pow 2)
  exact (memLp_two_iff_integrable_sq_norm ha').mpr hi

def surfaceTangentFieldL2 (hM : Hypersurface M) (V : LocalAmbient n → LocalAmbient n)
    (hV : ContDiff ℝ ∞ V) : VectorL2 M :=
  (memLp_surfaceTangentField hM V hV).toLp (fun q => surfaceTangent M q (traceRadialExtension V q))

theorem surfaceTangentFieldL2_ae (hM : Hypersurface M) (V : LocalAmbient n → LocalAmbient n)
    (hV : ContDiff ℝ ∞ V) :
    (surfaceTangentFieldL2 hM V hV : LocalAmbient n → LocalAmbient n) =ᵐ[surfaceMeasure M]
      fun q => surfaceTangent M q (radialTangentField V q) := by
  have he : (surfaceTangentFieldL2 hM V hV : LocalAmbient n → LocalAmbient n) =ᵐ[surfaceMeasure M]
      fun q => surfaceTangent M q (traceRadialExtension V q) := (memLp_surfaceTangentField hM V hV).coeFn_toLp
  filter_upwards [he,ae_restrict_mem (μ := (μHE[n] : Measure (LocalAmbient n))) hM.1.measurableSet]
    with q hEq hq
  rw [hEq,(traceRadialExtension_eventuallyEq V (hM.2.2.1 q hq)).self_of_nhds]

theorem surfaceTangentFieldL2_sub (hM : Hypersurface M) {V W : LocalAmbient n → LocalAmbient n}
    (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    surfaceTangentFieldL2 hM (fun q => V q-W q) (hV.sub hW) =
      surfaceTangentFieldL2 hM V hV - surfaceTangentFieldL2 hM W hW := by
  apply Lp.ext
  filter_upwards [surfaceTangentFieldL2_ae hM _ (hV.sub hW),surfaceTangentFieldL2_ae hM V hV,
    surfaceTangentFieldL2_ae hM W hW,Lp.coeFn_sub (surfaceTangentFieldL2 hM V hV)
      (surfaceTangentFieldL2 hM W hW)] with q h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.sub_apply,h₂,h₃,radialTangentField_sub,map_sub]

theorem surfaceTangentFieldL2_gradient (hM : Hypersurface M) {f : LocalAmbient n → ℝ}
    (hf : ContDiff ℝ ∞ f) :
    surfaceTangentFieldL2 hM (gradient f) (smooth_gradient_contDiff hf) =
      surfaceGradientL2 hM f (hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)) := by
  apply Lp.ext
  filter_upwards [surfaceTangentFieldL2_ae hM _ (smooth_gradient_contDiff hf),
    surfaceGradientL2_ae hM f (hf.of_le (by simp : (1:ℕ∞ω) ≤ ∞)),
    ae_restrict_mem (μ := (μHE[n] : Measure (LocalAmbient n))) hM.1.measurableSet] with q h₁ h₂ hq
  rw [h₁,h₂,surfaceTangent_radialRoundGradient hM hq]


theorem surfaceTangentFieldL2_bound (hM : Hypersurface M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : LocalAmbient n → LocalAmbient n) (hV : ContDiff ℝ ∞ V),
      ‖surfaceTangentFieldL2 hM V hV‖ ≤ C*‖oneFormJetL2 V hV‖ := by
  obtain ⟨C,hCp,hCb⟩ := tangentComponent_trace_bound hM
  refine ⟨Real.sqrt (n+2)*C,by positivity,fun V hV => ?_⟩
  have hI (i : Fin (n+2)) : Integrable (fun x => (tangentComponent V i x)^2) (surfaceMeasure M) :=
    integrable_surface_of_continuous hM ((contDiff_tangentComponent hV i).continuous.pow 2)
  have hLE : ‖surfaceTangentFieldL2 hM V hV‖^2 ≤
      ∑ i : Fin (n+2), surfaceMass M (tangentComponent V i) := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    unfold surfaceMass
    rw [← integral_finsetSum _ (fun i _ => hI i)]
    apply integral_mono_ae (by
      exact (L2.integrable_inner (surfaceTangentFieldL2 hM V hV) (surfaceTangentFieldL2 hM V hV)))
      (integrable_finsetSum _ (fun i _ => hI i))
    filter_upwards [surfaceTangentFieldL2_ae hM V hV,
      ae_restrict_mem (μ := (μHE[n] : Measure (LocalAmbient n))) hM.1.measurableSet] with q hq hmem
    change ⟪surfaceTangentFieldL2 hM V hV q,surfaceTangentFieldL2 hM V hV q⟫_ℝ ≤
      ∑ i,(tangentComponent V i q)^2
    rw [hq,real_inner_self_eq_norm_sq]
    simp_rw [tangentComponent_eq V _ (hM.2.2.1 q hmem)]
    have he := (EuclideanSpace.basisFun (Fin (n+2)) ℝ).sum_sq_inner_right (radialTangentField V q)
    change (∑ i, ⟪coordinateVector i,radialTangentField V q⟫_ℝ^2) = _ at he
    rw [he]
    exact pow_le_pow_left₀ (norm_nonneg _) (surfaceTangent_norm_le hM hmem _) 2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  refine hLE.trans ?_
  have hh (i : Fin (n+2)) : surfaceMass M (tangentComponent V i) ≤
      C^2*‖oneFormJetL2 V hV‖^2 := by
    rw [← surfaceL2_norm_sq hM (contDiff_tangentComponent hV i).continuous]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hCb V hV i) 2
    rwa [mul_pow] at h
  calc
    _ ≤ ∑ _i : Fin (n+2), C^2*‖oneFormJetL2 V hV‖^2 := Finset.sum_le_sum fun i _ => hh i
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; push_cast; ring

/-- The coexact form has a strong projected trace on the actual interface,
and its sum with the intrinsic gradient of the potential is the original
form's projected trace. -/
theorem exists_hodge_decomposition_tangentialTrace {V : LocalAmbient n → LocalAmbient n}
    (hM : Hypersurface M) (hn : 0 < n) (hV : ContDiff ℝ ∞ V) :
    ∃ (p : sphereMeanZeroSpace n) (z : OneFormJetL2 n) (T : graphClosure hM) (η : VectorL2 M),
      z ∈ oneFormH1 n ∧
      sphereGradientVolume n p + oneFormValueL2 n z = oneFormValueL2 n (oneFormJetL2 V hV) ∧
      ‖z‖^2 ≤ ∫ q, exteriorEnergy V q ∂sphereVolume n ∧
      (∀ φ : LocalAmbient n → ℝ, ContDiff ℝ ∞ φ →
        (∫ q, ⟪roundGradient φ q, oneFormValueL2 n z q⟫_ℝ ∂sphereVolume n) = 0) ∧
      T.val.fst = sphereJetTrace hM p ∧ T.val.snd+η = surfaceTangentFieldL2 hM V hV ∧
      ∃ A : ℕ → SmoothSphereTests n,
        ∃ hW : ∀ j, ContDiff ℝ ∞ (fun q => V q-gradient (A j).val q),
          Tendsto (fun j => oneFormJetL2 (fun q => V q-gradient (A j).val q) (hW j)) atTop (𝓝 z) ∧
          Tendsto (fun j => surfaceTangentFieldL2 hM (fun q => V q-gradient (A j).val q) (hW j))
            atTop (𝓝 η) := by
  obtain ⟨p,z,T,hz,hDecomp,hNorm,hOrth,hTr,A,hW,hLim,_,hGraph⟩ :=
    exists_hodge_decomposition_trace hM hn hV
  let η := surfaceTangentFieldL2 hM V hV-T.val.snd
  refine ⟨p,z,T,η,hz,hDecomp,hNorm,hOrth,hTr,by dsimp [η]; abel,A,hW,hLim,?_⟩
  let S := fun j => centerSphereTest (A j).val (A j).property
  let X := fun j => smoothGraphVector hM (S j).val.val (S j).val.property
  let P := (WithLp.sndL 2 ℝ (ScalarL2 M) (VectorL2 M)).comp (graphClosure hM).subtypeL
  have hG := (P.continuous.tendsto T).comp hGraph
  have hη := (tendsto_const_nhds (x := surfaceTangentFieldL2 hM V hV)).sub hG
  refine hη.congr ?_
  intro j
  rw [surfaceTangentFieldL2_sub hM hV (smooth_gradient_contDiff (A j).property),
    surfaceTangentFieldL2_gradient hM (A j).property]
  change surfaceTangentFieldL2 hM V hV -
    surfaceGradientL2 hM (S j).val.val ((SmoothSphereTests.smooth (S j).val).of_le
      (by simp : (1:ℕ∞ω) ≤ ∞)) =
    surfaceTangentFieldL2 hM V hV - surfaceGradientL2 hM (A j).val
      ((A j).property.of_le (by simp : (1:ℕ∞ω) ≤ ∞))
  congr 1
  apply Lp.ext
  filter_upwards [surfaceGradientL2_ae hM (S j).val.val
    ((SmoothSphereTests.smooth (S j).val).of_le (by simp : (1:ℕ∞ω) ≤ ∞)),
    surfaceGradientL2_ae hM (A j).val ((A j).property.of_le (by simp : (1:ℕ∞ω) ≤ ∞))]
    with q h₁ h₂
  rw [h₁,h₂]
  exact surfaceGradient_sub_const (A j).val _ q

end

end YauGap.Hodge
