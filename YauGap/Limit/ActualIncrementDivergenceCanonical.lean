module
public import YauGap.Limit.ActualIncrementDivergencePairing
public import YauGap.Limit.ActualIncrementDivergenceSmooth

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

theorem actualL2_mapped_pair_integrable {X H F:Type*}[MeasurableSpace X]
    [NormedAddCommGroup H][InnerProductSpace ℝ H][NormedAddCommGroup F][InnerProductSpace ℝ F]
    {μ:Measure X}(A:H→L[ℝ]F)(u:Lp H 2 μ){g:X→F}(hg:MemLp g 2 μ):
    Integrable (fun x=>⟪A (u x),g x⟫_ℝ) μ:=by
  refine (L2.integrable_inner (𝕜:=ℝ) (A.compLpL 2 μ u) (hg.toLp g)).congr ?_
  filter_upwards [A.coeFn_compLpL u,hg.coeFn_toLp] with x h1 h2
  rw [h1,h2]

def actualCanonicalTensorN (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    (b:V→ℝ)(hb:ContDiff ℝ ∞ b):Lp (CovariantTensor n) 2 ρ:=
  normalizedVolumeL2 (actualCanonicalPoissonT hM hc hn b hb)

def actualCanonicalPN (hM:Hypersurface M)(b:V→ℝ)(hb:ContDiff ℝ ∞ b):Lp V 2 ρ:=
  normalizedVolumeL2 (sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM b hb.continuous)))

def actualCanonicalJN (hM:Hypersurface M)(b:V→ℝ)(hb:ContDiff ℝ ∞ b):Lp V 2 (sphericalSurfaceMeasure M):=
  normalizedSurfaceL2 hM (surfaceGradientL2 hM b (hb.of_le (by simp)))

theorem actualCanonicalJN_ae (hM:Hypersurface M)(b:V→ℝ)(hb:ContDiff ℝ ∞ b):
    (actualCanonicalJN hM b hb:S→V)=ᵐ[sphericalSurfaceMeasure M] physicalSurfaceGradient M b:=by
  refine (normalizedSurfaceL2_ae hM _).trans ?_
  refine (normalizedPullback_transfer measurable_subtypeVal (sphericalSurfaceMeasure_map hM)
    (surfaceGradientL2_ae hM b (hb.of_le (by simp)))).trans ?_
  filter_upwards [sphericalSurfaceMeasure_ae hM] with x hx
  simp [physicalSurfaceGradient,hx]

/-- The ambient weak column equation for the canonical compensated regular
Hessian at an arbitrary smooth charge. It uses the actual strong profile
sequence and fixed L² tests, not a smoothness assertion for the limit. -/
theorem actual_canonical_poisson_column_weak_split
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b){φ:V→ℝ}(hφ:ContDiff ℝ ∞ φ)(e:V):
    let T:=actualCanonicalTensorN hM hc hn b hb
    let p:=actualCanonicalPN hM b hb
    (∫x:S,⟪actualTensorColumnCLM e (T x),roundGradient φ x⟫_ℝ∂ρ)=
      (∫x:S,φ x*⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (T x)∂ρ)-
        (n:ℝ)*(∫x:S,φ x*⟪p x,e⟫_ℝ∂ρ)+
      ∫x:S,φ x*⟪physicalSurfaceGradient M b x,e⟫_ℝ∂sphericalSurfaceMeasure M:=by
  letI:IsFiniteMeasure (sphericalSurfaceMeasure M):=sphericalSurfaceMeasure_finite hM
  let T:=actualCanonicalTensorN hM hc hn b hb
  let p:=actualCanonicalPN hM b hb
  let J:=actualCanonicalJN hM b hb
  obtain ⟨F,_,hJ,hP,hT⟩:=actualCanonicalPoissonT_approx hM hc hn hb
  have hTN:Tendsto (fun j=>(F j).TNormalized hM hc) atTop (𝓝 T):=
    (normalizedVolumeL2_continuous.tendsto _).comp hT
  have hPN:Tendsto (fun j=>(F j).pNormalized hM hc) atTop (𝓝 p):=
    (normalizedVolumeL2_continuous.tendsto _).comp hP
  have hJN:Tendsto (fun j=>(F j).JNormalized hM) atTop (𝓝 J):=
    ((normalizedSurfaceL2_continuous hM).tendsto _).comp hJ
  let g(x:S):V:=roundGradient φ x
  let ψ(x:S):ℝ:=φ x*⟪(x:V),e⟫_ℝ
  let φs(x:S):ℝ:=φ x
  have hg:MemLp g 2 ρ:=actual_normalized_test_memLp ((continuous_roundGradient (hφ.of_le (by simp))).comp continuous_subtypeVal)
  have hψ:MemLp ψ 2 ρ:=actual_normalized_test_memLp ((hφ.continuous.comp continuous_subtypeVal).mul
    (continuous_subtypeVal.inner continuous_const))
  have hφv:MemLp φs 2 ρ:=actual_normalized_test_memLp (hφ.continuous.comp continuous_subtypeVal)
  have hφm:MemLp φs 2 (sphericalSurfaceMeasure M):=actual_normalized_test_memLp (hφ.continuous.comp continuous_subtypeVal)
  let A(j:ℕ):ℝ:=∫x:S,⟪actualTensorColumnCLM e ((F j).TNormalized hM hc x),g x⟫_ℝ∂ρ
  let K(j:ℕ):ℝ:=∫x:S,⟪actualTensorTraceCLM n ((F j).TNormalized hM hc x),ψ x⟫_ℝ∂ρ
  let P(j:ℕ):ℝ:=∫x:S,⟪innerSL ℝ e ((F j).pNormalized hM hc x),φs x⟫_ℝ∂ρ
  let Z(j:ℕ):ℝ:=∫x:S,⟪innerSL ℝ e ((F j).JNormalized hM x),φs x⟫_ℝ∂sphericalSurfaceMeasure M
  have hA:=actualL2_mapped_pair_tendsto (actualTensorColumnCLM e) hg hTN
  have hK:=actualL2_mapped_pair_tendsto (actualTensorTraceCLM n) hψ hTN
  have hPV:=actualL2_mapped_pair_tendsto (innerSL ℝ e) hφv hPN
  have hZ:=actualL2_mapped_pair_tendsto (innerSL ℝ e) hφm hJN
  have hTest(j:ℕ):A j=K j-(n:ℝ)*P j+Z j:=by
    let t(x:S):B:=poissonTensorField M c (F j).f x
    let v(x:S):V:=poissonVectorField M c (F j).f x
    let z(x:S):V:=physicalSurfaceGradient M (F j).b x
    have heA:A j=∫x:S,⟪t x e,g x⟫_ℝ∂ρ:=by
      apply integral_congr_ae
      filter_upwards [(F j).TNormalized_ae hM hc] with x hx
      change ⟪actualTensorColumnCLM e ((F j).TNormalized hM hc x),g x⟫_ℝ=_
      rw [hx,actualTensorColumnCLM_coords]
    have heK:K j=∫x:S,φ x*⟪(x:V),e⟫_ℝ*traceCLM n (t x)∂ρ:=by
      apply integral_congr_ae
      filter_upwards [(F j).TNormalized_ae hM hc] with x hx
      change ⟪actualTensorTraceCLM n ((F j).TNormalized hM hc x),ψ x⟫_ℝ=_
      rw [hx,actualTensorTraceCLM_coords,Real.inner_apply]
      dsimp [ψ,t];ring
    have heP:P j=∫x:S,φ x*⟪v x,e⟫_ℝ∂ρ:=by
      apply integral_congr_ae
      filter_upwards [(F j).pNormalized_ae hM hc] with x hx
      change ⟪innerSL ℝ e ((F j).pNormalized hM hc x),φs x⟫_ℝ=_
      rw [hx,Real.inner_apply]
      change ⟪e,v x⟫_ℝ * φ x=_
      rw [real_inner_comm e _,mul_comm]
    have heZ:Z j=∫x:S,φ x*⟪z x,e⟫_ℝ∂sphericalSurfaceMeasure M:=by
      apply integral_congr_ae
      filter_upwards [(F j).JNormalized_ae hM] with x hx
      change ⟪innerSL ℝ e ((F j).JNormalized hM x),φs x⟫_ℝ=_
      rw [hx,Real.inner_apply]
      change ⟪e,z x⟫_ℝ * φ x=_
      rw [real_inner_comm e _,mul_comm]
    have hKi:Integrable (fun x:S=>φ x*⟪(x:V),e⟫_ℝ*traceCLM n (t x)) ρ:=by
      refine (actualL2_mapped_pair_integrable (actualTensorTraceCLM n) ((F j).TNormalized hM hc) hψ).congr ?_
      filter_upwards [(F j).TNormalized_ae hM hc] with x hx
      change ⟪actualTensorTraceCLM n ((F j).TNormalized hM hc x),ψ x⟫_ℝ=_
      rw [hx,actualTensorTraceCLM_coords,Real.inner_apply];dsimp [ψ,t];ring
    have hPi:Integrable (fun x:S=>φ x*⟪v x,e⟫_ℝ) ρ:=by
      refine (actualL2_mapped_pair_integrable (innerSL ℝ e) ((F j).pNormalized hM hc) hφv).congr ?_
      filter_upwards [(F j).pNormalized_ae hM hc] with x hx
      change ⟪innerSL ℝ e ((F j).pNormalized hM hc x),φs x⟫_ℝ=_
      rw [hx,Real.inner_apply]; change ⟪e,v x⟫_ℝ * φ x=_;rw [real_inner_comm e _,mul_comm]
    rw [heA,heK,heP,heZ]
    have hs:=actual_smooth_poisson_column_weak hM hc (F j) hφ e
    change _=(∫x:S,φ x*(⟪(x:V),e⟫_ℝ*traceCLM n (t x)-(n:ℝ)*⟪v x,e⟫_ℝ)∂ρ)+_ at hs
    have hEq:(fun x:S=>φ x*(⟪(x:V),e⟫_ℝ*traceCLM n (t x)-(n:ℝ)*⟪v x,e⟫_ℝ))=
      (fun x:S=>φ x*⟪(x:V),e⟫_ℝ*traceCLM n (t x)-(n:ℝ)*(φ x*⟪v x,e⟫_ℝ)):=by funext x;ring
    rw [hEq,integral_sub hKi (hPi.const_mul _),integral_const_mul] at hs
    exact hs
  have hCombined:=(hK.sub (hPV.const_mul (n:ℝ))).add hZ
  have hh:=tendsto_nhds_unique hA (hCombined.congr' (Eventually.of_forall fun j=>(hTest j).symm))
  change (∫x:S,⟪actualTensorColumnCLM e (T x),g x⟫_ℝ∂ρ)=
    (∫x:S,⟪actualTensorTraceCLM n (T x),ψ x⟫_ℝ∂ρ)-
    (n:ℝ)*(∫x:S,⟪innerSL ℝ e (p x),φs x⟫_ℝ∂ρ)+
    ∫x:S,⟪innerSL ℝ e (J x),φs x⟫_ℝ∂sphericalSurfaceMeasure M at hh
  have hEqK:(∫x:S,⟪actualTensorTraceCLM n (T x),ψ x⟫_ℝ∂ρ)=
    ∫x:S,φ x*⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (T x)∂ρ:=by
    apply integral_congr_ae;exact ae_of_all _ fun _=>by dsimp only; rw [Real.inner_apply];dsimp [ψ];ring
  have hEqP:(∫x:S,⟪innerSL ℝ e (p x),φs x⟫_ℝ∂ρ)=∫x:S,φ x*⟪p x,e⟫_ℝ∂ρ:=by
    apply integral_congr_ae;exact ae_of_all _ fun x=>by dsimp only; rw [Real.inner_apply];change ⟪e,p x⟫_ℝ * φ x=_;rw [real_inner_comm e _,mul_comm]
  have hEqJ:(∫x:S,⟪innerSL ℝ e (J x),φs x⟫_ℝ∂sphericalSurfaceMeasure M)=
    ∫x:S,φ x*⟪physicalSurfaceGradient M b x,e⟫_ℝ∂sphericalSurfaceMeasure M:=by
    apply integral_congr_ae
    filter_upwards [actualCanonicalJN_ae hM b hb] with x hx
    change ⟪innerSL ℝ e (J x),φs x⟫_ℝ=_
    rw [hx,Real.inner_apply]
    change ⟪e,physicalSurfaceGradient M b x⟫_ℝ * φ x=_
    rw [real_inner_comm e _,mul_comm]
  rwa [hEqK,hEqP,hEqJ] at hh

end YauGap.Limit
