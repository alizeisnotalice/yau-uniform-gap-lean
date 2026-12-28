module
public import YauGap.Limit.ActualPoissonH1
public import YauGap.Limit.ActualIncrementDivergence

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

def actualPoissonH1TN (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    (B:graphClosure hM):Lp (CovariantTensor n) 2 ρ:=
  normalizedVolumeL2 (actualPoissonH1T hM hc hn B)

def actualPoissonH1PN (hM:Hypersurface M)(B:graphClosure hM):Lp V 2 ρ:=
  normalizedVolumeL2 (sphereGradientVolume n (spherePoissonJet hM B.val.fst))

def actualPoissonH1JN (hM:Hypersurface M)(B:graphClosure hM):Lp V 2 (sphericalSurfaceMeasure M):=
  normalizedSurfaceL2 hM B.val.snd

theorem actualPoissonH1_fields_tendsto
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    (B:graphClosure hM){b:ℕ→V→ℝ}(hb:∀j,ContDiff ℝ ∞ (b j))
    (hv:Tendsto (fun j=>surfaceL2 hM (b j) (hb j).continuous) atTop (𝓝 B.val.fst))
    (hJ:Tendsto (fun j=>surfaceGradientL2 hM (b j) ((hb j).of_le (by simp))) atTop (𝓝 B.val.snd)):
    Tendsto (fun j=>actualCanonicalTensorN hM hc hn (b j) (hb j)) atTop (𝓝 (actualPoissonH1TN hM hc hn B)) ∧
    Tendsto (fun j=>actualCanonicalPN hM (b j) (hb j)) atTop (𝓝 (actualPoissonH1PN hM B)) ∧
    Tendsto (fun j=>actualCanonicalJN hM (b j) (hb j)) atTop (𝓝 (actualPoissonH1JN hM B)):=by
  exact ⟨(normalizedVolumeL2_continuous.tendsto _).comp (actualPoissonH1T_tendsto hM hc hn B hb hv hJ),
    (normalizedVolumeL2_continuous.tendsto _).comp (((sphereGradientVolume n).continuous.tendsto _).comp
      (((spherePoissonJet hM).continuous.tendsto _).comp hv)),
    ((normalizedSurfaceL2_continuous hM).tendsto _).comp hJ⟩

/-- Volume and surface weak terms on the actual closed H¹ graph, including
the original normalized surface derivative rather than a volume trace. -/
theorem actualPoissonH1_column_weak_split
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    (B:graphClosure hM){φ:V→ℝ}(hφ:ContDiff ℝ ∞ φ)(e:V):
    let T:=actualPoissonH1TN hM hc hn B
    let p:=actualPoissonH1PN hM B
    let J:=actualPoissonH1JN hM B;
    (∫x:S,⟪actualTensorColumnCLM e (T x),roundGradient φ x⟫_ℝ∂ρ)=
      (∫x:S,φ x*⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (T x)∂ρ)-
        (n:ℝ)*(∫x:S,φ x*⟪p x,e⟫_ℝ∂ρ)+
      ∫x:S,φ x*⟪J x,e⟫_ℝ∂sphericalSurfaceMeasure M:=by
  letI:IsFiniteMeasure (sphericalSurfaceMeasure M):=sphericalSurfaceMeasure_finite hM
  obtain ⟨b,hb,hv,hJ⟩:=actualH1_approximation hM B
  obtain ⟨hTN,hPN,hJN⟩:=actualPoissonH1_fields_tendsto hM hc hn B hb hv hJ
  let Tf(j:ℕ):=actualCanonicalTensorN hM hc hn (b j) (hb j)
  let pf(j:ℕ):=actualCanonicalPN hM (b j) (hb j)
  let Jf(j:ℕ):=actualCanonicalJN hM (b j) (hb j)
  let T:=actualPoissonH1TN hM hc hn B
  let p:=actualPoissonH1PN hM B
  let J:=actualPoissonH1JN hM B
  let g(x:S):V:=roundGradient φ x
  let ψ(x:S):ℝ:=φ x*⟪(x:V),e⟫_ℝ
  let φs(x:S):ℝ:=φ x
  have hg:MemLp g 2 ρ:=actual_normalized_test_memLp ((continuous_roundGradient (hφ.of_le (by simp))).comp continuous_subtypeVal)
  have hψ:MemLp ψ 2 ρ:=actual_normalized_test_memLp ((hφ.continuous.comp continuous_subtypeVal).mul
    (continuous_subtypeVal.inner continuous_const))
  have hφv:MemLp φs 2 ρ:=actual_normalized_test_memLp (hφ.continuous.comp continuous_subtypeVal)
  have hφm:MemLp φs 2 (sphericalSurfaceMeasure M):=actual_normalized_test_memLp (hφ.continuous.comp continuous_subtypeVal)
  have hA:=actualL2_mapped_pair_tendsto (actualTensorColumnCLM e) hg hTN
  have hK:=actualL2_mapped_pair_tendsto (actualTensorTraceCLM n) hψ hTN
  have hP:=actualL2_mapped_pair_tendsto (innerSL ℝ e) hφv hPN
  have hZ:=actualL2_mapped_pair_tendsto (innerSL ℝ e) hφm hJN
  have hEqK(U:Lp (CovariantTensor n) 2 ρ):
      (∫x:S,⟪actualTensorTraceCLM n (U x),ψ x⟫_ℝ∂ρ)=
      ∫x:S,φ x*⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)∂ρ:=by
    apply integral_congr_ae
    exact ae_of_all _ fun _=>by dsimp only;rw [Real.inner_apply];dsimp [ψ];ring
  have hEqP {μ:Measure S}(U:Lp V 2 μ):
      (∫x:S,⟪innerSL ℝ e (U x),φs x⟫_ℝ∂μ)=∫x:S,φ x*⟪U x,e⟫_ℝ∂μ:=by
    apply integral_congr_ae
    exact ae_of_all _ fun x=>by dsimp only;rw [Real.inner_apply];change ⟪e,U x⟫_ℝ*φ x=_;rw [real_inner_comm e _,mul_comm]
  have hTest(j:ℕ):(∫x:S,⟪actualTensorColumnCLM e (Tf j x),g x⟫_ℝ∂ρ)=
      (∫x:S,⟪actualTensorTraceCLM n (Tf j x),ψ x⟫_ℝ∂ρ)-
      (n:ℝ)*(∫x:S,⟪innerSL ℝ e (pf j x),φs x⟫_ℝ∂ρ)+
      ∫x:S,⟪innerSL ℝ e (Jf j x),φs x⟫_ℝ∂sphericalSurfaceMeasure M:=by
    rw [hEqK,hEqP,hEqP]
    have hE:(∫x:S,φ x*⟪Jf j x,e⟫_ℝ∂sphericalSurfaceMeasure M)=
      ∫x:S,φ x*⟪physicalSurfaceGradient M (b j) x,e⟫_ℝ∂sphericalSurfaceMeasure M:=by
      apply integral_congr_ae
      filter_upwards [actualCanonicalJN_ae hM (b j) (hb j)] with x hx
      change φ x*⟪actualCanonicalJN hM (b j) (hb j) x,e⟫_ℝ=_
      rw [hx]
    rw [hE]
    exact actual_canonical_poisson_column_weak_split hM hc hn (hb j) hφ e
  have hCombined:=(hK.sub (hP.const_mul (n:ℝ))).add hZ
  have hh:=tendsto_nhds_unique hA (hCombined.congr' (Eventually.of_forall fun j=>(hTest j).symm))
  change (∫x:S,⟪actualTensorColumnCLM e (T x),g x⟫_ℝ∂ρ)=
    (∫x:S,⟪actualTensorTraceCLM n (T x),ψ x⟫_ℝ∂ρ)-
    (n:ℝ)*(∫x:S,⟪innerSL ℝ e (p x),φs x⟫_ℝ∂ρ)+
    ∫x:S,⟪innerSL ℝ e (J x),φs x⟫_ℝ∂sphericalSurfaceMeasure M at hh
  rwa [hEqK,hEqP,hEqP] at hh

end YauGap.Limit
