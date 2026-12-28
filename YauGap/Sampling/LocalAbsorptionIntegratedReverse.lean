module

public import YauGap.Sampling.LocalAbsorptionReverseDefect
public import YauGap.Sampling.LocalSphereAnnulusScale

@[expose] public section

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

theorem localKernelAction_column_mass {X : Type*} [MeasurableSpace X]
    (μ π : Measure X) [SFinite μ] [SFinite π]
    (K : X→X→ℝ≥0∞) (hK : Measurable (Function.uncurry K))
    (f : X→ℝ≥0∞) (hf : Measurable f) (B : ℝ≥0∞)
    (hRow : ∀ y,(∫⁻ p,K p y ∂π)≤B) :
      (∫⁻ p,localKernelAction μ K f p ∂π)≤B*(∫⁻ y,f y ∂μ) := by
  unfold localKernelAction
  have hMeas : Measurable (fun z : X×X=>K z.1 z.2*f z.2) :=
    hK.mul (hf.comp measurable_snd)
  rw [lintegral_lintegral_swap (f:=fun p y=>K p y*f y) hMeas.aemeasurable]
  calc
    _=∫⁻ y,(∫⁻ p,K p y ∂π)*f y ∂μ := by
      congr 1
      funext y
      exact lintegral_mul_const _ (hK.comp (measurable_id.prodMk measurable_const))
    _≤∫⁻ y,B*f y ∂μ := lintegral_mono (fun y=>mul_le_mul_left (hRow y) _)
    _=_ := lintegral_const_mul _ hf

/-- Exact integral form of the reverse mean-defect estimate. The
constant m₀ is fixed by genuine sphere annular masses, and the
constant D by the actual annular density. The positive row
bound is for the literal order-one potential on the testing
measure, to be supplied by its n-growth. -/
theorem localAbsorption_integrated_reverse (n : ℕ) (hn : 2≤n) :
    ∃ m₀ D : ℝ,0<m₀ ∧ 0<D ∧
    ∀ (μ π : Measure (E (n+2))) [IsFiniteMeasure μ] [IsFiniteMeasure π],
      (∀ᵐ y ∂μ,y∈unitSphere n) →
      (∀ p,μ {p}=0) → π univ≤1 →
      ∀ {γ : ℝ},0<γ →
      ∀ (U V : Set (E (n+2))) (hV : MeasurableSet V)
      (Z : E (n+2)→ℝ) (hZm : Measurable Z) (hZ : ContinuousOn Z (unitSphere n)),
      (∀ y∈unitSphere n,0≤Z y ∧ Z y≤1) →
      localAbsorptionDistribution μ γ U Z →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 →
      (∀ᵐ p ∂π,p∈unitSphere n ∧
        closedBall p r∩unitSphere n⊆U ∧ closedBall p r∩unitSphere n⊆V) →
      ∀ {B : ℝ},0≤B →
      (∀ y,(∫⁻ p,localInversePower ((n:ℝ)-1) (r/2) p y ∂π)≤ENNReal.ofReal B) →
      m₀*(∫ p,1-Z p ∂π)≤
        D/r^(n+1)*(∫ y in V,1-Z y ∂sphereVolume n)+
          (γ*2/((n:ℝ)-1))*B*(∫ y,Z y ∂μ) := by
  obtain ⟨m₀,hm₀,hMass⟩:=localSphereAnnulus_mass_uniform_positive n
  obtain ⟨D,hD,hScale⟩:=localRadialAnnulusDensity_scale_upper n (by omega : 1≤n)
    (by norm_num : 0<(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)
  refine ⟨m₀,D,hm₀,hD,?_⟩
  intro μ π _ _ hμ hAtom hπ γ hγ U V hV Z hZm hZ hBounds hEq r hr hr1 hSupport B hB hRow
  let δ:=fun y=>1-Z y
  let A:=∫ y in V,δ y ∂sphereVolume n
  let J:=∫ y,Z y ∂μ
  let C:=γ*2/((n:ℝ)-1)
  let K:=localInversePower ((n:ℝ)-1) (r/2) (X:=E (n+2))
  let f:=fun y=>ENNReal.ofReal (Z y)
  have hK : Measurable (Function.uncurry K) := measurable_localInversePower (X:=E (n+2)) ((n:ℝ)-1) (r/2)
  have hf : Measurable f := hZm.ennreal_ofReal
  have hAct := measurable_localKernelAction μ K hK f hf
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hC : 0≤C := div_nonneg (by positivity) (by linarith)
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  have hSphere : ∀ᵐ y ∂sphereVolume n,y∈unitSphere n :=
    ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hδ : ContinuousOn δ (unitSphere n) := continuousOn_const.sub hZ
  have hδint : Integrable δ (sphereVolume n) :=
    local_integrable_continuousOn_sphere _ hSphere _ hδ
  have hδπ : Integrable δ π :=
    local_integrable_continuousOn_sphere _ (hSupport.mono (fun _ h=>h.1)) _ hδ
  have hZint := local_integrable_continuousOn_sphere μ hμ Z hZ
  have hδnonneg : ∀ᵐ y ∂sphereVolume n,0≤δ y :=
    hSphere.mono (fun y hy=>sub_nonneg.mpr (hBounds y hy).2)
  have hδπnonneg : ∀ᵐ y ∂π,0≤δ y :=
    hSupport.mono (fun y hy=>sub_nonneg.mpr (hBounds y hy.1).2)
  have hA : 0≤A := integral_nonneg_of_ae (ae_restrict_of_ae hδnonneg)
  have hJ : 0≤J := integral_nonneg_of_ae (hμ.mono (fun y hy=>(hBounds y hy).1))
  have hScale' : r^2≤1 := by nlinarith
  let c:=r^2/2
  let d:=r^2
  have hc : 0<c := by dsimp [c];positivity
  have hcd : c<d := by dsimp [c,d];nlinarith
  have hd : d≤1 := hScale'
  have hSqrt : Real.sqrt d=r := Real.sqrt_sq hr.le
  have hP (p : E (n+2)) (hp : p∈unitSphere n)
      (hU : closedBall p r∩unitSphere n⊆U) (hVsub : closedBall p r∩unitSphere n⊆V) :
      ENNReal.ofReal (m₀*δ p)≤ENNReal.ofReal (D/r^(n+1)*A)+
        ENNReal.ofReal C*localKernelAction μ K f p := by
    let k:=localSphereAnnulusTest n p c d
    have hMass' := hMass p hp hc hcd (by linarith)
    have hm : 0≤δ p := sub_nonneg.mpr (hBounds p hp).2
    have hRev := localAbsorption_reverse_defect hn μ hμ hγ U Z hZm hZ hBounds hEq
      p hp (hAtom p) hc hcd hd (by rw [hSqrt];exact hU)
    rw [hSqrt] at hRev
    have hk (y : E (n+2)) :
        k y≤D/r^(n+1) := by
      simpa [k,localSphereAnnulusTest,c,d,div_eq_mul_inv,mul_comm] using
        hScale hr (by simpa only [one_mul] using hd) (localChordCoordinate p y)
    have hOff (y : E (n+2)) (hy : y∈unitSphere n) (hyV : y∉V) : k y=0 := by
      have hBall : y∉closedBall p r := fun h=>hyV (hVsub ⟨h,hy⟩)
      have hDist : r<dist y p := lt_of_not_ge (fun h=>hBall (mem_closedBall.mpr h))
      have hCord : d<localChordCoordinate p y := by
        rw [localChordCoordinate_eq p y hp hy,volumeSquaredChord,←dist_eq_norm]
        dsimp [d]
        nlinarith [sq_nonneg (dist y p-r)]
      exact localRadialAnnulusDensity_zero_off n hcd (Or.inr hCord)
    have hInt := localSphereAnnulus_integrable_product δ hδ p hc hcd (by linarith)
    have hVdef : (∫ y,δ y*k y ∂sphereVolume n)≤D/r^(n+1)*A := by
      rw [←integral_const_mul,←integral_indicator hV]
      apply integral_mono_ae hInt ((hδint.const_mul _).indicator hV)
      filter_upwards [hSphere] with y hy
      by_cases h : y∈V
      · rw [indicator_of_mem h]
        exact (mul_le_mul_of_nonneg_left (hk y) (sub_nonneg.mpr (hBounds y hy).2)).trans_eq (by ring)
      · change δ y*k y≤V.indicator (fun a=>D/r^(n+1)*δ a) y
        rw [indicator_of_notMem h,hOff y hy h,mul_zero]
    calc
      _≤ENNReal.ofReal ((∫ y,k y ∂sphereVolume n)*δ p) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMass' hm)
      _≤ENNReal.ofReal (∫ y,δ y*k y ∂sphereVolume n)+
        ENNReal.ofReal C*localKernelAction μ K f p := hRev
      _≤_ := by gcongr
  have hMeas : Measurable (fun y=>ENNReal.ofReal (m₀*δ y)) :=
    (measurable_const.mul (measurable_const.sub hZm)).ennreal_ofReal
  have hIntegrated :
      (∫⁻ p,ENNReal.ofReal (m₀*δ p) ∂π)≤
        ENNReal.ofReal (D/r^(n+1)*A)*π univ+
          ENNReal.ofReal C*(∫⁻ p,localKernelAction μ K f p ∂π) := by
    calc
      _≤∫⁻ p,ENNReal.ofReal (D/r^(n+1)*A)+ENNReal.ofReal C*localKernelAction μ K f p ∂π :=
        lintegral_mono_ae (hSupport.mono fun p h=>hP p h.1 h.2.1 h.2.2)
      _=_ := by rw [lintegral_add_left measurable_const,lintegral_const,lintegral_const_mul _ hAct]
  have hPot : (∫⁻ p,localKernelAction μ K f p ∂π)≤ENNReal.ofReal B*ENNReal.ofReal J := by
    have h := localKernelAction_column_mass μ π K hK f hf (ENNReal.ofReal B) hRow
    rw [←ofReal_integral_eq_lintegral_ofReal hZint
      (hμ.mono fun y hy=>(hBounds y hy).1)] at h
    exact h
  have hNonneg : 0≤ᵐ[π] (fun p=>m₀*δ p) := hδπnonneg.mono (fun _ h=>mul_nonneg hm₀.le h)
  have hF := hIntegrated.trans
      (add_le_add (mul_le_mul_right hπ _) (mul_le_mul_right hPot _))
  rw [mul_one,←ofReal_integral_eq_lintegral_ofReal (hδπ.const_mul _) hNonneg,
    integral_const_mul,←ENNReal.ofReal_mul hB,←ENNReal.ofReal_mul hC,
    ←ENNReal.ofReal_add (by positivity) (by positivity)] at hF
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 at hF
  simpa [δ,A,J,C,mul_assoc] using hF

end YauGap.Sampling
