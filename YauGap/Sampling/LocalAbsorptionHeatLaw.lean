module

public import YauGap.Sampling.VolumeWeightedMinimal
public import YauGap.Sampling.VolumeHeatLawGeometry
public import YauGap.Harmonic.SpherePoincare

@[expose] public section

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Harmonic YauGap.Resolvent
open Filter Set MeasureTheory Metric ProbabilityTheory
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal ProbabilityTheory NNReal

variable {n : ℕ} {M : Set (E (n+2))}

/-- The actual normalized heat law is dominated by the stationary trace
measure divided by the original mass, with no pointwise kernel-density
representative assumption. -/
theorem localHeatAverage_dominated {X : Type*} [MeasurableSpace X]
    (κ : Kernel X X) [IsMarkovKernel κ] (μ : Measure X) (B : Set X)
    (hstat : κ ∘ₘ μ=μ) :
    volumeHeatAverage κ μ B≤(μ B)⁻¹ • μ := by
  unfold volumeHeatAverage
  rw [Measure.comp_smul]
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.smul_apply,Measure.bind_apply hs κ.aemeasurable,Measure.smul_apply]
  have hEq : μ s=∫⁻ x,κ x s ∂μ := by rw [←Measure.bind_apply hs κ.aemeasurable,hstat]
  rw [hEq]
  exact mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _

/-- All comparison bounds for the genuine normalized intrinsic heat
law evolved from a closed critical ball. The retained law is a finite
submeasure of the normalized trace, keeps at least half the mass, and
has uniform n-growth at every ambient center. -/
theorem exists_localAbsorptionHeatLaw (hM : Hypersurface M) (hn : 0<n)
    (c : ℝ≥0∞) (hc : c≠⊤) (p : E (n+2)) (hp : ‖p‖=1)
    {r C : ℝ} (hr : 0<r) (hr1 : r≤1) (hC : 0<C)
    (hChoose : 2*(9+2*(n:ℝ))≤C^2)
    (hmass : 0<(c•surfaceMeasure M) (closedBall p r)) :
    let μ := c•surfaceMeasure M
    ∃ π : Measure (E (n+2)), IsFiniteMeasure π ∧ π univ≤1 ∧
      1/2≤π.real univ ∧
      π≤(μ (closedBall p r))⁻¹ • μ ∧
      (∀ᵐ y ∂π,y∈ball p (C*r) ∩ unitSphere n) ∧
      ∀ (z : E (n+2)) s,0<s→
        π (ball z s)≤ENNReal.ofReal
          (Real.exp (1/4+(n:ℝ)^2/2)*2^n*(s/r)^n) := by
  let μ:=c•surfaceMeasure M
  let B:=closedBall p r
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure μ := ⟨by
    change c*surfaceMeasure M univ<⊤
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  obtain ⟨κ,hκ,hstat,hrep⟩:=exists_volumeSurfaceSpectralHeat_kernel hM (Real.toNNReal (r^2))
  let : IsMarkovKernel κ := hκ
  have hstatμ : κ ∘ₘ μ=μ := by rw [Measure.comp_smul,hstat]
  let P:=volumeHeatAverage κ μ B
  let : IsProbabilityMeasure P := volumeHeatAverage_isProbabilityMeasure κ μ B hmass
  have hDom : P≤(μ B)⁻¹•μ := localHeatAverage_dominated κ μ B hstatμ
  have hOn : ∀ᵐ y ∂μ,y∈unitSphere n :=
    Measure.ae_smul_measure ((ae_restrict_mem hM.1.measurableSet).mono
      (fun y hy=>hM.2.2.1 y hy)) c
  have hOnP : ∀ᵐ y ∂P,y∈unitSphere n :=
    ae_mono hDom (Measure.ae_smul_measure hOn ((μ B)⁻¹))
  have hGrowth (z : E (n+2)) (hz : ‖z‖=1) (s : ℝ) (hs : 0<s) :
      P (ball z s)≤ENNReal.ofReal (Real.exp (1/4+(n:ℝ)^2/2)*(s/r)^n) := by
    obtain ⟨u,hu,h_le⟩:=volumeSurfaceSpectralHeat_ball_upper hM hn z hz hs hr hr1
    let f:=(ball z s).indicator (fun _=> (1:ℝ))
    have hRep := hrep.ambient_test hstat u f hu.symm
    have hBound := (hRep.trans_le h_le)
    apply volumeHeatAverage_mass_le_of_kernel_bound_ae κ μ B _ measurableSet_ball hmass
    filter_upwards [ae_restrict_of_ae (Measure.ae_smul_measure hBound c)] with x hx
    rw [←ENNReal.ofReal_toReal (measure_ne_top (κ x) (ball z s))]
    apply ENNReal.ofReal_le_ofReal
    change (∫ y,(ball z s).indicator (1:E (n+2)→ℝ) y ∂κ x)≤_ at hx
    simpa only [integral_indicator_one measurableSet_ball,measureReal_def] using hx
  have hSpread : ∀ᵐ y ∂μ.restrict B,
      (∫⁻ v,ENNReal.ofReal (dist v p^2) ∂κ y)≤
        ENNReal.ofReal (dist y p^2+2*(n:ℝ)*r^2) := by
    let q:=volumeSquaredChord p
    have hq := (contDiff_volumeSquaredChord p).continuous
    let u:=surfaceL2 hM q hq
    have hRep := hrep.ambient_test hstat u q (surfaceL2_ae hM q hq).symm
    have h_le := volumeSurfaceSpectralHeat_chord_moment_le hM (Real.toNNReal (r^2)) p hp
    have hI : Integrable q (κ ∘ₘ surfaceMeasure M) := by
      rw [hstat]
      exact surface_integrable_of_continuousOn hM hq.continuousOn
    filter_upwards [ae_restrict_of_ae (Measure.ae_smul_measure (hRep.trans_le h_le) c),
      ae_restrict_of_ae (Measure.ae_smul_measure (Measure.ae_integrable_of_integrable_comp hI) c)] with y hy hInt
    simp only [dist_eq_norm]
    change (∫⁻ v,ENNReal.ofReal (q v) ∂κ y)≤ENNReal.ofReal (q y+2*(n:ℝ)*r^2)
    rw [←ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Real.coe_toNNReal _ (sq_nonneg r)] using hy)
  have hSupp : B⊆closedBall p (3*r) := closedBall_subset_closedBall (by linarith)
  have hHalf := volumeHeatAverage_real_ball_ge_half_of_spread κ μ B measurableSet_closedBall
    hmass p n hr hC hChoose hSupp hSpread
  let π:=P.restrict (ball p (C*r))
  let : IsFiniteMeasure π := inferInstance
  have hπP : π≤P := Measure.restrict_le_self
  refine ⟨π,inferInstance,?_ ,?_ ,hπP.trans hDom,?_ ,?_⟩
  · exact (hπP univ).trans_eq (measure_univ (μ:=P))
  · change 1/2≤(P.restrict (ball p (C*r))).real univ
    rw [Measure.real,Measure.restrict_apply_univ]
    exact hHalf
  · filter_upwards [ae_restrict_mem (μ:=P) measurableSet_ball,ae_mono hπP hOnP] with y hy h
    exact ⟨hy,h⟩
  · intro z s hs
    by_cases h : (ball z s∩unitSphere n).Nonempty
    · obtain ⟨x,hx,hxS⟩:=h
      have hsub : ball z s⊆ball x (2*s) := by
        intro y hy
        rw [mem_ball] at *
        have hTri := dist_triangle y z x
        rw [dist_comm z x] at hTri
        linarith
      refine (hπP _).trans ((measure_mono hsub).trans ((hGrowth x hxS (2*s) (by positivity)).trans_eq ?_))
      congr 1
      rw [show (2*s)/r=2*(s/r) by ring,mul_pow]
      ring
    · have hzero : π (ball z s)=0 := by
        apply measure_mono_null (t:=(unitSphere n)ᶜ)
        · exact fun x hx hxS=>h ⟨x,hx,hxS⟩
        · exact ae_mono hπP hOnP
      rw [hzero]
      exact zero_le

end YauGap.Sampling
