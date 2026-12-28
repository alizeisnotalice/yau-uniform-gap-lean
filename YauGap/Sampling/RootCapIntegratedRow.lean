module

public import YauGap.Sampling.RootCapInnerRow
public import YauGap.Sampling.LocalSphereCapVolumeRow

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ENNReal InnerProductSpace

variable {n : ℕ}

/-- Integrate a literal pointwise inner-cap row bound against the
actual unnormalized spherical volume, using its uniform growth. -/
theorem capInnerRow_integrate_pointwise (n : ℕ) {K R C : ℝ}
    (hK : 0≤K) (hR : 0<R) (hC : 0≤C)
    (p : E (n+2)) (f : E (n+2)→ℝ≥0∞) (A : ℝ≥0∞)
    (hGrowth : sphereVolume n (ball p (R/4))≤ENNReal.ofReal (K*(R/4)^(n+1)))
    (hRow : ∀ v∈localSphereCapSet p (R/4),f v≤ENNReal.ofReal C*A) :
    (∫⁻ v in localSphereCapSet p (R/4),f v ∂sphereVolume n)≤
      ENNReal.ofReal ((C*K)*R^(n+1))*A := by
  let S:=localSphereCapSet p (R/4)
  let ν:=sphereVolume n
  have hM : ν S≤ENNReal.ofReal (K*R^(n+1)) := by
    refine (measure_mono (show S⊆ball p (R/4) from inter_subset_left)).trans (hGrowth.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤R/4) (by linarith : R/4≤R) _) hK
  have hAE : ∀ᵐ v ∂ν.restrict S,f v≤ENNReal.ofReal C*A :=
    (ae_restrict_mem (measurableSet_localSphereCapSet p (R/4))).mono hRow
  change (∫⁻ v,f v ∂ν.restrict S)≤_
  calc
    _≤∫⁻ v,ENNReal.ofReal C*A ∂ν.restrict S := lintegral_mono_ae hAE
    _=(ENNReal.ofReal C*A)*ν S := by rw [lintegral_const,Measure.restrict_apply_univ]
    _≤(ENNReal.ofReal C*A)*ENNReal.ofReal (K*R^(n+1)) := mul_le_mul_right hM _
    _=ENNReal.ofReal ((C*K)*R^(n+1))*A := by
      rw [show (C*K)*R^(n+1)=C*(K*R^(n+1)) by ring,ENNReal.ofReal_mul hC]
      ac_rfl

theorem capInnerRow_power_identity (n : ℕ) {R : ℝ} (hR : 0<R) :
    R^(n+1)*R^(-((n:ℝ)-1))=R^2 := by
  rw [←Real.rpow_natCast,←Real.rpow_add hR,←Real.rpow_natCast]
  congr 1
  push_cast
  ring

/-- True spherical cap volume Green row compared to any fixed inner
pole. Near columns use the actual order-two integral and actual lower
Green bound; far columns use the actual pointwise relative comparison. -/
theorem capInnerRow_integrated_green (n : ℕ) (hn : 2≤n) :
    ∃ C>0,∀ (p z w : E (n+2)) (hp : ‖p‖=1) (hz : ‖z‖=1) (hw : ‖w‖=1)
      {R : ℝ},0<R→R≤1/8→z∈ball p (R/4)→w∈ball p R→w≠z→
      (∫⁻ v in localSphereCapSet p (R/4),localSphereCapKernel n R p v w ∂sphereVolume n)≤
        ENNReal.ofReal (C*R^(n+1))*localSphereCapKernel n R p z w := by
  obtain ⟨V,hV,hVolume⟩:=localSphereCapKernel_volume_row n hn
  obtain ⟨K,hK,hGrowth⟩:=localConformal_sphere_growth n
  let c:=capInnerRowNearConstant n
  let F:=capInnerRowFarConstant n
  have hc : 0<c := capInnerRowNearConstant_pos n hn
  have hF : 0<F := capInnerRowFarConstant_pos n hn
  let C:=max (V/c) (F*K)
  have hC : 0<C := (div_pos hV hc).trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro p z w hp hz hw R hR hR1 hzB hwB hwz
  have hR' : R≤1 := by linarith
  have hzC : z∈localSphereCapSet p R :=
    ⟨ball_subset_ball (by linarith) hzB,hz⟩
  have hwC : w∈localSphereCapSet p R := ⟨hwB,hw⟩
  by_cases hwN : w∈ball p (R/2)
  · have hL := capInnerRow_near n hn p z w hp hz hw hR hR' hzB hwN hwz.symm
    have hL' : V*R^2≤(V/c*R^(n+1))*localSphereCapGreen n R p z w := by
      calc
        _=(V/c*R^(n+1))*(c*R^(-((n:ℝ)-1))) := by
          rw [show (V/c*R^(n+1))*(c*R^(-((n:ℝ)-1)))=V*(R^(n+1)*R^(-((n:ℝ)-1))) by
            field_simp [hc.ne'] <;> ring,capInnerRow_power_identity n hR]
        _≤_ := mul_le_mul_of_nonneg_left hL (by positivity)
    have hGN : 0≤localSphereCapGreen n R p z w := (by positivity : 0≤c*R^(-((n:ℝ)-1))).trans hL
    calc
      _≤ENNReal.ofReal (V*R^2) := hVolume p w hp hw hR hR1 hwN
      _≤ENNReal.ofReal ((V/c*R^(n+1))*localSphereCapGreen n R p z w) := ENNReal.ofReal_le_ofReal hL'
      _=ENNReal.ofReal (V/c*R^(n+1))*localSphereCapKernel n R p z w := by
        rw [localSphereCapKernel_eq n R p z w hzC hwC,ENNReal.ofReal_mul (by positivity : 0≤V/c*R^(n+1))]
      _≤_ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) _
  · have hRow (v : E (n+2)) (hv : v∈localSphereCapSet p (R/4)) :
      localSphereCapKernel n R p v w≤ENNReal.ofReal F*localSphereCapKernel n R p z w := by
      have hvC : v∈localSphereCapSet p R := ⟨ball_subset_ball (by linarith) hv.1,hv.2⟩
      rw [localSphereCapKernel_eq n R p v w hvC hwC,localSphereCapKernel_eq n R p z w hzC hwC,←ENNReal.ofReal_mul hF.le]
      exact ENNReal.ofReal_le_ofReal (capInnerRow_far n hn p z v w hp hz hv.2 hw hR hR' hzB hv.1 hwB hwN)
    calc
      _≤ENNReal.ofReal ((F*K)*R^(n+1))*localSphereCapKernel n R p z w :=
        capInnerRow_integrate_pointwise n hK.le hR hF.le p _ _
          (hGrowth p (R/4) (by positivity) (by linarith)) hRow
      _≤_ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) _

theorem capInnerRow_integrated_poisson (n : ℕ) (hn : 2≤n) :
    ∃ C>0,∀ (p z ξ : E (n+2)) (hp : ‖p‖=1) (hz : ‖z‖=1)
      {R : ℝ},0<R→R≤1/8→z∈ball p (R/4)→ξ∈localSphereCapBoundarySet p R→
      (∫⁻ v in localSphereCapSet p (R/4),localSphereCapPoissonKernel n R p v ξ ∂sphereVolume n)≤
        ENNReal.ofReal (C*R^(n+1))*localSphereCapPoissonKernel n R p z ξ := by
  obtain ⟨K,hK,hGrowth⟩:=localConformal_sphere_growth n
  let a:=(n:ℝ)-1
  let F:=(2:ℝ)*2^(a+2)
  have hF : 0<F := by dsimp [F];positivity
  have ha : 0≤a := by dsimp [a];exact sub_nonneg.mpr (by exact_mod_cast (show 1≤n by omega))
  refine ⟨F*K,by positivity,?_⟩
  intro p z ξ hp hz R hR hR1 hzB hξ
  have hzC : z∈localSphereCapSet p R := ⟨ball_subset_ball (by linarith) hzB,hz⟩
  have hRow (v : E (n+2)) (hv : v∈localSphereCapSet p (R/4)) :
      localSphereCapPoissonKernel n R p v ξ≤ENNReal.ofReal F*localSphereCapPoissonKernel n R p z ξ := by
    have hvC : v∈localSphereCapSet p R := ⟨ball_subset_ball (by linarith) hv.1,hv.2⟩
    unfold localSphereCapPoissonKernel
    rw [indicator_of_mem (show (v,ξ)∈(localSphereCapSet p R)×ˢ(localSphereCapBoundarySet p R) from ⟨hvC,hξ⟩),
        indicator_of_mem (show (z,ξ)∈(localSphereCapSet p R)×ˢ(localSphereCapBoundarySet p R) from ⟨hzC,hξ⟩),
        ←ENNReal.ofReal_mul hF.le]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left (capInnerRow_poisson ha hR p z v ξ hzB hv.1 hξ.1) ha).trans_eq (by dsimp [F,a];ring)
  exact capInnerRow_integrate_pointwise n hK.le hR hF.le p _ _
    (hGrowth p (R/4) (by positivity) (by linarith)) hRow

end YauGap.Sampling
