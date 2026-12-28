module

public import YauGap.Sampling.LocalPositiveSourceDistribution
public import YauGap.Sampling.LocalSphereAnnulusScale
public import YauGap.Sampling.VolumeMinimalGrowth

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Harmonic YauGap.Hodge
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ} {M : Set (E (n+2))}

/-- Dimension-only actual scaled nested upper estimate for the same
physical continuous positive resolvent profile. -/
theorem localPositiveSource_scaled_upper (n : ℕ) (hn : 2≤n) :
    ∃ A B : ℝ,0<A∧0<B∧
      ∀ (μ : Measure (E (n+2))) [IsFiniteMeasure μ]
      (hμ : ∀ᵐ y ∂μ,y∈unitSphere n) (U : Set (E (n+2)))
      (Z W : E (n+2)→ℝ) (hZ : ContinuousOn Z (unitSphere n)) (hW : ContinuousOn W (unitSphere n))
      (hWm : Measurable W) (hZ0 : ∀ y∈unitSphere n,0≤Z y)
      (hW0 : ∀ y∈unitSphere n,0≤W y)
      (hEq : localPositiveSourceDistribution μ U Z (fun y=>W y-Z y))
      (p : E (n+2)) (hp : ‖p‖=1) (hAtom : μ {p}=0) {r : ℝ}
      (hr : 0<r) (hr1 : r≤1) (hU : closedBall p r∩unitSphere n⊆U),
      ENNReal.ofReal (Z p)≤
        ENNReal.ofReal (A/r^(n+1)*(∫ y in closedBall p r,Z y ∂sphereVolume n))+
          ENNReal.ofReal B*localKernelAction μ
            (localInversePower ((n:ℝ)-1) (r/2)) (fun y=>ENNReal.ofReal (W y)) p := by
  obtain ⟨m,hm,hMass⟩:=localSphereAnnulus_mass_uniform_positive n
  obtain ⟨D,hD,hScale⟩:=localRadialAnnulusDensity_scale_upper n (by omega : 1≤n)
    (by norm_num : 0<(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)
  let C:=2/((n:ℝ)-1)
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hC : 0<C := div_pos (by norm_num) (by linarith)
  refine ⟨D/m,C/m,by positivity,by positivity,?_⟩
  intro μ _ hμ U Z W hZ hW hWm hZ0 hW0 hEq p hp hAtom r hr hr1 hU
  let c:=r^2/2
  let d:=r^2
  have hc : 0<c := by dsimp [c];positivity
  have hcd : c<d := by dsimp [c,d];nlinarith
  have hd : d≤1 := by dsimp [d];nlinarith
  have hSqrt : Real.sqrt d=r := Real.sqrt_sq hr.le
  let k:=localSphereAnnulusTest n p c d
  let ν:=sphereVolume n
  let : IsFiniteMeasure ν:=finite_sphereVolume n
  have hSphere : ∀ᵐ y ∂ν,y∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hZInt:=local_integrable_continuousOn_sphere ν hSphere Z hZ
  have hk (y : E (n+2)) : k y≤D/r^(n+1) := by
    simpa [k,localSphereAnnulusTest,c,d,div_eq_mul_inv,mul_comm] using
      hScale hr (by simpa only [one_mul] using hd) (localChordCoordinate p y)
  have hOff (y : E (n+2)) (hy : y∈unitSphere n) (hOutside:y∉closedBall p r) : k y=0 := by
    have hDist : r<dist y p := lt_of_not_ge (fun h=>hOutside (mem_closedBall.mpr h))
    have hCord : d<localChordCoordinate p y := by
      rw [localChordCoordinate_eq p y hp hy,volumeSquaredChord,←dist_eq_norm]
      dsimp [d]
      nlinarith [sq_nonneg (dist y p-r)]
    exact localRadialAnnulusDensity_zero_off n hcd (Or.inr hCord)
  let J:=∫ y in closedBall p r,Z y ∂ν
  have hJ : 0≤J := integral_nonneg_of_ae (ae_restrict_of_ae (hSphere.mono hZ0))
  have hUpper : (∫ y,Z y*k y ∂ν)≤D/r^(n+1)*J := by
    rw [←integral_const_mul,←integral_indicator measurableSet_closedBall]
    apply integral_mono_ae (localSphereAnnulus_integrable_product Z hZ p hc hcd (by linarith))
      ((hZInt.const_mul _).indicator measurableSet_closedBall)
    filter_upwards [hSphere] with y hy
    change Z y*k y≤(closedBall p r).indicator (fun y=>D/r^(n+1)*Z y) y
    by_cases h : y∈closedBall p r
    · rw [indicator_of_mem h]
      exact (mul_le_mul_of_nonneg_left (hk y) (hZ0 y hy)).trans_eq (by ring)
    · rw [indicator_of_notMem h,hOff y hy h,mul_zero]
  have hMass' := hMass p hp hc hcd (by linarith)
  have hRev := localPositiveSource_upper hn μ hμ U Z W hZ hW hWm hZ0 hW0 hEq p hp hAtom hc hcd hd
    (by rw [hSqrt];exact hU)
  rw [hSqrt] at hRev
  let P:=localKernelAction μ (localInversePower ((n:ℝ)-1) (r/2)) (fun y=>ENNReal.ofReal (W y)) p
  have h : ENNReal.ofReal (m*Z p)≤ENNReal.ofReal (D/r^(n+1)*J)+ENNReal.ofReal C*P :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMass' (hZ0 p hp))).trans
      (hRev.trans (add_le_add (ENNReal.ofReal_le_ofReal hUpper) le_rfl))
  have he := mul_le_mul_right h (ENNReal.ofReal (m⁻¹))
  have h1 : m⁻¹*(m*Z p)=Z p := by field_simp [hm.ne']
  have h2 : m⁻¹*(D/r^(n+1)*J)=D/m/r^(n+1)*J := by ring
  have h3 : m⁻¹*C=C/m := by ring
  calc
    ENNReal.ofReal (Z p)=ENNReal.ofReal (m⁻¹)*ENNReal.ofReal (m*Z p) := by
      rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),h1]
    _≤ENNReal.ofReal (m⁻¹)*(ENNReal.ofReal (D/r^(n+1)*J)+ENNReal.ofReal C*P) := he
    _=_ := by
      rw [mul_add,←mul_assoc (ENNReal.ofReal (m⁻¹)),
        ←ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),
        ←ENNReal.ofReal_mul (inv_nonneg.mpr hm.le),h2,h3]

/-- The literal improved area estimate in the inner patch with the
actual open-ball mass δ. This works even when δ=0. -/
theorem localPositive_improved_area_growth (hM : Hypersurface M) (hn : 0<n)
    (c : ℝ≥0∞) (hc : c≠⊤) (x y : E (n+2)) (hy : ‖y‖=1)
    {σ R s : ℝ} (hσ : 0<σ) (hR : 0<R) (hR1 : R≤1)
    (hxy : dist y x≤R/2) (hs : 0<s) (hsR : s≤R/2) :
    let μ:=c•surfaceMeasure M
    let δ:=μ.real (ball x R)/(σ*R^(n-1))
    μ.real (ball y s)≤Real.exp ((n:ℝ)/4)*2^n*δ*(σ/R)*s^n := by
  let μ:=c•surfaceMeasure M
  let δ:=μ.real (ball x R)/(σ*R^(n-1))
  let : IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  let : IsFiniteMeasure μ:=⟨by
    change c*surfaceMeasure M univ<⊤
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top _ _)⟩
  have hSub : ball y (R/2)⊆ball x R := by
    intro z hz
    exact mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith [mem_ball.mp hz]))
  have h := volumeMinimal_open_ball_growth hM y hy c hc hs hsR (by linarith : R/2≤1)
  calc
    _≤Real.exp ((n:ℝ)/4)*(s/(R/2))^n*μ.real (ball y (R/2)) := h
    _≤Real.exp ((n:ℝ)/4)*(s/(R/2))^n*μ.real (ball x R) :=
      mul_le_mul_of_nonneg_left (measureReal_mono hSub (measure_ne_top _ _)) (by positivity)
    _=_ := by
      change Real.exp ((n:ℝ)/4)*(s/(R/2))^n*μ.real (ball x R)=
        Real.exp ((n:ℝ)/4)*2^n*(μ.real (ball x R)/(σ*R^(n-1)))*(σ/R)*s^n
      rw [show s/(R/2)=2*s/R by ring,div_pow,mul_pow,
        show R^n=R^(n-1)*R by nth_rw 1 [show n=(n-1)+1 by omega];rw [pow_succ]]
      field_simp [hR.ne',hσ.ne']
      <;> ring

end YauGap.Sampling
