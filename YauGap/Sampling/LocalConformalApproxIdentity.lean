module

public import YauGap.Sampling.LocalConformalSphereMass
public import YauGap.Frequency.EquatorBand

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ}

noncomputable def localConformalPointDensity (n : ℕ) (ε : ℝ) (p y : E (n+2)) : ℝ :=
  -roundLaplacian (localConformalRegularGreen n ε p) y+
    localConformalMass n*localConformalRegularGreen n ε p y

theorem localConformalPointDensity_formula (n : ℕ) {ε : ℝ} (hε : 0<ε)
    (p y : E (n+2)) (hp : ‖p‖=1) (hy : ‖y‖=1) :
    localConformalPointDensity n ε p y=
      localConformalMass n*ε*(4+ε)*(localChordCoordinate p y+ε)^(-localConformalExponent n-2) :=
  localConformalRegularGreen_laplacian n hε p y hp hy

theorem localConformalPointDensity_nonneg (n : ℕ) (hn : 2≤n) {ε : ℝ} (hε : 0<ε)
    (p y : E (n+2)) (hp : ‖p‖=1) (hy : ‖y‖=1) :
    0≤localConformalPointDensity n ε p y := by
  rw [localConformalPointDensity_formula n hε p y hp hy]
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have h : 0≤localConformalMass n := by unfold localConformalMass localConformalExponent;exact mul_nonneg (by linarith) (by linarith)
  have hq : 0≤localChordCoordinate p y := by rw [localChordCoordinate_eq p y hp hy];exact sq_nonneg _
  positivity

theorem localConformalPointDensity_continuous (n : ℕ) {ε : ℝ} (hε : 0<ε)
    (p : E (n+2)) : Continuous (localConformalPointDensity n ε p) := by
  exact (continuous_roundLaplacian (localConformalRegularGreen_contDiff n hε p)).neg.add
    (continuous_const.mul (localConformalRegularGreen_contDiff n hε p).continuous)

theorem localConformalPointDensity_mass (n : ℕ) {ε : ℝ} (hε : 0<ε)
    (p : E (n+2)) :
    (∫ y,localConformalPointDensity n ε p y ∂sphereVolume n)=
      localConformalMass n*(∫ y,localConformalRegularGreen n ε p y ∂sphereVolume n) := by
  let : IsFiniteMeasure (sphereVolume n):=finite_sphereVolume n
  have hOn : ∀ᵐ y ∂sphereVolume n,y∈unitSphere n := ae_restrict_mem (isCompact_unitSphere n).measurableSet
  let G:=localConformalRegularGreen n ε p
  have hG:=localConformalRegularGreen_contDiff n hε p
  have hI := local_integrable_continuousOn_sphere _ hOn G hG.continuous.continuousOn
  have hL := local_integrable_continuousOn_sphere _ hOn (roundLaplacian G)
    (continuous_roundLaplacian hG).continuousOn
  change (∫ y,-roundLaplacian G y+localConformalMass n*G y ∂sphereVolume n)=_
  have hN : Integrable (fun y=>-roundLaplacian G y) (sphereVolume n) := hL.neg
  have hC : Integrable (fun y=>localConformalMass n*G y) (sphereVolume n) := hI.const_mul _
  rw [integral_add hN hC,integral_neg,integral_const_mul,integral_roundLaplacian_zero G hG,neg_zero,zero_add]

theorem localConformalPointDensity_tail (n : ℕ) (hn : 2≤n)
    (p y : E (n+2)) (hp : ‖p‖=1) (hy : ‖y‖=1) {ρ ε : ℝ}
    (hρ : 0<ρ) (hFar : ρ≤dist y p) (hε : 0<ε) (hε1 : ε≤1) :
    localConformalPointDensity n ε p y≤
      (localConformalMass n*5*(ρ^2)^(-localConformalExponent n-2))*ε := by
  rw [localConformalPointDensity_formula n hε p y hp hy]
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hA : 0≤localConformalMass n := by unfold localConformalMass localConformalExponent;exact mul_nonneg (by linarith) (by linarith)
  have hPow : ρ^2≤localChordCoordinate p y := by
    rw [localChordCoordinate_eq p y hp hy,volumeSquaredChord,←dist_eq_norm]
    exact pow_le_pow_left₀ hρ.le hFar 2
  have h' := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hρ) (show ρ^2≤localChordCoordinate p y+ε by linarith)
    (show -localConformalExponent n-2≤0 by unfold localConformalExponent;linarith)
  calc
    _≤localConformalMass n*ε*5*(ρ^2)^(-localConformalExponent n-2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity : 0≤localConformalMass n*ε))
        h' (Real.rpow_nonneg (show 0≤localChordCoordinate p y+ε by nlinarith [sq_nonneg ρ]) _) (by positivity)
    _=_ := by ring

/-- The actual positive densities converge weakly against every
continuous sphere representative to the pole, with the genuine
normalization. -/
theorem localConformalPointDensity_weak (n : ℕ) (hn : 2≤n) (p : E (n+2)) (hp : ‖p‖=1)
    (f : E (n+2)→ℝ) (hf : ContinuousOn f (unitSphere n)) :
    Tendsto (fun j=>∫ y,f y*localConformalPointDensity n (localConformalRegularScale j) p y ∂sphereVolume n)
      atTop (𝓝 (localConformalNormalizer n p*f p)) := by
  let ν:=sphereVolume n
  let : IsFiniteMeasure ν:=finite_sphereVolume n
  let J:=fun j=>localConformalPointDensity n (localConformalRegularScale j) p
  let C:=localConformalNormalizer n p
  have hμ : ∀ᵐ y ∂ν,y∈unitSphere n := ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hAtom : ν {p}=0 := Absorption.sphereMeasure_singleton p
  have hP := localConformalPotential_tendsto n hn ν p hp hμ hAtom
    (localConformal_sphere_integrable n hn p) (fun _=>1) continuousOn_const
  simp only [mul_one] at hP
  have hMass : Tendsto (fun j=>∫ y,J j y ∂ν) atTop (𝓝 C) := by
    have hEq (j : ℕ) := localConformalPointDensity_mass n (localConformalRegularScale_pos j) p
    exact (hP.const_mul (localConformalMass n)).congr (fun j=>(hEq j).symm)
  have hJ (j : ℕ) : Continuous (J j) := localConformalPointDensity_continuous n (localConformalRegularScale_pos j) p
  have hPos (j : ℕ) : ∀ᵐ y ∂ν,0≤J j y := hμ.mono (fun y hy=>
    localConformalPointDensity_nonneg n hn (localConformalRegularScale_pos j) p y hp hy)
  have hJI (j : ℕ) : Integrable (J j) ν := local_integrable_continuousOn_sphere _ hμ _ (hJ j).continuousOn
  have hFI (j : ℕ) : Integrable (fun y=>f y*J j y) ν :=
    local_integrable_continuousOn_sphere _ hμ _ (hf.mul (hJ j).continuousOn)
  have hC : 0<C := by obtain ⟨b,hb,h⟩:=localConformalNormalizer_lower n hn;exact hb.trans_le (h p hp)
  have hTailMass : ∀ᶠ j in atTop,(∫ y,J j y ∂ν)≤C+1 :=
    (hMass.eventually (eventually_lt_nhds (show C<C+1 by linarith))).mono (fun _ h=>h.le)
  have hZero : Tendsto (fun j=>∫ y,(f y-f p)*J j y ∂ν) atTop (𝓝 0) := by
    obtain ⟨B,hB⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hf
    let B':=2*max B 1
    have hB' : 0<B' := by dsimp [B'];linarith [le_max_right B 1]
    have hBound (y : E (n+2)) (hy : y∈unitSphere n) : |f y-f p|≤B' := by
      exact (abs_sub _ _).trans (by
        have h1 := hB y hy
        have h2 := hB p hp
        rw [Real.norm_eq_abs] at h1 h2
        dsimp [B'];linarith [le_max_left B 1])
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    let d:=ε/(4*(C+1))
    have hd : 0<d := by dsimp [d];positivity
    obtain ⟨ρ,hρ,hNear⟩:=Metric.continuousWithinAt_iff.mp (hf p hp) d hd
    let K:=localConformalMass n*5*(ρ^2)^(-localConformalExponent n-2)
    have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
    have hK : 0<K := by
      dsimp [K];have hA : 0<localConformalMass n := by unfold localConformalMass localConformalExponent;exact mul_pos (by linarith) (by linarith)
      positivity
    have hSmall : 0<ε/(4*(B'*K*(ν.real univ)+1)) := by positivity
    have hEvent := localConformalRegularScale_tendsto.eventually (eventually_lt_nhds hSmall)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hTailMass.and hEvent)
    refine ⟨N,fun j hj=>?_⟩
    have hε1 : localConformalRegularScale j≤1 := by unfold localConformalRegularScale; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    have hUpper (y : E (n+2)) (hy : y∈unitSphere n) :
        |f y-f p| * J j y ≤ d*J j y+B'*K*localConformalRegularScale j := by
      have h0 := localConformalPointDensity_nonneg n hn (localConformalRegularScale_pos j) p y hp hy
      by_cases hDist : dist y p <ρ
      · have hNear' := hNear hy hDist
        rw [Real.dist_eq] at hNear'
        exact (mul_le_mul_of_nonneg_right hNear'.le h0).trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hB'.le hK.le) (localConformalRegularScale_pos j).le))
      · have hFar := localConformalPointDensity_tail n hn p y hp hy hρ (le_of_not_gt hDist)
          (localConformalRegularScale_pos j) hε1
        calc
          _≤B'*(K*localConformalRegularScale j) := mul_le_mul (hBound y hy) hFar h0 hB'.le
          _≤_ := by rw [←mul_assoc];exact le_add_of_nonneg_left (mul_nonneg hd.le h0)
    have hI : Integrable (fun y=>(f y-f p)*J j y) ν :=
      local_integrable_continuousOn_sphere _ hμ _ ((hf.sub continuousOn_const).mul (hJ j).continuousOn)
    have hUpInt : Integrable (fun y=>d*J j y+B'*K*localConformalRegularScale j) ν := (hJI j).const_mul d |>.add (integrable_const _)
    have hIntegral := integral_mono_ae hI.abs hUpInt
      (hμ.mono (fun y hy=>by
        change |(f y-f p)*J j y|≤d*J j y+B'*K*localConformalRegularScale j
        rw [abs_mul,abs_of_nonneg (localConformalPointDensity_nonneg n hn (localConformalRegularScale_pos j) p y hp hy)]
        exact hUpper y hy))
    rw [integral_add ((hJI j).const_mul d) (integrable_const _),integral_const_mul,integral_const,smul_eq_mul] at hIntegral
    rw [Real.dist_eq,sub_zero]
    refine (abs_integral_le_integral_abs.trans hIntegral).trans_lt ?_
    have h1 := mul_le_mul_of_nonneg_left (hN j hj).1 hd.le
    have h2 := (lt_div_iff₀ (by positivity : 0<4*(B'*K*ν.real univ+1))).1 (hN j hj).2
    have he : d*(C+1)=ε/4 := by dsimp [d];field_simp [show C+1≠0 by linarith]
    rw [he] at h1
    nlinarith [localConformalRegularScale_pos j]
  have hCast := (hMass.const_mul (f p)).add hZero
  have hEq (j : ℕ) :
      f p*(∫ y,J j y ∂ν)+(∫ y,(f y-f p)*J j y ∂ν)=∫ y,f y*J j y ∂ν := by
    simp_rw [sub_mul]
    rw [integral_sub (hFI j) ((hJI j).const_mul _),integral_const_mul]
    ring
  change Tendsto (fun j=>∫ y,f y*J j y ∂ν) atTop (𝓝 (C*f p))
  rw [mul_comm C]
  simpa only [add_zero] using hCast.congr hEq

end YauGap.Sampling
