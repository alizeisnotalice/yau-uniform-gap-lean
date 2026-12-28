module

public import YauGap.Sampling.LocalConformalApproxIdentity
public import YauGap.Sampling.LocalPositiveSourceDistribution
public import YauGap.Sampling.LocalConformalGluedCutoff
public import YauGap.Sampling.LocalConformalDifferenceLimit

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n→Bool}

/-- True boundedness of the actual glued smooth branch scalar on the
whole unit sphere (not just on the volume-a.e. open chambers). -/
theorem local_glued_sphere_bound (B : Bool→E (n+2)→ℝ) (hB : ∀s,Continuous (B s)) :
    ∃ C : ℝ,∀ y∈unitSphere n,‖glueSphereRegions M c B y‖≤C := by
  obtain ⟨C₀,h₀⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn (hB false).continuousOn
  obtain ⟨C₁,h₁⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn (hB true).continuousOn
  refine ⟨max C₀ C₁,?_⟩
  intro y hy
  classical
  unfold glueSphereRegions
  by_cases hs:y∈region M c false
  · simp only [piecewise_eq_of_mem _ _ _ hs];exact (h₀ y hy).trans (le_max_left _ _)
  · simp only [piecewise_eq_of_notMem _ _ _ hs];exact (h₁ y hy).trans (le_max_right _ _)

theorem localConformalDifference_density (n : ℕ) {ε : ℝ} (hε : 0<ε)
    (A : ℝ) (p w y : E (n+2)) :
    -roundLaplacian (localConformalRegularDifference n ε A p w) y+
      localConformalMass n*localConformalRegularDifference n ε A p w y =
      localConformalPointDensity n ε p y-A*localConformalPointDensity n ε w y := by
  unfold localConformalRegularDifference localConformalPointDensity
  have hEq : (fun z=>localConformalRegularGreen n ε p z-A*localConformalRegularGreen n ε w z)=
      fun z=>localConformalRegularGreen n ε p z+(-A)*localConformalRegularGreen n ε w z := by
    funext z;ring
  rw [hEq,roundLaplacian_add_mul (localConformalRegularGreen_contDiff n hε p)
    (localConformalRegularGreen_contDiff n hε w)]
  ring

/-- Fixed-cutoff representation, obtained from the actual weak source
equation by smooth regularization and actual glued Stokes. The second
pole lies outside the test support and its point mass disappears.
No harmonic boundary extension or Green identity is assumed. -/
theorem localConformal_fixed_cutoff (n : ℕ) (hn : 2≤n)
    {M : Set (E (n+2))} {c : Round n→Bool}
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (B : Bool→E (n+2)→ℝ) (hB : ∀s,ContDiff ℝ ∞ (B s)) (hTrace : EqOn (B false) (B true) M)
    (hZ : ContinuousOn (glueSphereRegions M c B) (unitSphere n))
    (μ : Measure (E (n+2))) [IsFiniteMeasure μ] (hμ : ∀ᵐ y ∂μ,y∈unitSphere n)
    (U : Set (E (n+2))) (b : E (n+2)→ℝ) (hb : ContinuousOn b (unitSphere n))
    (hEq : localPositiveSourceDistribution μ U (glueSphereRegions M c B) b)
    (p w : E (n+2)) (hp : ‖p‖=1) (hw : ‖w‖=1)
    (hAtomP : μ {p}=0) (hAtomW : μ {w}=0)
    (hIP : Integrable (localConformalGreen n p) μ) (hIW : Integrable (localConformalGreen n w) μ)
    (A : ℝ) (χ : E (n+2)→ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hSup : tsupport χ∩unitSphere n⊆U) (hχp : χ p=1) (hχw : χ w=0) :
    let Z:=glueSphereRegions M c B
    let DZ:=glueSphereRegions M c (roundGradient∘B)
    let G:=localConformalDifference n A p w
    localConformalNormalizer n p*Z p =
      (∫ y,G y*(χ y*b y) ∂μ)+
        (∫ y,G y*(localConformalMass n*Z y*χ y-Z y*roundLaplacian χ y
          -2*⟪DZ y,roundGradient χ y⟫_ℝ) ∂sphereVolume n) := by
  let ν:=sphereVolume n
  let : IsFiniteMeasure ν:=finite_sphereVolume n
  let Z:=glueSphereRegions M c B
  let DZ:=glueSphereRegions M c (roundGradient∘B)
  let G:=localConformalDifference n A p w
  let G₀:=fun j=>localConformalRegularDifference n (localConformalRegularScale j) A p w
  let P:=fun y=>χ y*b y
  let Q:=fun y=>localConformalMass n*Z y*χ y-Z y*roundLaplacian χ y-2*⟪DZ y,roundGradient χ y⟫_ℝ
  have hOn : ∀ᵐ y ∂ν,y∈unitSphere n := ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hP : ContinuousOn P (unitSphere n) := hχ.continuous.continuousOn.mul hb
  obtain ⟨Cₚ,hCₚ⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hP
  let L:=fun s y=>localConformalMass n*B s y*χ y-B s y*roundLaplacian χ y-
    2*⟪roundGradient (B s) y,roundGradient χ y⟫_ℝ
  have hL : ∀s,Continuous (L s) := by
    intro s
    have hB' : Continuous (roundGradient (B s)) := continuous_iff_continuousAt.mpr
      (fun y=>(contDiffAt_sphereProjectedGradient_of_contDiffAt (hB s).contDiffAt).continuousAt)
    have hχ' : Continuous (roundGradient χ) := continuous_iff_continuousAt.mpr
      (fun y=>(contDiffAt_sphereProjectedGradient_of_contDiffAt hχ.contDiffAt).continuousAt)
    exact (((continuous_const.mul (hB s).continuous).mul hχ.continuous).sub
      ((hB s).continuous.mul (continuous_roundLaplacian hχ))).sub (continuous_const.mul (hB'.inner hχ'))
  have hQL : Q=glueSphereRegions M c L := by
    funext y
    classical
    by_cases hs:y∈region M c false <;> simp [Q,L,Z,DZ,glueSphereRegions,hs]
  have hQI : Integrable Q ν := by rw [hQL];exact local_glued_sphere_integrable hM hc L hL
  obtain ⟨Cq,hCq⟩:=local_glued_sphere_bound (M:=M) (c:=c) L hL
  have hLimP := localConformalDifference_tendsto n hn μ hμ p w hp hw hAtomP hAtomW hIP hIW A P
    (local_integrable_continuousOn_sphere _ hμ P hP).1 Cₚ hCₚ
  have hLimQ := localConformalDifference_tendsto n hn ν hOn p w hp hw
    (Absorption.sphereMeasure_singleton p) (Absorption.sphereMeasure_singleton w)
    (localConformal_sphere_integrable n hn p) (localConformal_sphere_integrable n hn w) A Q hQI.1 Cq
    (fun y hy=>by rw [hQL];exact hCq y hy)
  have hLimZp := localConformalPointDensity_weak n hn p hp (fun y=>Z y*χ y)
    (hZ.mul hχ.continuous.continuousOn)
  have hLimZw := localConformalPointDensity_weak n hn w hw (fun y=>Z y*χ y)
    (hZ.mul hχ.continuous.continuousOn)
  rw [hχp,mul_one] at hLimZp
  rw [hχw,mul_zero,mul_zero] at hLimZw
  have hLeft := hLimZp.sub (hLimZw.const_mul A)
  have hRight := hLimP.add hLimQ
  have hIdentity (j : ℕ) :
      (∫ y,(Z y*χ y)*localConformalPointDensity n (localConformalRegularScale j) p y ∂ν)-
        A*(∫ y,(Z y*χ y)*localConformalPointDensity n (localConformalRegularScale j) w y ∂ν)=
      (∫ y,G₀ j y*P y ∂μ)+(∫ y,G₀ j y*Q y ∂ν) := by
    let g:=G₀ j
    have hε:=localConformalRegularScale_pos j
    have hg : ContDiff ℝ ∞ g := localConformalRegularDifference_contDiff n hε A p w
    have hTest : tsupport (fun y=>χ y*g y)∩unitSphere n⊆U :=
      (inter_subset_inter_left _ tsupport_mul_subset_left).trans hSup
    have hEqj := hEq (fun y=>χ y*g y) (hχ.mul hg) hTest
    have hStokes := local_glued_cutoff_product hM hc B hB hTrace g χ hg hχ
    -- Every integrand is bounded on the compact sphere at this fixed smooth scale.
    have hJp : Integrable (fun y=>(Z y*χ y)*localConformalPointDensity n (localConformalRegularScale j) p y) ν :=
      local_integrable_continuousOn_sphere _ hOn _ ((hZ.mul hχ.continuous.continuousOn).mul
        (localConformalPointDensity_continuous n hε p).continuousOn)
    have hJw : Integrable (fun y=>(Z y*χ y)*localConformalPointDensity n (localConformalRegularScale j) w y) ν :=
      local_integrable_continuousOn_sphere _ hOn _ ((hZ.mul hχ.continuous.continuousOn).mul
        (localConformalPointDensity_continuous n hε w).continuousOn)
    have hL₁ : (∫ y,Z y*(-roundLaplacian (fun z=>χ z*g z) y+localConformalMass n*(χ y*g y)) ∂ν)=
        -(∫ y,Z y*roundLaplacian (fun z=>χ z*g z) y ∂ν)+
          (∫ y,g y*(localConformalMass n*Z y*χ y) ∂ν) := by
      have hEq₁ : (∫ y,Z y*(-roundLaplacian (fun z=>χ z*g z) y+localConformalMass n*(χ y*g y)) ∂ν)=
          ∫ y,-(Z y*roundLaplacian (fun z=>χ z*g z) y)+g y*(localConformalMass n*Z y*χ y) ∂ν := by
        apply integral_congr_ae;exact ae_of_all _ fun y=>by ring
      rw [hEq₁,integral_add,integral_neg]
      · exact (local_integrable_continuousOn_sphere _ hOn _ (hZ.mul
          (continuous_roundLaplacian (hχ.mul hg)).continuousOn)).neg
      · exact local_integrable_continuousOn_sphere _ hOn _ (hg.continuous.continuousOn.mul
          ((continuousOn_const.mul hZ).mul hχ.continuous.continuousOn))
    change (∫ y,Z y*(-roundLaplacian (fun z=>χ z*g z) y+localConformalMass n*(χ y*g y)) ∂ν)=
      (∫ y,Z y*χ y*(-roundLaplacian g y+localConformalMass n*g y) ∂ν)+
      (∫ y,g y*(Z y*roundLaplacian χ y+2*⟪DZ y,roundGradient χ y⟫_ℝ) ∂ν) at hStokes
    change (∫ y,Z y*roundLaplacian (fun z=>χ z*g z) y ∂ν)=-(∫ y,b y*(χ y*g y) ∂μ) at hEqj
    rw [hL₁,hEqj,neg_neg] at hStokes
    have hL₂ : (∫ y,b y*(χ y*g y) ∂μ)=(∫ y,g y*P y ∂μ) := by
      apply integral_congr_ae;exact ae_of_all _ fun y=>by dsimp [P];ring
    rw [hL₂] at hStokes
    have hL₃ : (∫ y,Z y*χ y*(-roundLaplacian g y+localConformalMass n*g y) ∂ν)=
        (∫ y,(Z y*χ y)*localConformalPointDensity n (localConformalRegularScale j) p y ∂ν)-
        A*(∫ y,(Z y*χ y)*localConformalPointDensity n (localConformalRegularScale j) w y ∂ν) := by
      rw [←integral_const_mul,←integral_sub hJp (hJw.const_mul A)]
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by
        dsimp [g,G₀]
        rw [localConformalDifference_density n hε]
        ring
    rw [hL₃] at hStokes
    have hC₀ : Integrable (fun y=>g y*(localConformalMass n*Z y*χ y)) ν :=
      local_integrable_continuousOn_sphere _ hOn _ (hg.continuous.continuousOn.mul
        ((continuousOn_const.mul hZ).mul hχ.continuous.continuousOn))
    have hC₁ : Integrable (fun y=>g y*(Z y*roundLaplacian χ y+2*⟪DZ y,roundGradient χ y⟫_ℝ)) ν := by
      have hD : (fun y=>g y*(Z y*roundLaplacian χ y+2*⟪DZ y,roundGradient χ y⟫_ℝ))=
          glueSphereRegions M c (fun s y=>g y*(B s y*roundLaplacian χ y+2*⟪roundGradient (B s) y,roundGradient χ y⟫_ℝ)) := by
        funext y
        classical
        by_cases hs:y∈region M c false <;> simp [Z,DZ,glueSphereRegions,hs]
      rw [hD]
      apply local_glued_sphere_integrable hM hc
      intro s
      have hB' : Continuous (roundGradient (B s)):=continuous_iff_continuousAt.mpr
        (fun y=>(contDiffAt_sphereProjectedGradient_of_contDiffAt (hB s).contDiffAt).continuousAt)
      have hχ' : Continuous (roundGradient χ):=continuous_iff_continuousAt.mpr
        (fun y=>(contDiffAt_sphereProjectedGradient_of_contDiffAt hχ.contDiffAt).continuousAt)
      exact hg.continuous.mul (((hB s).continuous.mul (continuous_roundLaplacian hχ)).add
        (continuous_const.mul (hB'.inner hχ')))
    have hL₄ : (∫ y,g y*Q y ∂ν)=(∫ y,g y*(localConformalMass n*Z y*χ y) ∂ν)-
      ∫ y,g y*(Z y*roundLaplacian χ y+2*⟪DZ y,roundGradient χ y⟫_ℝ) ∂ν := by
      rw [←integral_sub hC₀ hC₁]
      apply integral_congr_ae
      exact ae_of_all _ fun y=>by dsimp [Q];ring
    rw [hL₄]
    linarith
  have hLeft' : Tendsto (fun j=>(∫ y,G₀ j y*P y ∂μ)+(∫ y,G₀ j y*Q y ∂ν))
      atTop (𝓝 (localConformalNormalizer n p*Z p)) := by
    simpa only [mul_zero,sub_zero] using hLeft.congr hIdentity
  exact tendsto_nhds_unique hLeft' hRight

end YauGap.Sampling
