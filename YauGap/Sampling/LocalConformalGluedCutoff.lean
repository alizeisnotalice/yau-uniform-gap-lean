module

public import YauGap.Sampling.LocalConformalProduct
public import YauGap.Limit.GluedGreenDistribution

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Separation
open Filter Set MeasureTheory Metric YauGap.Limit
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n→Bool}

theorem local_glued_sphere_integrable (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (B : Bool→E (n+2)→F) (hB : ∀s,Continuous (B s)) :
    Integrable (glueSphereRegions M c B) (sphereVolume n) := by
  rw [←sphereVolume_eq_twoSided hM]
  exact integrableOn_glueSphereRegions hM hc (fun s=>(hB s).continuousOn)

/-- Cutoff derivatives may be transferred to the *actual* smooth
chamber representatives. This removes all differentiated singular
Green terms from the first limiting identity. -/
theorem local_glued_cutoff_product (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (B : Bool→E (n+2)→ℝ) (hB : ∀s,ContDiff ℝ ∞ (B s)) (hTrace : EqOn (B false) (B true) M)
    (g χ : E (n+2)→ℝ) (hg : ContDiff ℝ ∞ g) (hχ : ContDiff ℝ ∞ χ) :
    let Z:=glueSphereRegions M c B
    let DZ:=glueSphereRegions M c (roundGradient∘B)
    (∫ y,Z y*(-roundLaplacian (fun z=>χ z*g z) y+
        localConformalMass n*(χ y*g y)) ∂sphereVolume n) =
      (∫ y,Z y*χ y*(-roundLaplacian g y+localConformalMass n*g y) ∂sphereVolume n)+
      (∫ y,g y*(Z y*roundLaplacian χ y+2*⟪DZ y,roundGradient χ y⟫_ℝ) ∂sphereVolume n) := by
  let ν:=sphereVolume n
  let Z:=glueSphereRegions M c B
  let DZ:=glueSphereRegions M c (roundGradient∘B)
  let H:=fun y=>Z y*χ y*(-roundLaplacian g y+localConformalMass n*g y)
  let T:=fun y=>Z y*g y*roundLaplacian χ y
  let Q:=fun y=>Z y*⟪roundGradient g y,roundGradient χ y⟫_ℝ
  let U:=fun y=>g y*⟪DZ y,roundGradient χ y⟫_ℝ
  have hAE : ∀ᵐ y ∂ν,y∈sphere (0:E (n+2)) 1\M := by
    rw [show ν=sphereVolume n from rfl,←sphereVolume_eq_twoSided hM]
    exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
  have hRegion : ∀ᵐ y ∂ν,y∈region M c false∨y∈region M c true := by
    filter_upwards [hAE] with y hy
    rw [←region_union M c] at hy
    exact hy
  have hInt (F₀ : Bool→E (n+2)→ℝ) (hF : ∀s,Continuous (F₀ s)) (f : E (n+2)→ℝ)
      (hEq : ∀ s y,y∈region M c s→ f y=F₀ s y) : Integrable f ν := by
    refine (local_glued_sphere_integrable hM hc F₀ hF).congr ?_
    filter_upwards [hRegion] with y hy
    exact hy.elim (fun hs=>(eqOn_glueSphereRegions F₀ false hs).trans (hEq false y hs).symm)
      (fun hs=>(eqOn_glueSphereRegions F₀ true hs).trans (hEq true y hs).symm)
  have hGradG : Continuous (roundGradient g) := continuous_iff_continuousAt.mpr
    (fun y=>(contDiffAt_sphereProjectedGradient_of_contDiffAt hg.contDiffAt).continuousAt)
  have hGradχ : Continuous (roundGradient χ) := continuous_iff_continuousAt.mpr
    (fun y=>(contDiffAt_sphereProjectedGradient_of_contDiffAt hχ.contDiffAt).continuousAt)
  have hGradB (s : Bool) : Continuous (roundGradient (B s)) := continuous_iff_continuousAt.mpr
    (fun y=>(contDiffAt_sphereProjectedGradient_of_contDiffAt (hB s).contDiffAt).continuousAt)
  have hHI : Integrable H ν := hInt (fun s y=>B s y*χ y*(-roundLaplacian g y+localConformalMass n*g y))
    (fun s=>((hB s).continuous.mul hχ.continuous).mul
      ((continuous_roundLaplacian hg).neg.add (continuous_const.mul hg.continuous))) H
    (fun s y hy=>by dsimp [H,Z];rw [eqOn_glueSphereRegions B s hy])
  have hTI : Integrable T ν := hInt (fun s y=>B s y*g y*roundLaplacian χ y)
    (fun s=>((hB s).continuous.mul hg.continuous).mul (continuous_roundLaplacian hχ)) T
    (fun s y hy=>by dsimp [T,Z];rw [eqOn_glueSphereRegions B s hy])
  have hQI : Integrable Q ν := hInt (fun s y=>B s y*⟪roundGradient g y,roundGradient χ y⟫_ℝ)
    (fun s=>(hB s).continuous.mul (hGradG.inner hGradχ)) Q
    (fun s y hy=>by dsimp [Q,Z];rw [eqOn_glueSphereRegions B s hy])
  have hUI : Integrable U ν := hInt (fun s y=>g y*⟪roundGradient (B s) y,roundGradient χ y⟫_ℝ)
    (fun s=>hg.continuous.mul ((hGradB s).inner hGradχ)) U
    (fun s y hy=>by dsimp [U,DZ];rw [eqOn_glueSphereRegions (roundGradient∘B) s hy];rfl)
  have hStokes := YauGap.Limit.glued_chambers_green hM hc
    (fun s y=>g y*B s y) (fun s=>hg.mul (hB s))
    (fun y hy=>by change g y*B false y=g y*B true y;rw [hTrace hy]) hχ
  have hLeft : (∫ y,glueSphereRegions M c (fun s y=>g y*B s y) y*roundLaplacian χ y ∂ν)=
      ∫ y,T y ∂ν := by
    apply integral_congr_ae
    filter_upwards [hRegion] with y hy
    have hS (s : Bool) (hs : y∈region M c s) :=
      eqOn_glueSphereRegions (fun s y=>g y*B s y) s hs
    rcases hy with hy|hy
    · rw [hS false hy];dsimp [T,Z];rw [eqOn_glueSphereRegions B false hy];ring
    · rw [hS true hy];dsimp [T,Z];rw [eqOn_glueSphereRegions B true hy];ring
  have hRight : (∫ y,⟪glueSphereRegions M c (roundGradient∘fun s y=>g y*B s y) y,roundGradient χ y⟫_ℝ ∂ν)=
      ∫ y,U y+Q y ∂ν := by
    apply integral_congr_ae
    filter_upwards [hRegion] with y hy
    have hSide (s : Bool) (hs : y∈region M c s) :
      ⟪glueSphereRegions M c (roundGradient∘fun s y=>g y*B s y) y,roundGradient χ y⟫_ℝ=U y+Q y := by
      rw [eqOn_glueSphereRegions (roundGradient∘fun s y=>g y*B s y) s hs]
      change ⟪roundGradient (fun y=>g y*B s y) y,roundGradient χ y⟫_ℝ=U y+Q y
      rw [local_roundGradient_mul (hg.differentiable (by simp)) ((hB s).differentiable (by simp))]
      dsimp [U,Q,Z,DZ]
      rw [eqOn_glueSphereRegions B s hs,eqOn_glueSphereRegions (roundGradient∘B) s hs,
        inner_add_left,real_inner_smul_left,real_inner_smul_left]
      rfl
    exact hy.elim (hSide false) (hSide true)
  rw [hLeft,hRight,integral_add hUI hQI] at hStokes
  have hEqL :
    (∫ y,Z y*(-roundLaplacian (fun z=>χ z*g z) y+
        localConformalMass n*(χ y*g y)) ∂ν)=∫ y,H y-T y-2*Q y ∂ν := by
    apply integral_congr_ae
    filter_upwards [hAE] with y hy
    rw [local_roundLaplacian_mul hχ hg y (mem_sphere_zero_iff_norm.mp hy.1)]
    dsimp [H,T,Q]
    rw [real_inner_comm (roundGradient g y) (roundGradient χ y)]
    ring
  have hEqR : (∫ y,g y*(Z y*roundLaplacian χ y+2*⟪DZ y,roundGradient χ y⟫_ℝ) ∂ν)=
      ∫ y,T y+2*U y ∂ν := by
    apply integral_congr_ae
    exact ae_of_all _ fun y=>by dsimp [T,U];ring
  change _=(∫ y,H y ∂ν)+_
  rw [hEqL,hEqR]
  have hsub : Integrable (fun y=>H y-T y) ν := hHI.sub hTI
  have h2Q : Integrable (fun y=>2*Q y) ν := hQI.const_mul 2
  have h2U : Integrable (fun y=>2*U y) ν := hUI.const_mul 2
  rw [integral_sub hsub h2Q,integral_sub hHI hTI,integral_add hTI h2U,integral_const_mul,integral_const_mul]
  linarith

end YauGap.Sampling
