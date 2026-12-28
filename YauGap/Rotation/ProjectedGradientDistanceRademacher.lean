module

public import YauGap.Rotation.ProjectedGradientDistanceGeometry
public import YauGap.Sampling.VolumeSphereChartTransfer
public import YauGap.Hodge.RadialField
public import YauGap.Hodge.GradientJetEstimate
public import YauGap.Rotation.ExponentialSphereHausdorff
public import Mathlib.Analysis.Calculus.Rademacher

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric YauGap Geometry Sampling Hodge Harmonic
open scoped ContDiff Topology ENNReal NNReal InnerProductSpace
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => E (n+2)
local notation "S" => RoundSphere n

/-- The chart derivative of a Lipschitz scalar on the sphere is an
ambient derivative of its radial extension at the chart point. This uses
the actual inverse spherical projection on a neighborhood, not an ambient
Lebesgue-a.e. statement on a null sphere. -/
theorem projectedDistance_radialDiff_of_chart (p:V) (hp:‖p‖=1)
    {u:(ℝ∙p)ᗮ} (hu:‖u‖<1/4) {ψ:V→ℝ}
    (hDiff:DifferentiableAt ℝ (ψ∘sphereVolumeChart p) u) :
    DifferentiableAt ℝ (radialExtension ψ) (sphereVolumeChart p u) := by
  let x:=sphereVolumeChart p u
  have hx:‖x‖=1:=norm_sphereVolumeChart_eq_one p hp u (by linarith)
  have hx₀:x≠0:=by intro he; simp [he] at hx
  let P:V→L[ℝ] (ℝ∙p)ᗮ := ((ℝ∙p)ᗮ).orthogonalProjectionOnto
  let F:=P∘radialRetraction
  have hF:ContDiffAt ℝ ∞ F x:=P.contDiff.contDiffAt.comp x (contDiffAt_radialRetraction hx₀)
  have hFu:F x=u:=by
    simp only [F,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hx,P,x,sphereVolumeChart_projection]
  have hxb:dist x p<1/2:=by
    have h0:u∈ball (0:(ℝ∙p)ᗮ) (1/2):=by rw [mem_ball,dist_zero_right];linarith
    have h:dist (sphereVolumeChart p u) (sphereVolumeChart p (0:(ℝ∙p)ᗮ))≤(2:ℝ)*dist u 0:=
      (lipschitzOnWith_sphereVolumeChart p hp).dist_le_mul u h0 0 (mem_ball_self (by norm_num))
    rw [sphereVolumeChart_zero,dist_zero_right] at h
    dsimp [x];linarith
  have hNear:∀ᶠ z in 𝓝 x,radialRetraction z∈ball p (1/2) := by
    have hR:ContinuousAt radialRetraction x:=(contDiffAt_radialRetraction (k:=∞) hx₀).continuousAt
    apply hR.eventually
    rw [radialRetraction_eq_self_of_norm_eq_one hx]
    exact isOpen_ball.mem_nhds hxb
  have hNZ:∀ᶠ z in 𝓝 x,z≠0:=isOpen_compl_singleton.mem_nhds hx₀
  have he:(ψ∘sphereVolumeChart p)∘F=ᶠ[𝓝 x] radialExtension ψ := by
    filter_upwards [hNear,hNZ] with z hz hz₀
    have hs:radialRetraction z∈sphere (0:V) 1:=mem_sphere_zero_iff_norm.mpr (norm_radialRetraction hz₀)
    obtain ⟨w,hw,hwEq⟩:=(sphereVolumeChart_ball_sandwich p hp
      (r:=1/2) (by norm_num) (by norm_num)).2 ⟨hs,hz⟩
    have hPw:P (radialRetraction z)=w:=by rw [←hwEq];exact sphereVolumeChart_projection p w
    change ψ (sphereVolumeChart p (P (radialRetraction z)))=ψ (radialRetraction z)
    rw [hPw,hwEq]
  have hdd:DifferentiableAt ℝ (ψ∘sphereVolumeChart p) (F x):=hFu ▸ hDiff
  exact (hdd.comp x (hF.differentiableAt (by simp))).congr_of_eventuallyEq he.symm

/-- Rademacher with the actual spherical Hausdorff volume: cover compact
sphere by finitely many Lipschitz graph charts and transfer their null
nondifferentiability sets by the dimension-(n+1) Hausdorff estimate. -/
theorem projectedDistance_ae_radialDiff {ψ:V→ℝ} {K:ℝ≥0} (hψ:LipschitzWith K ψ) :
    ∀ᵐ q ∂sphereVolume n,DifferentiableAt ℝ (radialExtension ψ) q := by
  classical
  let bad: Set V := {q|¬DifferentiableAt ℝ (radialExtension ψ) q}
  let Ω := sphere (0:V) 1
  have hCap (p:Ω) : (μHE[n+1] : Measure V) (bad∩(Ω∩ball p.val (1/4)))=0 := by
    let T := (ℝ∙p.val)ᗮ
    let C := sphereVolumeChart p.val
    have hp:‖p.val‖=1:=mem_sphere_zero_iff_norm.mp p.property
    have hp₀:p.val≠0:=by intro he; simp [he] at hp
    have : Fact (Module.finrank ℝ V=(n+1)+1):=⟨finrank_euclideanSpace_fin⟩
    have hT:Module.finrank ℝ T=n+1:=Submodule.finrank_orthogonal_span_singleton hp₀
    let B:T→Prop := fun u=>u∈ball (0:T) (1/4) ∧ ¬DifferentiableAt ℝ (ψ∘C) u
    have hLip : LipschitzOnWith (K*2) (ψ∘C) (ball (0:T) (1/4)) :=
      hψ.comp_lipschitzOnWith ((lipschitzOnWith_sphereVolumeChart p.val hp).mono (ball_subset_ball (show (1/4:ℝ)≤1/2 by norm_num)))
    have hnull : (volume:Measure T) {u|B u}=0 := by
      have hAE:∀ᵐ u ∂(volume:Measure T),u∈ball (0:T) (1/4)→DifferentiableAt ℝ (ψ∘C) u := by
        filter_upwards [hLip.ae_differentiableWithinAt_of_mem (μ:=volume)] with u hu hs
        exact (hu hs).differentiableAt (isOpen_ball.mem_nhds hs)
      apply measure_mono_null _ (ae_iff.mp hAE)
      intro u hu
      exact fun h=>hu.2 (h hu.1)
    have hNullHE:(μHE[n+1]:Measure T) {u|B u}=0:=by
      rw [←hT,InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
      exact hnull
    have hImg : (μHE[n+1]:Measure V) (C '' {u|B u})=0 := by
      apply le_antisymm _ bot_le
      have hl : LipschitzOnWith 2 C {u|B u}:=
        (lipschitzOnWith_sphereVolumeChart p.val hp).mono
          (fun u hu=>ball_subset_ball (show (1/4:ℝ)≤1/2 by norm_num) hu.1)
      have H:=euclideanHausdorffMeasure_image_le_of_lipschitzOnWith hl (n+1)
      rw [hNullHE,mul_zero] at H
      exact H
    apply measure_mono_null _ hImg
    intro z hz
    obtain ⟨u,hu,rfl⟩:=(sphereVolumeChart_ball_sandwich p.val hp (r:=1/4)
      (by norm_num) (by norm_num)).2 hz.2
    refine ⟨u,⟨hu,?_⟩,rfl⟩
    intro h
    exact hz.1 (projectedDistance_radialDiff_of_chart p.val hp (mem_ball_zero_iff.mp hu) h)
  have hCovers : Ω⊆⋃ p:Ω,ball p.val (1/4) := fun y hy=>mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (by norm_num)⟩
  obtain ⟨I,hI⟩ := (isCompact_sphere (0:V) 1).elim_finite_subcover
    (fun p:Ω=>ball p.val (1/4)) (fun _=>isOpen_ball) hCovers
  have hSub:bad∩Ω⊆⋃ p:I,bad∩(Ω∩ball p.val.val (1/4)):=by
    intro q hq
    obtain ⟨p,hp⟩:=mem_iUnion.mp (hI hq.2)
    obtain ⟨hpI,hpball⟩:=mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨⟨p,hpI⟩,hq.1,hq.2,hpball⟩
  rw [ae_iff]
  change sphereVolume n bad=0
  rw [sphereVolume_eq_hausdorff_restrict,Measure.restrict_apply' isClosed_sphere.measurableSet]
  exact measure_mono_null hSub (measure_iUnion_null fun p:I=>hCap p.val)

end YauGap.Rotation
