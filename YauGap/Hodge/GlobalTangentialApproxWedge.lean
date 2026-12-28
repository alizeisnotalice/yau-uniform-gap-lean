module

public import YauGap.Hodge.GlobalTangentialApproxCollar

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function Metric Set Topology
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n→Bool}

/-- The actual smooth transverse coordinate controls the jump wedge
linearly on each genuine compact collar; there is no derivative bound
assumption on the approximating fields. -/
theorem tangentialApproxCollar_wedge_bound (hM : Hypersurface M)
    {q : LocalAmbient n} (P : TangentialApproxCollar M c q)
    (W : LocalAmbient n→LocalAmbient n) (hW : ContDiff ℝ ∞ W)
    (hCommon : ∀ q∈M,surfaceTangent M q (radialTangentField W q)=0)
    (u v : LocalAmbient n) :
    ∃ C : ℝ, 0≤C ∧ ∀ y∈unitSphere n, y∈P.W →
      |tangentialJumpWedge (Prod.snd∘P.coord) W u v y|≤C*|(P.coord y).2| := by
  let τ := Prod.snd ∘ P.coord
  let K := closedBall (P.x, (0:ℝ)) P.r
  let G := (tangentialJumpWedge τ W u v) ∘ P.param
  have hτ (y : LocalAmbient n) (hy : y∈P.O) : ContDiffAt ℝ ∞ τ y :=
    contDiff_snd.contDiffAt.comp y (P.smoothCoord.contDiffAt (P.openO.mem_nhds hy))
  have hGs (p : LocalModel n×ℝ) (hp : p∈K) : ContDiffAt ℝ ∞ G p := by
    have hQ := P.closedParam p hp
    have hQ₀ : P.param p≠0 := by intro h; simp [h] at hQ
    have hR : ContDiffAt ℝ ∞ (roundGradient τ) (P.param p) :=
      contDiffAt_sphereProjectedGradient_of_contDiffAt (hτ _ hQ.1)
    have hT : ContDiffAt ℝ ∞ (radialTangentField W) (P.param p) :=
      contDiffAt_radialTangentField hQ₀ hW.contDiffAt
    have hA : ContDiffAt ℝ ∞ (tangentialJumpWedge τ W u v) (P.param p) :=
      ((contDiffAt_const.inner ℝ hT).mul (hR.inner ℝ contDiffAt_const)).sub
        ((contDiffAt_const.inner ℝ hT).mul (hR.inner ℝ contDiffAt_const))
    exact hA.comp _ (P.smoothParam p hp)
  have hcG : ContinuousOn (fderiv ℝ G) K := fun p hp =>
    ((hGs p hp).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hcG
  let C' := max C 0
  have hC' : 0≤C' := le_max_right _ _
  refine ⟨C',hC',?_⟩
  intro y hyS hyW
  obtain ⟨hp,hpy⟩ := P.inverse y hyS hyW
  let p := P.coord y
  let p₀ : LocalModel n×ℝ := (p.1,0)
  have hp₀ : p₀∈K := by
    have hp' : dist p (P.x,0)≤P.r := hp
    rw [Prod.dist_eq] at hp'
    change dist p₀ (P.x,0)≤P.r
    rw [Prod.dist_eq]
    change max (dist p.1 P.x) (dist (0:ℝ) 0)≤P.r
    simp only [dist_self,max_le_iff]
    exact ⟨(max_le_iff.mp hp').1,P.posr.le⟩
  have hq₀ := P.closedParam p₀ hp₀
  have hWall : P.param p₀∈M := hq₀.2.2.2.mpr rfl
  have hZero : ∀ᶠ z in 𝓝[M] (P.param p₀),τ z=0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (P.openO.mem_nhds hq₀.1),self_mem_nhdsWithin] with z hz hzM
    exact (P.interface z (hM.2.2.1 _ hzM) hz).mp hzM
  have hG₀ : G p₀=0 :=
    tangentialJumpWedge_zero_on_wall hM hWall ((hτ _ hq₀.1).differentiableAt (by simp)) hZero W (hCommon _ hWall) u v
  have hd : ∀ z∈K,DifferentiableAt ℝ G z := fun z hz=>(hGs z hz).differentiableAt (by simp)
  have hb : ∀ z∈K,‖fderiv ℝ G z‖≤C' := fun z hz=>(hC z hz).trans (le_max_left _ _)
  have hMV := Convex.norm_image_sub_le_of_norm_fderiv_le hd hb (convex_closedBall (P.x,0) P.r) hp₀ hp
  rw [hG₀,sub_zero,Real.norm_eq_abs] at hMV
  have hdist : ‖p-p₀‖=|p.2| := by
    rw [← dist_eq_norm,Prod.dist_eq]
    change max (dist p.1 p.1) (dist p.2 (0:ℝ))=_
    rw [dist_self,Real.dist_eq,sub_zero,max_eq_right (abs_nonneg _)]
  rw [hdist] at hMV
  change |tangentialJumpWedge τ W u v (P.param p)|≤C'*|p.2| at hMV
  rw [hpy] at hMV
  exact hMV

end YauGap.Hodge
