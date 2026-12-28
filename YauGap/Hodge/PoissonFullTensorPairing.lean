module

public import YauGap.Hodge.PoissonFullTensorDivergence
public import YauGap.Hodge.WeakHessianJump
public import YauGap.Hodge.WholeSphereStokes

@[expose] public noncomputable section
open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Set Metric Filter Function MeasureTheory
open YauGap.Geometry YauGap.Separation YauGap.Harmonic YauGap.Limit

namespace YauGap.Hodge

variable {n : ℕ}
local notation "V" => LocalAmbient n
local notation "e" => EuclideanSpace.basisFun (Fin (n+2)) ℝ

def poissonTensorRankPair (H : V→V→L[ℝ]V) (W : V→V) (i : Fin (n+2)) (q : V) : ℝ :=
  ⟪covariantDerivative W q (radialTangentField (fun _ : V=>e i) q),
    radialTangentField (fun y=>H y (e i)) q⟫_ℝ+
  ⟪radialTangentField W q,covariantDerivative (fun y=>H y (e i)) q
    (radialTangentField (fun _ : V=>e i) q)⟫_ℝ+
  ⟪radialTangentField W q,radialTangentField (fun y=>H y (e i)) q⟫_ℝ*
    sphereDivergence (radialTangentField (fun _ : V=>e i)) q

/-- Finite rank expansion of the intrinsic tensor pairing and divergence. -/
theorem poissonTensor_rank_sum (H : V→V→L[ℝ]V) (W : V→V) (q : V)
    (hq : ‖q‖=1) (hTan : ∀ u, ⟪q,H q u⟫_ℝ=0) :
    (∑ i,poissonTensorRankPair H W i q)=
      ⟪covariantCoordinates (covariantDerivative W q),covariantCoordinates (H q)⟫_ℝ+
      ⟪radialTangentField W q,poissonFullTensorDiv H q⟫_ℝ := by
  rw [poissonTensor_covariant_pair,poissonFullTensorDiv,poissonTensorDivBasis,inner_sum,
    ←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hZ : radialTangentField (fun y=>H y (e i)) q=H q (e i) := by
    exact radialTangentField_eq _ hq (hTan (e i))
  have hD : covariantDerivative W q (sphereTangentProjection q (e i))=
      covariantDerivative W q (e i) := by
    rw [sphereTangentProjection_apply,map_sub,map_smul,covariantDerivative_position,smul_zero,sub_zero]
  unfold poissonTensorRankPair poissonTensorDivRow
  rw [poissonTensor_constant_tangent q _ hq,hD,hZ,sphereDivergence_radial_eq_traceCovariant,
    inner_add_right,real_inner_smul_right]
  ring

theorem poissonTensor_normal_sum (H : V→V→L[ℝ]V) (q ν : V) (hq : ‖q‖=1)
    (hν : ⟪q,ν⟫_ℝ=0) (hH : ∀ u,⟪q,H q u⟫_ℝ=0) (b : ℝ) :
    (∑ i,b*⟪ν,radialTangentField (fun _ : V=>e i) q⟫_ℝ*
       ⟪ν,radialTangentField (fun y=>H y (e i)) q⟫_ℝ)=b*⟪ν,H q ν⟫_ℝ := by
  have hZ (i : Fin (n+2)) : radialTangentField (fun y=>H y (e i)) q=H q (e i) := by
    exact radialTangentField_eq _ hq (hH (e i))
  have hY (i : Fin (n+2)) : ⟪ν,radialTangentField (fun _ : V=>e i) q⟫_ℝ=⟪ν,e i⟫_ℝ := by
    rw [poissonTensor_constant_tangent q _ hq,sphereTangentProjection_apply,inner_sub_right,
      real_inner_smul_right,show ⟪ν,q⟫_ℝ=0 from (real_inner_comm q ν).trans hν,mul_zero,sub_zero]
  simp_rw [hY,hZ,mul_assoc,←Finset.mul_sum]
  congr 1
  calc
    _ = ∑ i,⟪ν,H q (⟪e i,ν⟫_ℝ • e i)⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,real_inner_smul_right,real_inner_comm ν (e i)]
    _ = _ := by rw [←inner_sum,←map_sum,(EuclideanSpace.basisFun (Fin (n+2)) ℝ).sum_repr']

/-- Pointwise derivative of the rank-one test vector used in Stokes.
This lemma works on each chamber separately and on the whole sphere. -/
theorem poissonTensor_rank_divergence (H : V→V→L[ℝ]V) (W : V→V)
    (i : Fin (n+2)) (q : V) (hq : ‖q‖=1)
    (hW : ContDiffAt ℝ ∞ W q) (hH : ContDiff ℝ ∞ H) :
    sphereDivergence (fun y=>⟪radialTangentField W y,
      radialTangentField (fun z=>H z (e i)) y⟫_ℝ •
      radialTangentField (fun _ : V=>e i) y) q=poissonTensorRankPair H W i q := by
  let A := radialTangentField W
  let B := radialTangentField (fun z=>H z (e i))
  let C := radialTangentField (fun _ : V=>e i)
  have hq0 : q≠0 := by intro h; simp [h] at hq
  have ha : DifferentiableAt ℝ A q := (contDiffAt_radialTangentField hq0
    (by rw [radialRetraction_eq_self_of_norm_eq_one hq]; exact hW)).differentiableAt (by simp)
  have hb : DifferentiableAt ℝ B q := (contDiffAt_radialTangentField hq0
    (hH.clm_apply contDiff_const).contDiffAt).differentiableAt (by simp)
  have hc : DifferentiableAt ℝ C q := (contDiffAt_radialTangentField hq0
    (contDiff_const (c:=e i) : ContDiff ℝ ∞ (fun _ : V=>e i)).contDiffAt).differentiableAt (by simp)
  have ht : ⟪C q,q⟫_ℝ=0 := (real_inner_comm _ _).trans (inner_radialTangentField_position _ _)
  change sphereDivergence (fun y=>⟪A y,B y⟫_ℝ • C y) q=_
  rw [sphereDivergence_smul hc (ha.inner ℝ hb) ht, fderiv_inner_apply ℝ ha hb]
  unfold poissonTensorRankPair
  change _=⟪covariantDerivative W q (C q),B q⟫_ℝ+
    ⟪A q,covariantDerivative (fun y=>H y (e i)) q (C q)⟫_ℝ+
     ⟪A q,B q⟫_ℝ*sphereDivergence C q
  have h1 : ⟪covariantDerivative W q (C q),B q⟫_ℝ=⟪fderiv ℝ A q (C q),B q⟫_ℝ := calc
    _=⟪B q,covariantDerivative W q (C q)⟫_ℝ := real_inner_comm _ _
    _=⟪B q,fderiv ℝ A q (C q)⟫_ℝ := covariantDerivative_tangent_component _
      (inner_radialTangentField_position _ _) _
    _=_ := real_inner_comm _ _
  have h2 : ⟪A q,covariantDerivative (fun y=>H y (e i)) q (C q)⟫_ℝ=
      ⟪A q,fderiv ℝ B q (C q)⟫_ℝ := covariantDerivative_tangent_component _
      (inner_radialTangentField_position _ _) _
  rw [h1,h2]
  ring

theorem poissonTensor_rank_continuousAt (H : V→V→L[ℝ]V) (W : V→V)
    (i : Fin (n+2)) (q : V) (hq : ‖q‖=1)
    (hW : ContDiffAt ℝ ∞ W q) (hH : ContDiff ℝ ∞ H) :
    ContinuousAt (poissonTensorRankPair H W i) q := by
  let A := radialTangentField W
  let B := radialTangentField (fun z=>H z (e i))
  let C := radialTangentField (fun _ : V=>e i)
  have hq0 : q≠0 := by intro h; simp [h] at hq
  have ha : ContDiffAt ℝ ∞ A q := contDiffAt_radialTangentField hq0
    (by rw [radialRetraction_eq_self_of_norm_eq_one hq]; exact hW)
  have hb : ContDiffAt ℝ ∞ B q := contDiffAt_radialTangentField hq0
    (hH.clm_apply contDiff_const).contDiffAt
  have hc : ContDiffAt ℝ ∞ C q := contDiffAt_radialTangentField hq0 (contDiff_const (c:=e i) : ContDiff ℝ ∞ (fun _ : V=>e i)).contDiffAt
  have hDA := (ha.continuousAt_fderiv (by simp)).clm_apply hc.continuousAt
  have hDB := (hb.continuousAt_fderiv (by simp)).clm_apply hc.continuousAt
  have hP {D : V→V} (hd : ContinuousAt D q) :
      ContinuousAt (fun y=>sphereTangentProjection y (D y)) q := by
    simp_rw [sphereTangentProjection_apply]
    have hid : ContinuousAt (fun y:V=>y) q := continuousAt_id
    have hi : ContinuousAt (fun y:V=>⟪y,D y⟫_ℝ) q := hid.inner hd
    exact hd.sub (hi.smul hid)
  exact (((hP hDA).inner hb.continuousAt).add
    (ha.continuousAt.inner (hP hDB))).add
      ((ha.continuousAt.inner hb.continuousAt).mul
        (continuousAt_sphereDivergence_of_contDiffAt (hc.of_le (by simp))))

end YauGap.Hodge
