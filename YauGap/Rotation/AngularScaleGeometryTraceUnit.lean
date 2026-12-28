module
public import YauGap.Rotation.ProjectorSphereTrace
public import YauGap.Rotation.ProjectorVariableActualPatchCover
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
namespace YauGap.Rotation
open Geometry Hodge Harmonic Sampling

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "T" x => (ℝ ∙ x)ᗮ

/-- All tangent coordinate unit balls have one fixed Euclidean Haar
volume, not a chart- or surface-dependent normalizer. -/
theorem angularScale_trace_unitVolume (x:V)(hx:‖x‖=1):
    (volume (closedBall (0:T x) 1)).toReal =
      (volume (closedBall (0:EuclideanSpace ℝ (Fin (n+1))) 1)).toReal:=by
  have hx0:x≠0:=by intro h;rw [h,norm_zero] at hx;norm_num at hx
  have :Fact (Module.finrank ℝ V=n+1+1):=⟨by simp⟩
  have hd:Module.finrank ℝ (T x)=n+1:=Submodule.finrank_orthogonal_span_singleton hx0
  let b:OrthonormalBasis (Fin (n+1)) ℝ (T x):=(stdOrthonormalBasis ℝ (T x)).reindex (finCongr hd)
  let e:=b.repr
  have hm:=LinearIsometryEquiv.measurePreserving e
  have hPre:e ⁻¹' closedBall (0:EuclideanSpace ℝ (Fin (n+1))) 1=closedBall (0:T x) 1:=by
    ext z
    change dist (e z) 0≤1 ↔ dist z 0≤1
    rw [←e.map_zero,e.isometry.dist_eq]
  have h:=hm.measure_preimage (measurableSet_closedBall : MeasurableSet (closedBall (0:EuclideanSpace ℝ (Fin (n+1))) 1)).nullMeasurableSet
  rw [hPre] at h
  exact congrArg ENNReal.toReal h

/-- Actual cutoff in the tangent chart, simply the fixed dimension
ambient bump restricted to the isometric tangent subspace. -/
theorem angularScale_trace_chart_cutoff (n:ℕ):
    ∃ L:ℝ,0≤L∧∀ (x:LocalAmbient n) (r:ℝ),0<r→
      ∃ ψ:(ℝ ∙ x)ᗮ→ℝ,ContDiff ℝ 1 ψ∧
        (∀u∈ball 0 r,ψ u=1)∧(∀u∉closedBall 0 (2*r),ψ u=0)∧
        (∀u,‖ψ u‖≤1)∧∀u,‖fderiv ℝ ψ u‖≤L/r :=by
  obtain ⟨L,hL,hB⟩:=projectorVariable_patchBump_bounds n
  refine ⟨L,hL,?_⟩
  intro x r hr
  let v:(LocalAmbient n)→ℝ:=projectorVariablePatchBump 0 r
  let e:(T x)→L[ℝ](LocalAmbient n):=(T x).subtypeL
  let ψ:=v ∘ e
  have hv:ContDiff ℝ 1 v:=(projectorVariable_patchBump_smooth 0 r).of_le (by simp)
  obtain ⟨hR,hOn,hSupp,hDer⟩:=hB (0:(LocalAmbient n)) r hr
  refine ⟨ψ,hv.comp e.contDiff,?_,?_,?_,?_⟩
  · intro u hu
    exact hOn u.val (ball_subset_closedBall (show u.val∈ball (0:(LocalAmbient n)) r from hu))
  · intro u hu
    by_contra h
    have h' : u.val∈tsupport v:=subset_tsupport _ h
    exact hu (hSupp h')
  · intro u
    rw [show ψ u=v u.val from rfl,Real.norm_eq_abs,abs_of_nonneg (hR u.val).1]
    exact (hR u.val).2
  · intro u
    rw [show ψ=v ∘ e from rfl,fderiv_comp u (hv.differentiable_one _ ) e.differentiableAt,e.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
      have he:‖e‖≤1:=(T x).norm_subtypeL_le
      exact (mul_le_mul (hDer u.val).1 he (norm_nonneg e) (div_nonneg hL hr.le)).trans_eq (mul_one _))

/-- The actual graph of the tangent cutoff disk of radius 2r belongs
to the enlarged ambient ball 3r. This uses the exact graph square root,
not just a chart Lipschitz estimate with a worse enlargement. -/
theorem angularScale_trace_chart_enlarged {x:V}(hx:‖x‖=1){r:ℝ}(hr:0<r)(hrsmall:r≤1/8):
    sphereVolumeChart x '' closedBall (0:T x) (2*r)⊆unitSphere n∩closedBall x (3*r):=by
  rintro _ ⟨u,hu,rfl⟩
  have huN:‖u‖≤2*r:=by simpa only [mem_closedBall,dist_zero_right] using hu
  have huH:‖u‖≤1/2:=by linarith
  have hu1:‖u‖≤1:=by linarith
  have hu0:0≤‖u‖:=norm_nonneg _
  have hS:0≤1-‖u‖^2:=by nlinarith
  have hS1:Real.sqrt (1-‖u‖^2)≤1:=by
    have H:=Real.sq_sqrt hS
    nlinarith [Real.sqrt_nonneg (1-‖u‖^2)]
  have hDiff:1-Real.sqrt (1-‖u‖^2)≤‖u‖/2:=by
    have H:=Real.sq_sqrt hS
    have hB:Real.sqrt (1-‖u‖^2)≥1-‖u‖^2:=by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (1-‖u‖^2)) (sub_nonneg.mpr hS1)]
    nlinarith [mul_nonneg hu0 (sub_nonneg.mpr huH)]
  refine ⟨norm_sphereVolumeChart_eq_one x hx u hu1,?_⟩
  rw [mem_closedBall,dist_eq_norm,sphereVolumeChart]
  have he:Real.sqrt (1-‖u‖^2)•x+u.val-x=(Real.sqrt (1-‖u‖^2)-1)•x+u.val:=by rw [sub_smul,one_smul];abel
  rw [he]
  calc
    _≤‖(Real.sqrt (1-‖u‖^2)-1)•x‖+‖u.val‖:=norm_add_le _ _
    _=(1-Real.sqrt (1-‖u‖^2))+‖u‖:=by rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hS1),hx,mul_one,neg_sub];rfl
    _≤3*r:=by linarith

end YauGap.Rotation
