module

public import YauGap.Rotation.ProjectorVariableActualChartPull

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Sampling
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "T" x => (ℝ ∙ x)ᗮ

theorem projectorVariable_chart_dim {x:V} (hx:‖x‖=1) : Module.finrank ℝ (T x)=n+1:=by
  have hx0:x≠0:=by intro h; simp [h] at hx
  letI : Fact (Module.finrank ℝ V=n+1+1):=⟨by simp⟩
  exact Submodule.finrank_orthogonal_span_singleton hx0

theorem projectorVariable_chart_volume_lower {x:V} (hx:‖x‖=1):
    0<(volumeChartUnitBall (n+1)).toReal ∧
    (volumeChartUnitBall (n+1)).toReal≤(volume (closedBall (0:T x) 1)).toReal := by
  have hd:=projectorVariable_chart_dim hx
  have he: (volume:Measure (T x)) (ball 0 1)=volumeChartUnitBall (n+1):=by
    have h:=hausdorff_tangent_ball_eq_unitBall_mul_pow x (n+1) hd (by norm_num : (0:ℝ)<1)
    rw [←hd,InnerProductSpace.euclideanHausdorffMeasure_eq_volume,hd,one_pow,ENNReal.ofReal_one,mul_one] at h
    exact h
  refine ⟨ENNReal.toReal_pos (volumeChartUnitBall_pos _).ne' (volumeChartUnitBall_lt_top _).ne,?_⟩
  rw [←he]
  exact ENNReal.toReal_mono (isCompact_closedBall _ _).measure_lt_top.ne (measure_mono ball_subset_closedBall)

theorem projectorVariable_chart_bump_constant {x:V} (hx:‖x‖=1):
    let b:=projectorSmoothingBump (T x)
    let v:ℝ:=(volume (closedBall (0:T x) 1)).toReal
    let K:= (2:ℝ)^(n+1)/v
    0<K ∧ ∀u,‖b.normed volume u‖≤K := by
  intro b v K
  have hd:=projectorVariable_chart_dim hx
  letI : Nontrivial (T x):=Module.finrank_pos_iff.mp (by rw [hd];omega)
  have hv:0<v:=(projectorVariable_chart_volume_lower hx).1.trans_le (projectorVariable_chart_volume_lower hx).2
  have hL: (1/2:ℝ)^(n+1)*v≤∫ z,b z:=by
    have hI:Integrable (fun z:T x=>b z) volume:=(show ContDiff ℝ ∞ b from b.contDiff).continuous.integrable_of_hasCompactSupport b.hasCompactSupport
    have hEq: (∫ z in closedBall (0:T x) (1/2),b z)=(volume (closedBall (0:T x) (1/2))).toReal:=by
      have hOne (z:T x) (hz:z∈closedBall (0:T x) (1/2)):b z=1:=b.one_of_mem_closedBall hz
      rw [setIntegral_congr_fun isClosed_closedBall.measurableSet (g:=fun _=>1) hOne,setIntegral_const,smul_eq_mul,mul_one,Measure.real]
    have hh:=setIntegral_le_integral (s:=closedBall (0:T x) (1/2)) hI (Eventually.of_forall fun z=>b.nonneg)
    rw [hEq] at hh
    have hvol:=closedBall_realVolume (0:T x) (by norm_num : (0:ℝ)≤1/2)
    change (volume (closedBall (0:T x) (1/2))).toReal=(1/2:ℝ)^Module.finrank ℝ (T x)*v at hvol
    rw [hd] at hvol
    exact hvol.symm.le.trans hh
  refine ⟨by dsimp [K];positivity,fun u=>?_⟩
  rw [Real.norm_of_nonneg (b.nonneg_normed u),b.normed_def]
  have hb:b u≤1:=b.le_one
  have hpos:0<(∫z,b z):=b.integral_pos
  calc
    _≤1/(∫z,b z):=div_le_div_of_nonneg_right hb hpos.le
    _≤1/((1/2:ℝ)^(n+1)*v):=one_div_le_one_div_of_le (by positivity) hL
    _=K:=by
      dsimp [K]
      rw [div_pow,one_pow]
      field_simp [hv.ne']

end YauGap.Rotation
