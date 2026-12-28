module

public import YauGap.Hodge.ActualProductTestGlobalScalar

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {M:Set (E (n+2))}

/-- Fixed-surface smooth approximants with genuine independent trace
and volume derivatives. This is an output, not a premise of the
Lipschitz approximation theorem below. -/
structure ActualProductScalarData (M:Set (E (n+2))) (f:E (n+2)→ℝ) where
  u:ℕ→E (n+2)→ℝ
  B:ℝ
  nonneg:0≤B
  smooth:∀k,ContDiff ℝ ∞ (u k)
  value_bound:∀k x,x∈unitSphere n→‖u k x‖≤B
  radial_bound:∀k x,x∈unitSphere n→‖gradient (radialExtension (u k)) x‖≤B
  trace_bound:∀k x,x∈M→‖intrinsicTraceGradient M (u k) x‖≤B
  value_limit:∀x∈unitSphere n,Tendsto (fun k=>u k x) atTop (𝓝 (f x))
  radial_limit:∀ᵐ x∂sphereVolume n,Tendsto (fun k=>gradient (radialExtension (u k)) x) atTop
    (𝓝 (gradient (radialExtension f) x))
  trace_limit:∀ᵐ x∂surfaceMeasure M,Tendsto (fun k=>intrinsicTraceGradient M (u k) x) atTop
    (𝓝 (intrinsicTraceGradient M f x))

theorem actualProduct_scalar_data (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    (f:E (n+2)→ℝ) {K:ℝ≥0} (hf:LipschitzWith K f):
    Nonempty (ActualProductScalarData M f):=by
  obtain ⟨u,B,C,hB,hC,hU,hErr,hDer,hRad,hTrace⟩:=actualProduct_global_scalar hM hc f hf
  obtain ⟨D,hD⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hf.continuous.continuousOn
  let F:=B+2*C+max D 0
  have hF:0≤F:=by dsimp[F];positivity
  refine ⟨⟨u,F,hF,hU,?_,?_,?_,?_,hRad,hTrace⟩⟩
  · intro k x hx
    have he:‖u k x‖≤‖u k x-f x‖+‖f x‖:=by
      calc
        _=‖(u k x-f x)+f x‖:=by ring_nf
        _≤_:=norm_add_le _ _
    have hb:=hErr k x hx
    rw[←Real.norm_eq_abs] at hb
    have hm:B/(k+1)≤B:=div_le_self hB (by norm_num)
    have hd:‖f x‖≤max D 0:=(hD x hx).trans (le_max_left _ _)
    exact he.trans ((add_le_add (hb.trans hm) hd).trans (by dsimp[F];linarith))
  · intro k x hx
    exact (actualProduct_radial_deriv_bound hx ((hU k).differentiable (by simp) _)).trans
      ((mul_le_mul_of_nonneg_left (hDer k x hx) (by norm_num)).trans (by dsimp[F];linarith [le_max_right D 0]))
  · intro k x hx
    rw[actualSpatial_intrinsic_smooth_eq hM (hU k) hx]
    unfold surfaceGradient
    refine (surfaceTangent_norm_le hM hx _).trans ?_
    rw[gradient,LinearIsometryEquiv.norm_map]
    exact (hDer k x (hM.2.2.1 x hx)).trans (by dsimp[F];linarith [le_max_right D 0])
  · intro x hx
    rw[tendsto_iff_dist_tendsto_zero]
    have hd:∀k,dist (u k x) (f x)≤B/(k+1):=fun k=>by rw[Real.dist_eq];exact hErr k x hx
    have hL:Tendsto (fun k:ℕ=>B/((k:ℝ)+1)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    exact squeeze_zero (fun _=>dist_nonneg) hd hL

end YauGap.Hodge
