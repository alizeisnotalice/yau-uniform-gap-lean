module
public import YauGap.Hodge.ActualProductTestTraceAffine

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {M:Set (E (n+2))} {ι:Type*}[Fintype ι]
local notation "V" => LocalAmbient n

theorem actualProduct_surface_sum (f:ι→V→ℝ) (x:V)(hf:∀i,DifferentiableAt ℝ (f i) x):
    surfaceGradient M (fun y=>∑i,f i y) x=∑i,surfaceGradient M (f i) x:=by
  unfold surfaceGradient
  rw[actualProduct_gradient_sum f x hf,map_sum]

theorem actualProduct_trace_sum_data (f:ι→V→ℝ)(d:ι→V→V)
    (P:∀i,ActualProductTraceData M (f i) (d i))
    (hf:∀i,∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension (f i)) x):
    Nonempty (ActualProductTraceData M (fun y=>∑i,f i y) (fun x=>∑i,d i x)):=by
  let u(j:ℕ)(x:V):ℝ:=∑i,(P i).u j x
  let G(x:V):ℝ:=∑i,(P i).G x
  let B:=∑i,(P i).B
  let T:=∑i,(P i).T
  have hS:∀ᵐ x∂sphereVolume n,x∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hSm(j:ℕ):ContDiff ℝ ∞ (u j):=ContDiff.sum (fun i _=>(P i).smooth j)
  let Q:ActualProductWeakCoefficientData M (fun y=>∑i,f i y):=by
    refine ⟨u,B,sum_nonneg (fun i _=>(P i).nonneg),hSm,?_,G,memLp_finsetSum _ (fun i _=>(P i).G_memLp),?_,?_,?_⟩
    · intro j x hx
      exact (norm_sum_le _ _).trans (sum_le_sum fun i _=>(P i).value_bound j x hx)
    · intro j
      filter_upwards[hS,ae_all_iff.mpr (fun i=>(P i).radial_bound j)] with x hx hB
      have hx0:x≠0:=by intro he;rw[he] at hx;norm_num at hx
      have hDp(i:ι):DifferentiableAt ℝ (radialExtension ((P i).u j)) x:=
        (((P i).smooth j).differentiable (by simp) _).comp x ((contDiffAt_radialRetraction (k:=∞) hx0).differentiableAt (by simp))
      change ‖gradient (fun y=>∑i,radialExtension ((P i).u j) y) x‖≤_
      rw[actualProduct_gradient_sum _ x hDp]
      exact (norm_sum_le _ _).trans (sum_le_sum fun i _=>hB i)
    · intro x hx
      exact tendsto_finsetSum _ (fun i _=>(P i).value_limit x hx)
    · filter_upwards[hS,ae_all_iff.mpr hf,ae_all_iff.mpr (fun i=>(P i).radial_limit)] with x hx hfd hL
      have hx0:x≠0:=by intro he;rw[he] at hx;norm_num at hx
      have hDp(i:ι)(j:ℕ):DifferentiableAt ℝ (radialExtension ((P i).u j)) x:=
        (((P i).smooth j).differentiable (by simp) _).comp x ((contDiffAt_radialRetraction (k:=∞) hx0).differentiableAt (by simp))
      change Tendsto (fun j=>gradient (fun y=>∑i,radialExtension ((P i).u j) y) x) atTop
        (𝓝 (gradient (fun y=>∑i,radialExtension (f i) y) x))
      simp_rw[actualProduct_gradient_sum _ x (fun i=>hDp i _),actualProduct_gradient_sum _ x hfd]
      exact tendsto_finsetSum _ (fun i _=>hL i)
  refine ⟨⟨Q,T,sum_nonneg (fun i _=>(P i).Tnonneg),?_,?_⟩⟩
  · intro j x hx
    change ‖surfaceGradient M (fun y=>∑i,(P i).u j y) x‖≤_
    rw[actualProduct_surface_sum _ x (fun i=>((P i).smooth j).differentiable (by simp) _)]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _=>(P i).trace_bound j x hx)
  · filter_upwards[ae_all_iff.mpr (fun i=>(P i).trace_limit)] with x hx
    change Tendsto (fun j=>surfaceGradient M (fun y=>∑i,(P i).u j y) x) atTop _
    have he(j:ℕ):surfaceGradient M (fun y=>∑i,(P i).u j y) x=∑i,surfaceGradient M ((P i).u j) x:=
      actualProduct_surface_sum _ x (fun i=>((P i).smooth j).differentiable (by simp) _)
    simp_rw[he]
    exact tendsto_finsetSum _ (fun i _=>hx i)

end YauGap.Hodge
