module
public import YauGap.Hodge.ActualProductTestTraceData

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap Real
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {M:Set (E (n+2))}
local notation "V" => LocalAmbient n

theorem actualProduct_surface_mul (hM:Hypersurface M) {f g:V→ℝ}{x:V}
    (hf:DifferentiableAt ℝ f x)(hg:DifferentiableAt ℝ g x):
    surfaceGradient M (fun y=>f y*g y) x=f x•surfaceGradient M g x+g x•surfaceGradient M f x:=by
  unfold surfaceGradient
  rw[actualProduct_gradient_mul hf hg,map_add,map_smul,map_smul]

theorem actualProduct_radial_mul {f g:V→ℝ}{x:V}(hx:‖x‖=1)
    (hf:DifferentiableAt ℝ (radialExtension f) x)(hg:DifferentiableAt ℝ (radialExtension g) x):
    gradient (radialExtension (fun y=>f y*g y)) x=
      f x•gradient (radialExtension g) x+g x•gradient (radialExtension f) x:=by
  change gradient (fun y=>radialExtension f y*radialExtension g y) x=_
  rw[actualProduct_gradient_mul hf hg]
  simp only[radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hx]

/-- Product of the actual compact coefficient and a sphere-Lipschitz
test. Both actual geometric first derivatives are preserved; in
particular the surface derivative is not obtained from a volume-null
exception. -/
theorem actualProduct_trace_scalar_product (hM:Hypersurface M){f g:V→ℝ}{d:V→V}
    (P:ActualProductTraceData M f d)(Q:ActualProductScalarData M g)
    (hf:∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension f) x)
    (hg:∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension g) x):
    Nonempty (ActualProductTraceData M (fun y=>f y*g y)
      (fun x=>f x•intrinsicTraceGradient M g x+g x•d x)):=by
  let u(j:ℕ)(x:V):ℝ:=P.u j x*Q.u j x
  let A(x:V):ℝ:=P.B*Q.B+Q.B*P.G x
  let T:=P.B*Q.B+Q.B*P.T
  letI:IsFiniteMeasure (sphereVolume n):=finite_sphereVolume n
  have hA:MemLp A 2 (sphereVolume n):=(memLp_const (P.B*Q.B)).add (P.G_memLp.const_mul Q.B)
  have hSm(j:ℕ):ContDiff ℝ ∞ (u j):=(P.smooth j).mul (Q.smooth j)
  have hS:∀ᵐ x∂sphereVolume n,x∈unitSphere n:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hWall:∀ᵐ x∂surfaceMeasure M,x∈M:=ae_restrict_mem hM.1.measurableSet
  let P':ActualProductWeakCoefficientData M (fun y=>f y*g y):=by
    refine ⟨u,P.B*Q.B,mul_nonneg P.nonneg Q.nonneg,hSm,?_,A,hA,?_,?_,?_⟩
    · intro j x hx
      unfold u;rw[norm_mul]
      exact mul_le_mul (P.value_bound j x hx) (Q.value_bound j x hx) (norm_nonneg _) P.nonneg
    · intro j
      filter_upwards[hS,P.radial_bound j] with x hx hp
      have hx0:x≠0:=by intro he;rw[he] at hx;norm_num at hx
      have hDp:DifferentiableAt ℝ (radialExtension (P.u j)) x:=
        ((P.smooth j).differentiable (by simp) _).comp x ((contDiffAt_radialRetraction (k:=∞) hx0).differentiableAt (by simp))
      have hDq:DifferentiableAt ℝ (radialExtension (Q.u j)) x:=
        ((Q.smooth j).differentiable (by simp) _).comp x ((contDiffAt_radialRetraction (k:=∞) hx0).differentiableAt (by simp))
      change ‖gradient (radialExtension (fun y=>P.u j y*Q.u j y)) x‖≤_
      rw[actualProduct_radial_mul hx hDp hDq]
      apply (norm_add_le _ _).trans
      rw[norm_smul,norm_smul]
      exact add_le_add (mul_le_mul (P.value_bound j x hx) (Q.radial_bound j x hx) (norm_nonneg _) P.nonneg)
        (mul_le_mul (Q.value_bound j x hx) hp (norm_nonneg _) Q.nonneg)
    · intro x hx
      exact (P.value_limit x hx).mul (Q.value_limit x hx)
    · filter_upwards[hS,P.radial_limit,Q.radial_limit,hf,hg] with x hx hp hq hfd hgd
      have hx0:x≠0:=by intro he;rw[he] at hx;norm_num at hx
      have hDp(j:ℕ):DifferentiableAt ℝ (radialExtension (P.u j)) x:=
        ((P.smooth j).differentiable (by simp) _).comp x ((contDiffAt_radialRetraction (k:=∞) hx0).differentiableAt (by simp))
      have hDq(j:ℕ):DifferentiableAt ℝ (radialExtension (Q.u j)) x:=
        ((Q.smooth j).differentiable (by simp) _).comp x ((contDiffAt_radialRetraction (k:=∞) hx0).differentiableAt (by simp))
      have he(j:ℕ):gradient (radialExtension (u j)) x=P.u j x•gradient (radialExtension (Q.u j)) x+
          Q.u j x•gradient (radialExtension (P.u j)) x:=actualProduct_radial_mul hx (hDp j) (hDq j)
      simp_rw[he,actualProduct_radial_mul hx hfd hgd]
      exact ((P.value_limit x hx).smul hq).add ((Q.value_limit x hx).smul hp)
  refine ⟨⟨P',T,by dsimp[T];exact add_nonneg (mul_nonneg P.nonneg Q.nonneg) (mul_nonneg Q.nonneg P.Tnonneg),?_,?_⟩⟩
  · intro j x hx
    change ‖surfaceGradient M (u j) x‖≤_
    unfold u
    rw[actualProduct_surface_mul hM ((P.smooth j).differentiable (by simp) _) ((Q.smooth j).differentiable (by simp) _)]
    apply (norm_add_le _ _).trans
    rw[norm_smul,norm_smul,←actualSpatial_intrinsic_smooth_eq hM (Q.smooth j) hx]
    exact add_le_add (mul_le_mul (P.value_bound j x (hM.2.2.1 _ hx)) (Q.trace_bound j x hx) (norm_nonneg _) P.nonneg)
      (mul_le_mul (Q.value_bound j x (hM.2.2.1 _ hx)) (P.trace_bound j x hx) (norm_nonneg _) Q.nonneg)
  · filter_upwards[hWall,P.trace_limit,Q.trace_limit] with x hx hp hq
    change Tendsto (fun j=>surfaceGradient M (u j) x) atTop _
    have he (j:ℕ):surfaceGradient M (u j) x=P.u j x•intrinsicTraceGradient M (Q.u j) x+
      Q.u j x•surfaceGradient M (P.u j) x:=by
      unfold u
      rw[actualProduct_surface_mul hM ((P.smooth j).differentiable (by simp) _) ((Q.smooth j).differentiable (by simp) _),
        actualSpatial_intrinsic_smooth_eq hM (Q.smooth j) hx]
    simp_rw[he]
    exact ((P.value_limit x (hM.2.2.1 _ hx)).smul hq).add ((Q.value_limit x (hM.2.2.1 _ hx)).smul hp)

end YauGap.Hodge
