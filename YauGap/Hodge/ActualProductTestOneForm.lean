module

public import YauGap.Hodge.ActualProductTestGlobalScalar
public import YauGap.Hodge.GlobalTangentialApproxAlgebra
public import YauGap.Hodge.PhysicalHodgeFinal

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {M:Set (E (n+2))}

/-- The physical weak one-form and its true exterior component, not a
second-derivative energy of the chosen smooth approximation. -/
def actualProductForm {ι:Type*} [Fintype ι] (a b:ι→E (n+2)→ℝ) (x:E (n+2)):E (n+2):=
  ∑i,a i x•gradient (radialExtension (b i)) x

def actualProductTrace {ι:Type*} [Fintype ι] (M:Set (E (n+2))) (a b:ι→E (n+2)→ℝ) (x:E (n+2)):E (n+2):=
  ∑i,a i x•intrinsicTraceGradient M (b i) x

def actualProductExteriorComponent {ι:Type*} [Fintype ι] (a b:ι→E (n+2)→ℝ)
    (u v x:E (n+2)):ℝ:=
  ∑i,(⟪u,gradient (radialExtension (b i)) x⟫_ℝ*⟪gradient (radialExtension (a i)) x,v⟫_ℝ-
      ⟪v,gradient (radialExtension (b i)) x⟫_ℝ*⟪gradient (radialExtension (a i)) x,u⟫_ℝ)

def actualProductExteriorEnergy {ι:Type*} [Fintype ι] (a b:ι→E (n+2)→ℝ) (x:E (n+2)):ℝ:=
  (1/2:ℝ)*∑i:Fin (n+2),∑j:Fin (n+2),actualProductExteriorComponent a b (coordinateVector i) (coordinateVector j) x ^2

def actualProductSmoothRepresentative {ι:Type*} [Fintype ι] (a b:ι→E (n+2)→ℝ):E (n+2)→E (n+2):=
  fun x=>∑i,a i x•gradient (b i) x

theorem actualProduct_representative_smooth {ι:Type*} [Fintype ι] {a b:ι→E (n+2)→ℝ}
    (ha:∀i,ContDiff ℝ ∞ (a i)) (hb:∀i,ContDiff ℝ ∞ (b i)):
    ContDiff ℝ ∞ (actualProductSmoothRepresentative a b) := by
  unfold actualProductSmoothRepresentative
  exact ContDiff.sum (fun i _=>(ha i).smul (smooth_gradient_contDiff (hb i)))

theorem actualProduct_representative_value {ι:Type*} [Fintype ι] {a b:ι→E (n+2)→ℝ}
    (hb:∀i,ContDiff ℝ ∞ (b i)) {x:E (n+2)} (hx:‖x‖=1):
    radialTangentField (actualProductSmoothRepresentative a b) x=actualProductForm a b x := by
  unfold actualProductSmoothRepresentative actualProductForm radialTangentField
  rw[radialRetraction_eq_self_of_norm_eq_one hx]
  rw[show roundProjection x (∑i,a i x•gradient (b i) x)=∑i,a i x•roundProjection x (gradient (b i) x) by
    have he (z:E (n+2)):roundProjection x z=sphereTangentProjection x z:=by
      rw[roundProjection,sphereTangentProjection_apply,real_inner_comm x z]
    simp only[he,map_sum,map_smul]]
  apply sum_congr rfl
  intro i _
  rw[gradient_radialExtension_eq_sphereProjectedGradient hx ((hb i).differentiable (by simp) _)]
  rfl

theorem actualProduct_representative_trace {ι:Type*} [Fintype ι] (hM:Hypersurface M)
    {a b:ι→E (n+2)→ℝ} (hb:∀i,ContDiff ℝ ∞ (b i)) {x:E (n+2)} (hx:x∈M):
    surfaceTangent M x (radialTangentField (actualProductSmoothRepresentative a b) x)=actualProductTrace M a b x:=by
  rw[actualProduct_representative_value hb (hM.2.2.1 _ hx)]
  unfold actualProductForm actualProductTrace
  simp only[map_sum,map_smul]
  apply sum_congr rfl
  intro i _
  rw[actualSpatial_intrinsic_smooth_eq hM (hb i) hx,gradient_radialExtension_eq_sphereProjectedGradient (hM.2.2.1 _ hx)
    ((hb i).differentiable (by simp) _)]
  unfold surfaceGradient sphereProjectedGradient roundProjection
  rw[map_sub,map_smul,surfaceTangent_position_zero hM hx,smul_zero,sub_zero]

theorem actualProduct_covariant_sum {ι:Type*} [Fintype ι] (V:ι→E (n+2)→E (n+2))
    (hV:∀i,ContDiff ℝ ∞ (V i)) {x:E (n+2)} (hx:x≠0):
    covariantDerivative (fun y=>∑i,V i y) x=∑i,covariantDerivative (V i) x:=by
  have hR : radialTangentField (fun y=>∑i,V i y)=fun y=>∑i,radialTangentField (V i) y:=by
    funext y
    unfold radialTangentField
    have he (z:E (n+2)):roundProjection (radialRetraction y) z=sphereTangentProjection (radialRetraction y) z:=by
      rw[roundProjection,sphereTangentProjection_apply,real_inner_comm (radialRetraction y) z]
    simp only[he,map_sum]
  have hD (i:ι):DifferentiableAt ℝ (radialTangentField (V i)) x:=
    (contDiffAt_radialTangentField hx (hV i).contDiffAt).differentiableAt (by simp)
  unfold covariantDerivative
  rw[hR,fderiv_fun_sum (fun i _=>hD i)]
  ext w
  simp [map_sum]

theorem actualProduct_exterior_sum {ι:Type*} [Fintype ι] (V:ι→E (n+2)→E (n+2))
    (hV:∀i,ContDiff ℝ ∞ (V i)) {x:E (n+2)} (hx:x≠0) (u v:E (n+2)):
    exteriorComponent (fun y=>∑i,V i y) u v x=∑i,exteriorComponent (V i) u v x:=by
  unfold exteriorComponent
  rw[actualProduct_covariant_sum V hV hx]
  simp [sum_apply,inner_sum,sum_sub_distrib]

/-- Exact exterior identity: the Hessian of each smooth scalar cancels
in the alternating derivative before the smoothing limit. -/
theorem actualProduct_representative_exterior {ι:Type*} [Fintype ι] {a b:ι→E (n+2)→ℝ}
    (ha:∀i,ContDiff ℝ ∞ (a i)) (hb:∀i,ContDiff ℝ ∞ (b i))
    {x:E (n+2)} (hx:‖x‖=1) (u v:E (n+2)):
    exteriorComponent (actualProductSmoothRepresentative a b) u v x=actualProductExteriorComponent a b u v x:=by
  have hx0:x≠0:=by intro h;rw[h] at hx;norm_num at hx
  unfold actualProductSmoothRepresentative actualProductExteriorComponent
  rw[actualProduct_exterior_sum (fun i y=>a i y•gradient (b i) y) (fun i=>(ha i).smul (smooth_gradient_contDiff (hb i))) hx0]
  apply sum_congr rfl
  intro i _
  rw[exteriorComponent_smul hx ((ha i).differentiable (by simp) _) ((smooth_gradient_contDiff (hb i)).contDiffAt.of_le (by simp))]
  have h0:exteriorComponent (gradient (b i)) u v x=0:=by
    unfold exteriorComponent
    rw[covariantDerivative_gradient_symm ((hb i).contDiffAt.of_le (by simp)) hx]
    ring
  rw[h0,mul_zero,zero_add]
  unfold tangentialJumpWedge
  have hA:roundGradient (a i) x=gradient (radialExtension (a i)) x:=by
    rw[gradient_radialExtension_eq_sphereProjectedGradient hx ((ha i).differentiable (by simp) _)]
    rfl
  rw[hA]
  -- The actual radial tangent field of a scalar gradient equals its
  -- spherical radial-extension gradient at a unit point.
  have hR:radialTangentField (gradient (b i)) x=gradient (radialExtension (b i)) x:=by
    unfold radialTangentField
    rw[radialRetraction_eq_self_of_norm_eq_one hx,gradient_radialExtension_eq_sphereProjectedGradient hx ((hb i).differentiable (by simp) _)]
    rfl
  rw[hR]

theorem actualProduct_representative_energy {ι:Type*} [Fintype ι] {a b:ι→E (n+2)→ℝ}
    (ha:∀i,ContDiff ℝ ∞ (a i)) (hb:∀i,ContDiff ℝ ∞ (b i)) {x:E (n+2)} (hx:‖x‖=1):
    exteriorEnergy (actualProductSmoothRepresentative a b) x=actualProductExteriorEnergy a b x:=by
  unfold exteriorEnergy alternatingNormSquared actualProductExteriorEnergy
  apply congrArg ((1/2:ℝ)*·)
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  exact congrArg (fun z:ℝ=>z^2) (actualProduct_representative_exterior ha hb hx (coordinateVector i) (coordinateVector j))

end YauGap.Hodge
