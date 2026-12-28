module
public import YauGap.Hodge.ActualProductTestScalarProduct

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {M:Set (E (n+2))}
local notation "V" => LocalAmbient n

theorem ActualProductTraceData.affine {f:V→ℝ} {d:V→V} (P:ActualProductTraceData M f d) (hM:Hypersurface M)
    (hf:∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension f) x) (s e:ℝ):
    Nonempty (ActualProductTraceData M (fun y=>s*f y+e) (fun y=>s•d y)):=by
  let u (j:ℕ)(x:V):ℝ:=s*P.u j x+e
  let B:=|s| *P.B+|e|
  let G (x:V):ℝ:=|s| *P.G x
  let P₀:ActualProductWeakCoefficientData M (fun y=>s*f y+e):=by
    refine ⟨u,B,by dsimp[B];exact add_nonneg (mul_nonneg (abs_nonneg _) P.nonneg) (abs_nonneg _),(fun j=>(contDiff_const.mul (P.smooth j)).add contDiff_const),
    ?_,G,P.G_memLp.const_mul _,?_,?_,?_⟩
    · intro j x hx
      unfold u
      refine (norm_add_le _ _).trans ?_
      rw[norm_mul,Real.norm_eq_abs s,Real.norm_eq_abs e]
      exact add_le_add (mul_le_mul_of_nonneg_left (P.value_bound j x hx) (abs_nonneg _)) le_rfl
    · intro j
      filter_upwards[P.radial_bound j,(ae_restrict_mem (isCompact_unitSphere n).measurableSet:
        ∀ᵐ x∂sphereVolume n,x∈unitSphere n)] with x hx hxS
      have hx0:x≠0:=by intro hz;rw[hz] at hxS;norm_num at hxS
      have hD:DifferentiableAt ℝ (radialExtension (P.u j)) x:=
        ((P.smooth j).differentiable (by simp) _).comp x ((contDiffAt_radialRetraction (k:=∞) hx0).differentiableAt (by simp))
      rw[actualProduct_gradient_affine (P.u j) s e hD,norm_smul,Real.norm_eq_abs s]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    · intro x hx
      exact ((P.value_limit x hx).const_mul s).add_const e
    · filter_upwards[P.radial_limit,hf,(ae_restrict_mem (isCompact_unitSphere n).measurableSet:
        ∀ᵐ x∂sphereVolume n,x∈unitSphere n)] with x hL hF hx
      have hx0:x≠0:=by intro hz;rw[hz] at hx;norm_num at hx
      have hD(j:ℕ):DifferentiableAt ℝ (radialExtension (P.u j)) x:=
        ((P.smooth j).differentiable (by simp) _).comp x ((contDiffAt_radialRetraction (k:=∞) hx0).differentiableAt (by simp))
      have he(j:ℕ):gradient (radialExtension (u j)) x=s•gradient (radialExtension (P.u j)) x:=
        actualProduct_gradient_affine (P.u j) s e (hD j)
      change Tendsto (fun j=>gradient (radialExtension (u j)) x) atTop _
      simp_rw[he,actualProduct_gradient_affine f s e hF]
      exact hL.const_smul s

  have he(j:ℕ)(x:V):surfaceGradient M (u j) x=s•surfaceGradient M (P.u j) x:=by
    unfold surfaceGradient gradient u
    rw[(((P.smooth j).differentiable (by simp) x).hasFDerivAt.const_mul s).add_const e |>.fderiv,map_smul,map_smul]
  refine ⟨⟨P₀,|s| *P.T,mul_nonneg (abs_nonneg _) P.Tnonneg,?_,?_⟩⟩
  · intro j x hx
    change ‖surfaceGradient M (u j) x‖≤_
    rw[he,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (P.trace_bound j x hx) (abs_nonneg _)
  · filter_upwards[P.trace_limit] with x hx
    change Tendsto (fun j=>surfaceGradient M (u j) x) atTop _
    simp_rw[he]
    exact hx.const_smul s

end YauGap.Hodge
