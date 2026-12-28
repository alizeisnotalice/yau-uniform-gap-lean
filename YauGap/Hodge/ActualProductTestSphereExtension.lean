module

public import YauGap.Hodge.ActualProductTestWeakPhysical
public import YauGap.Limit.ChamberLipschitz

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ} {M:Set (E (n+2))}
local notation "V" => LocalAmbient n

theorem actualProduct_radial_congr {f g:V→ℝ}(h:EqOn f g (unitSphere n))
    {x:V}(hx:‖x‖=1):gradient (radialExtension f) x=gradient (radialExtension g) x:=by
  have h0:x≠0:=by intro hz;rw[hz] at hx;norm_num at hx
  have he:radialExtension f=ᶠ[𝓝 x] radialExtension g:=by
    filter_upwards[isOpen_compl_singleton.mem_nhds h0] with y hy
    exact h (norm_radialRetraction hy)
  unfold gradient
  rw[he.fderiv_eq]

theorem actualProduct_scalar_data_sphere (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    (f:V→ℝ) {K:ℝ≥0} (hf:LipschitzOnWith K f (unitSphere n)):
    Nonempty (ActualProductScalarData M f):=by
  obtain ⟨g,hg,hEq⟩:=hf.extend_real
  obtain ⟨P⟩:=actualProduct_scalar_data hM hc g hg
  have hEq':EqOn f g M:=fun x hx=>hEq (hM.2.2.1 x hx)
  refine ⟨⟨P.u,P.B,P.nonneg,P.smooth,P.value_bound,P.radial_bound,P.trace_bound,?_,?_,?_⟩⟩
  · intro x hx
    rw[hEq hx]
    exact P.value_limit x hx
  · filter_upwards[P.radial_limit,(ae_restrict_mem (isCompact_unitSphere n).measurableSet:
      ∀ᵐ x∂sphereVolume n,x∈unitSphere n)] with x h hx
    rw[actualProduct_radial_congr hEq hx]
    exact h
  · filter_upwards[P.trace_limit,(ae_restrict_mem hM.1.measurableSet:
      ∀ᵐ x∂surfaceMeasure M,x∈M)] with x h hx
    rw[intrinsicTraceGradient_congr_on hM hEq']
    exact h

/-- Equality of coefficients on the physical sphere transports every
actual fixed-surface approximation datum, including radial derivatives. -/
theorem ActualProductWeakCoefficientData.congr_sphere {f g:V→ℝ}
    (P:ActualProductWeakCoefficientData M f) (h:EqOn f g (unitSphere n)):
    Nonempty (ActualProductWeakCoefficientData M g):=by
  refine ⟨⟨P.u,P.B,P.nonneg,P.smooth,P.value_bound,P.G,P.G_memLp,P.radial_bound,?_,?_⟩⟩
  · intro x hx
    rw[←h hx]
    exact P.value_limit x hx
  · filter_upwards[P.radial_limit,(ae_restrict_mem (isCompact_unitSphere n).measurableSet:
      ∀ᵐ x∂sphereVolume n,x∈unitSphere n)] with x hL hx
    rw[←actualProduct_radial_congr h hx]
    exact hL

theorem actualProduct_gradient_affine (f:V→ℝ) (s e:ℝ) {x:V}
    (hf:DifferentiableAt ℝ (radialExtension f) x):
    gradient (radialExtension (fun y=>s*f y+e)) x=s•gradient (radialExtension f) x:=by
  unfold gradient
  change (InnerProductSpace.toDual ℝ V).symm
    (fderiv ℝ (fun y=>s*radialExtension f y+e) x)=_
  rw[((hf.hasFDerivAt.const_mul s).add_const e).fderiv,map_smul]

theorem ActualProductWeakCoefficientData.affine {f:V→ℝ} (P:ActualProductWeakCoefficientData M f)
    (hf:∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension f) x) (s e:ℝ):
    Nonempty (ActualProductWeakCoefficientData M (fun y=>s*f y+e)):=by
  let u (j:ℕ)(x:V):ℝ:=s*P.u j x+e
  let B:=|s| *P.B+|e|
  let G (x:V):ℝ:=|s| *P.G x
  refine ⟨⟨u,B,by dsimp[B];exact add_nonneg (mul_nonneg (abs_nonneg _) P.nonneg) (abs_nonneg _),(fun j=>(contDiff_const.mul (P.smooth j)).add contDiff_const),
    ?_,G,P.G_memLp.const_mul _,?_,?_,?_⟩⟩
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

end YauGap.Hodge
