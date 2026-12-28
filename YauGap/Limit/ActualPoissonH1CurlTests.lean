module
public import YauGap.Limit.ActualPoissonH1CurlPairing

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

def incrementWedgeTestLip (ξ:V→ℝ)(X Y:V→V)(q:V):V:=
  ⟪gradient (radialExtension ξ) q,radialTangentField Y q⟫_ℝ • radialTangentField X q-
  ⟪gradient (radialExtension ξ) q,radialTangentField X q⟫_ℝ • radialTangentField Y q

theorem actualContinuousSphere_bound {H:Type*}[NormedAddCommGroup H]{f:S→H}
    (hf:Continuous f):∃C:ℝ,0≤C ∧ ∀x:S,‖f x‖≤C:=by
  obtain ⟨C,hC⟩:=isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 0,le_max_right _ _,fun x=>(hC x (mem_univ _)).trans (le_max_left _ _)⟩

theorem actualWedgeTestLip_approx (hM:Hypersurface M)
    {ξ:V→ℝ}(P:ActualProductScalarData M ξ)
    {X Y:V→V}(hX:ContDiff ℝ ∞ X)(hY:ContDiff ℝ ∞ Y):
    ∃ C:ℝ,0≤C ∧
      (∀(j:ℕ)(x:S),‖incrementWedgeTest (P.u j) X Y x‖≤C) ∧
      ∀ᵐ x:S ∂ρ,Tendsto (fun j=>incrementWedgeTest (P.u j) X Y x) atTop
        (𝓝 (incrementWedgeTestLip ξ X Y x)):=by
  obtain ⟨hB,hLim⟩:=actualProductScalarData_roundGradient_limit hM P
  obtain ⟨A,hA,hAb⟩:=actualContinuousSphere_bound
    ((increment_radial_continuousOn hX).restrict : Continuous (fun x:S=>radialTangentField X x))
  obtain ⟨B,hB',hBb⟩:=actualContinuousSphere_bound
    ((increment_radial_continuousOn hY).restrict : Continuous (fun x:S=>radialTangentField Y x))
  refine ⟨2*P.B*A*B,mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) P.nonneg) hA) hB',?_,?_⟩
  · intro j x
    unfold incrementWedgeTest
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    have h1:|⟪roundGradient (P.u j) x,radialTangentField Y x⟫_ℝ|≤P.B*B:=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hB j x) (hBb x) (norm_nonneg _) P.nonneg)
    have h2:|⟪roundGradient (P.u j) x,radialTangentField X x⟫_ℝ|≤P.B*A:=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hB j x) (hAb x) (norm_nonneg _) P.nonneg)
    exact (add_le_add (mul_le_mul h1 (hAb x) (norm_nonneg _) (mul_nonneg P.nonneg hB'))
      (mul_le_mul h2 (hBb x) (norm_nonneg _) (mul_nonneg P.nonneg hA))).trans_eq (by ring)
  · filter_upwards [hLim] with x hx
    have h1:= (hx.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=radialTangentField Y x))).smul
      (tendsto_const_nhds (x:=radialTangentField X x))
    have h2:= (hx.inner (𝕜:=ℝ) (tendsto_const_nhds (x:=radialTangentField X x))).smul
      (tendsto_const_nhds (x:=radialTangentField Y x))
    exact h1.sub h2

theorem actualProductScalarData_coefficient_test (hM:Hypersurface M)
    {ξ:V→ℝ}(P:ActualProductScalarData M ξ){a:S→V}(ha:Continuous a):
    ∃ C:ℝ,0≤C ∧
      (∀ (j:ℕ)(x:S),‖(-P.u j x) • a x‖≤C) ∧
      ∀x:S,Tendsto (fun j=> (-P.u j x) • a x) atTop (𝓝 ((-ξ x) • a x)):=by
  obtain ⟨C,hC,hAb⟩:=actualContinuousSphere_bound ha
  refine ⟨P.B*C,mul_nonneg P.nonneg hC,?_,?_⟩
  · intro j x
    rw [norm_smul,norm_neg]
    exact mul_le_mul (P.value_bound j x (mem_sphere_zero_iff_norm.mp x.property)) (hAb x) (norm_nonneg _) P.nonneg
  · intro x
    exact (P.value_limit x (mem_sphere_zero_iff_norm.mp x.property)).neg.smul tendsto_const_nhds

/-- A smooth ambient extension of the boundary wedge test to the
entire sphere. Its equality is pointwise on the true interface. -/
def actualSurfaceWedgeExtension (N:V→V)(e:V)(X Y:V→V)(q:V):V:=
  ⟪e,N q⟫_ℝ • (⟪radialTangentField Y q,N q⟫_ℝ • radialTangentField X q-
    ⟪radialTangentField X q,N q⟫_ℝ • radialTangentField Y q)

theorem actualSurfaceWedgeExtension_continuous {N X Y:V→V}(hN:ContDiff ℝ ∞ N)
    (hX:ContDiff ℝ ∞ X)(hY:ContDiff ℝ ∞ Y)(e:V):
    Continuous (fun x:S=>actualSurfaceWedgeExtension N e X Y x):=by
  have hA:Continuous (fun x:S=>radialTangentField X x):=(increment_radial_continuousOn hX).restrict
  have hB:Continuous (fun x:S=>radialTangentField Y x):=(increment_radial_continuousOn hY).restrict
  have hN':Continuous (fun x:S=>N x):=hN.continuous.comp continuous_subtypeVal
  have h1:Continuous (fun x:S=>⟪e,N x⟫_ℝ):=continuous_const.inner hN'
  have h2:Continuous (fun x:S=>⟪radialTangentField Y x,N x⟫_ℝ):=hB.inner hN'
  have h3:Continuous (fun x:S=>⟪radialTangentField X x,N x⟫_ℝ):=hA.inner hN'
  exact h1.smul ((h2.smul hA).sub (h3.smul hB))

theorem actualSurfaceWedgeExtension_ae (hM:Hypersurface M)
    {N:V→V}(hTrace:EqOn N (outwardSphereNormal M c) M)(e:V)(X Y:V→V):
    ∀ᵐ x:S ∂sphericalSurfaceMeasure M,actualSurfaceWedgeExtension N e X Y x=
      incrementSurfaceWedgeTest M c e X Y x:=by
  filter_upwards [sphericalSurfaceMeasure_ae hM] with x hx
  unfold actualSurfaceWedgeExtension incrementSurfaceWedgeTest
  rw [hTrace hx]

end YauGap.Limit
