module
public import YauGap.Rotation.ProjectorVariableActualVaryingEntry
public import YauGap.Rotation.IncrementWeakExteriorTests
public import YauGap.Rotation.ExponentialCompactTraceIBP

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The actual normal projector entries in the fixed Euclidean basis
are exactly the products of the two actual normal coefficients. -/
theorem projectorVariable_matrix_entry_normal {M:Set V} {c:Round n→Bool}
    {q:V} (hq:q∈M) (i j:Fin (n+2)):
    projectorVariableMatrix M c q (i,j)=
      ⟪coordinateVector i,outwardSphereNormal M c q⟫_ℝ*
      ⟪coordinateVector j,outwardSphereNormal M c q⟫_ℝ:=by
  unfold projectorVariableMatrix
  rw [root_wedge_normalExt_eq hq,normalProjectorMatrix_apply,OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply]

/-- Genuine ambient component decomposition of the actual normal
wedge test from the first-slot exterior derivative. No differentiated
normal or changing projector is placed inside a test. -/
theorem projectorVariable_wedge_components {M:Set V} (hM:Hypersurface M)
    {c:Round n→Bool} (hc:GlobalSides (wall M) c)
    (b:V→ℝ) (i j:Fin (n+2)) {q:V} (hq:q∈M):
    incrementSurfaceWedgeTest M c (coordinateVector j) (fun _=>coordinateVector i) (gradient b) q =
      (∑k:Fin (n+2),projectorVariableMatrix M c q (j,k)•
        radialTangentField (fun x=>projectorVariableGradientComponent b k x•coordinateVector i) q)-
      projectorVariableMatrix M c q (j,i)•radialTangentField (gradient b) q := by
  let ν:=outwardSphereNormal M c q
  let e (k:Fin (n+2)):V:=coordinateVector k
  let g:=roundGradient b q
  let v:=radialTangentField (fun _:V=>e i) q
  have hqS:‖q‖=1:=hM.2.2.1 q hq
  have hν:⟪q,ν⟫_ℝ=0:=Submodule.mem_orthogonal_singleton_iff_inner_right.mp (outwardSphereNormal_spec hM hc hq).2.2.1
  have hV:⟪v,ν⟫_ℝ=⟪e i,ν⟫_ℝ:=by
    dsimp [v]
    rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hqS,roundProjection,inner_sub_left,real_inner_smul_left,hν,mul_zero,sub_zero]
  have hG:radialTangentField (gradient b) q=g:=by
    rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hqS];rfl
  have hZ k:radialTangentField (fun x=>projectorVariableGradientComponent b k x•e i) q=
      ⟪e k,g⟫_ℝ • v:=by
    rw [radialTangentField_smul]
    change radialExtension (projectorVariableGradientComponent b k) q•v=_
    rw [radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hqS]
    rfl
  have hSum: (∑k:Fin (n+2),⟪e k,ν⟫_ℝ*⟪e k,g⟫_ℝ)=⟪g,ν⟫_ℝ:=by
    simpa only [e,real_inner_comm ν,real_inner_comm ν g] using
      (EuclideanSpace.basisFun (Fin (n+2)) ℝ).sum_inner_mul_inner ν g
  unfold incrementSurfaceWedgeTest
  change ⟪e j,ν⟫_ℝ • (⟪radialTangentField (gradient b) q,ν⟫_ℝ • v -
     ⟪v,ν⟫_ℝ • radialTangentField (gradient b) q)=_
  rw [hV,hG,smul_sub,smul_smul,smul_smul]
  have hSum':(∑k:Fin (n+2),projectorVariableMatrix M c q (j,k) •
      radialTangentField (fun x=>projectorVariableGradientComponent b k x•coordinateVector i) q)=
      (⟪e j,ν⟫_ℝ*⟪g,ν⟫_ℝ)•v:=by
    calc
      _=∑k:Fin (n+2),(⟪e j,ν⟫_ℝ*(⟪e k,ν⟫_ℝ*⟪e k,g⟫_ℝ))•v:=by
        apply Finset.sum_congr rfl
        intro k _
        rw [projectorVariable_matrix_entry_normal hq,show radialTangentField (fun x=>projectorVariableGradientComponent b k x•coordinateVector i) q=⟪e k,g⟫_ℝ•v from hZ k,smul_smul]
        congr 1
        change (⟪e j,ν⟫_ℝ*⟪e k,ν⟫_ℝ)*⟪e k,g⟫_ℝ=_
        ring
      _=_:=by rw [←Finset.sum_smul,←Finset.mul_sum,hSum]
  rw [hSum',projectorVariable_matrix_entry_normal hq]

/-- Actual scalar-divergence test pairing is an ordinary radial
tangent vector test. The surface gradient is genuinely tangent to the
sphere; no ambient extension equality is assumed. -/
theorem projectorVariable_scalarDiv_pair {M:Set V} (hM:Hypersurface M)
    (f b:V→ℝ) (i j:Fin (n+2)) {q:V} (hq:q∈M):
    incrementScalarDivTest b (coordinateVector i) q*⟪surfaceGradient M f q,coordinateVector j⟫_ℝ=
      ⟪surfaceGradient M f q,radialTangentField
        (fun x=>incrementScalarDivTest b (coordinateVector i) x•coordinateVector j) q⟫_ℝ:=by
  have hs:‖q‖=1:=hM.2.2.1 q hq
  have ht:⟪surfaceGradient M f q,q⟫_ℝ=0:=surfaceGradient_position_inner_zero hM hq f
  rw [radialTangentField_smul]
  change _=⟪surfaceGradient M f q,radialExtension (incrementScalarDivTest b (coordinateVector i)) q•
    radialTangentField (fun _:V=>coordinateVector j) q⟫_ℝ
  rw [radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hs,real_inner_smul_right,
    radialTangentField,radialRetraction_eq_self_of_norm_eq_one hs,roundProjection,inner_sub_right,real_inner_smul_right,ht,mul_zero,sub_zero]

end YauGap.Rotation
