module
public import YauGap.Rotation.IncrementTestTrace
public import YauGap.Limit.ActualPoissonH1CurlTests
public import YauGap.Rotation.IncrementWeakExteriorTests

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
set_option maxHeartbeats 1200000

theorem increment_projection_norm_le (v:V){q:V}(hq:‖q‖=1):‖roundProjection q v‖≤‖v‖:=by
  have hSym:⟪v,q⟫_ℝ=⟪q,v⟫_ℝ:=real_inner_comm _ _
  have hOrth:⟪q,roundProjection q v⟫_ℝ=0:=by
    unfold roundProjection
    simp [inner_sub_right,real_inner_smul_right,hq,hSym]
  have hEq:v=roundProjection q v+⟪q,v⟫_ℝ • q:=by unfold roundProjection;rw [hSym];abel
  have hNorm:‖v‖^2=‖roundProjection q v‖^2+⟪q,v⟫_ℝ^2:=by
    conv_lhs => rw [hEq]
    have hOrth':⟪roundProjection q v,q⟫_ℝ=0:=(real_inner_comm _ _).trans hOrth
    rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,hq,mul_one,sq_abs,real_inner_smul_right,hOrth']
    ring
  nlinarith only [hNorm,sq_nonneg (⟪q,v⟫_ℝ),norm_nonneg (roundProjection q v),norm_nonneg v]

theorem increment_constant_radial_norm (v:V){q:V}(hq:‖q‖=1):
    ‖radialTangentField (fun _=>v) q‖≤‖v‖:=by
  rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq]
  exact increment_projection_norm_le v hq

theorem increment_wedge_algebra_norm (a X Y:V):
    ‖⟪a,Y⟫_ℝ • X-⟪a,X⟫_ℝ • Y‖≤2*‖a‖*‖X‖*‖Y‖:=by
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs]
  calc
    _≤(‖a‖*‖Y‖)*‖X‖+(‖a‖*‖X‖)*‖Y‖:=
      add_le_add (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _))
    _=_:=by ring

theorem increment_wedge_gradient_test_bound (e v:V)(he:‖e‖≤1)(hv:‖v‖≤1)
    (b:V→ℝ){q:V}(hq:‖q‖=1):
    ‖incrementWedgeTest (fun y:V=>⟪y,e⟫_ℝ) (fun _=>v) (gradient b) q‖≤2*‖roundGradient b q‖:=by
  have hY:radialTangentField (gradient b) q=roundGradient b q:=by
    rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq];rfl
  have hX:=increment_constant_radial_norm v hq
  have hE:roundGradient (fun y:V=>⟪y,e⟫_ℝ) q=roundProjection q e:=by
    rw [show (fun y:V=>⟪y,e⟫_ℝ)=fun y=>⟪e,y⟫_ℝ from funext fun y=>real_inner_comm e y]
    exact increment_projected_linear e q
  unfold incrementWedgeTest
  rw [hE,hY]
  exact (increment_wedge_algebra_norm _ _ _).trans (by
    have h0:‖roundProjection q e‖≤1:=(increment_projection_norm_le e hq).trans he
    have h1:‖radialTangentField (fun _:V=>v) q‖≤1:=hX.trans hv
    calc
      _≤2*1*1*‖roundGradient b q‖:=by gcongr
      _=_:=by ring)

theorem increment_wedge_Lip_test_bound (v:V)(hv:‖v‖≤1)(b ξ:V→ℝ){q:V}(hq:‖q‖=1):
    ‖incrementWedgeTestLip ξ (fun _=>v) (gradient b) q‖≤
      2*‖gradient (radialExtension ξ) q‖*‖roundGradient b q‖:=by
  have hY:radialTangentField (gradient b) q=roundGradient b q:=by
    rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq];rfl
  unfold incrementWedgeTestLip
  rw [hY]
  exact (increment_wedge_algebra_norm _ _ _).trans (by
    have h1:‖radialTangentField (fun _:V=>v) q‖≤1:=(increment_constant_radial_norm v hq).trans hv
    calc
      _≤2*‖gradient (radialExtension ξ) q‖*1*‖roundGradient b q‖:=by gcongr
      _=_:=by ring)

theorem increment_surface_gradient_test_bound {M:Set V}{c:Separation.Round n→Bool}
    (e v:V)(he:‖e‖≤1)(hv:‖v‖≤1)(b:V→ℝ){q:V}(hq:‖q‖=1)
    (hN:‖outwardSphereNormal M c q‖=1):
    ‖incrementSurfaceWedgeTest M c e (fun _=>v) (gradient b) q‖≤2*‖roundGradient b q‖:=by
  let N:=outwardSphereNormal M c q
  have hY:radialTangentField (gradient b) q=roundGradient b q:=by
    rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq];rfl
  have h1:‖radialTangentField (fun _:V=>v) q‖≤1:=(increment_constant_radial_norm v hq).trans hv
  have hEN:|⟪e,N⟫_ℝ|≤1:=(abs_real_inner_le_norm _ _).trans (by rw [show ‖N‖=1 from hN,mul_one];exact he)
  change ‖⟪e,N⟫_ℝ • (⟪radialTangentField (gradient b) q,N⟫_ℝ • radialTangentField (fun _:V=>v) q-
    ⟪radialTangentField (fun _:V=>v) q,N⟫_ℝ • radialTangentField (gradient b) q)‖≤_
  rw [hY,norm_smul,Real.norm_eq_abs,show ⟪roundGradient b q,N⟫_ℝ=⟪N,roundGradient b q⟫_ℝ from real_inner_comm _ _,
    show ⟪radialTangentField (fun _:V=>v) q,N⟫_ℝ=⟪N,radialTangentField (fun _:V=>v) q⟫_ℝ from real_inner_comm _ _]
  refine (mul_le_mul hEN (increment_wedge_algebra_norm _ _ _) (norm_nonneg _) (by norm_num: (0:ℝ)≤1)).trans ?_
  rw [show ‖N‖=1 from hN]
  calc
    _≤1*(2*1*1*‖roundGradient b q‖):=by gcongr
    _=_:=by ring

end YauGap.Rotation
