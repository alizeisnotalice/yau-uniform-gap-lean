module
public import YauGap.Rotation.SurfaceDivergenceSchur
public import YauGap.Rotation.ProjectedGradientRegularAngle
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- On the fixed compact smooth hypersurface the actual outward normal is
Lipschitz for ambient chord distance; the constant may depend on the surface. -/
theorem surfaceDivergence_normal_lipschitz {M:Set V}(hM:Hypersurface M)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c):
    ∃ C:NNReal,LipschitzOnWith C (outwardSphereNormal M c) M:=by
  have hloc:LocallyLipschitzOn M (outwardSphereNormal M c):=by
    intro x hx
    obtain ⟨N,hN,he⟩:=exists_ambient_outwardSphereNormal hM hc hx
    obtain ⟨C,s,hs,hC⟩:=(hN.of_le (show (1:ℕ∞ω)≤(∞:ℕ∞ω) by simp)).exists_lipschitzOnWith
    let t:=s∩{y|y ∈ M → outwardSphereNormal M c y=N y}∩M
    have ht:t∈𝓝[M] x:=inter_mem (nhdsWithin_le_nhds (inter_mem hs he)) self_mem_nhdsWithin
    refine ⟨C,t,ht,?_⟩
    intro a ha b hb
    have hea:outwardSphereNormal M c a=N a:=ha.1.2 ha.2
    have heb:outwardSphereNormal M c b=N b:=hb.1.2 hb.2
    rw [hea,heb]
    exact hC ha.1.1 hb.1.1
  exact hloc.exists_lipschitzOnWith_of_compact hM.1

/-- The transported normal component projected to the target surface
tangent is order chord distance on the fixed surface. -/
theorem surfaceDivergence_projected_normal_bound {M:Set V}(hM:Hypersurface M)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {C:NNReal}(hC:LipschitzOnWith C (outwardSphereNormal M c) M)
    {x y:V}(hx:x∈M)(hy:y∈M)(hd:dist x y≤1):
    ‖surfaceTangent M x (directSphereTransport y x (outwardSphereNormal M c y))‖≤
      ((C:ℝ)+2)*dist x y:=by
  let N:=outwardSphereNormal M c
  let T:=surfaceTangent M x
  have hνX:=outwardSphereNormal_spec hM hc hx
  have hνY:=outwardSphereNormal_spec hM hc hy
  have hTanY:⟪y,N y⟫_ℝ=0:=Submodule.mem_orthogonal_singleton_iff_inner_right.mp hνY.2.2.1
  have hp:T (N x)=0:=hνX.2.1
  have hE:‖directSphereTransport y x (N y)-N y‖≤2*dist x y:=by
    rw [dist_comm x y] at hd ⊢
    simpa only [show ‖N y‖=1 from hνY.1,mul_one] using projectedRegular_transport_error (hM.2.2.1 y hy)
      (hM.2.2.1 x hx) hTanY hd
  have hD:‖N y-N x‖≤(C:ℝ)*dist x y:=by
    rw [←dist_eq_norm,dist_comm x y]
    exact (hC.dist_le_mul y hy x hx)
  calc
    _=‖T (directSphereTransport y x (N y)-N x)‖:=by rw [map_sub,hp,sub_zero]
    _≤‖directSphereTransport y x (N y)-N x‖:=wedge_surfaceTangent_norm_le hM hx _
    _≤‖directSphereTransport y x (N y)-N y‖+‖N y-N x‖:=by
      rw [show directSphereTransport y x (N y)-N x=(directSphereTransport y x (N y)-N y)+(N y-N x) by abel]
      exact norm_add_le _ _
    _≤_:=by linarith [hE,hD]

end YauGap.Rotation
