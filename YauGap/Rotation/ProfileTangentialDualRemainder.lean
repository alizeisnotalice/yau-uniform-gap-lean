module
public import YauGap.Rotation.SurfaceDivergenceAngular

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Zeroth-order curvature/transport receiver in the integrated tangent
kernel, with the genuinely smooth positive denominator used on support. -/
def profileTangentialZero (M:Set V)(x y:V):V:=
  let s:=⟪x,y⟫_ℝ
  let d:=wedgeTransportDenom s
  let z:=surfaceTangent M y x
  (n:ℝ)•y-((n:ℝ)*s/d)•(x+y)+(1/d)•z-
    (⟪x,z⟫_ℝ/d^2)•(x+y)

def profileTangentialTransport (x y z:V):V:=
  z-(⟪x,z⟫_ℝ/wedgeTransportDenom ⟪x,y⟫_ℝ)•(x+y)

theorem profileTangentialTransport_eq {x y z:V}(hs:⟪x,y⟫_ℝ∈Icc 0 1):
    profileTangentialTransport x y z=directSphereTransport y x z:=by
  have hB:⟪x,y⟫_ℝ∈closedBall (1/2:ℝ) (3/4:ℝ):=by
    rw [mem_closedBall,Real.dist_eq,abs_le]
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  simp [profileTangentialTransport,directSphereTransport,wedgeTransportDenom,
    wedgeTransportBump.one_of_mem_closedBall hB]

theorem profileTangentialZero_pair {M:Set V}(hM:Hypersurface M){x y:V}(hy:y∈M)
    (v:V)(hs:⟪x,y⟫_ℝ∈Icc 0 1){G:V→ℝ}(hG:ContDiff ℝ 1 G):
    surfaceKernelRemainder M x v G y=
      ⟪G y•profileTangentialZero M x y-profileTangentialTransport x y (surfaceGradient M G y),v⟫_ℝ:=by
  let a:=wedgeTransportCoeff x v
  let s:=⟪x,y⟫_ℝ
  let z:=surfaceTangent M y x
  have ha:=wedgeTransportCoeff_smooth x v
  have hda:⟪surfaceGradient M a y,x⟫_ℝ=
      ((1+s)*⟪v,z⟫_ℝ-(⟪v,x⟫_ℝ+⟪v,y⟫_ℝ)*⟪x,z⟫_ℝ)/(1+s)^2:=by
    rw [wedge_surfaceGradient_pair hM hy]
    exact wedgeTransportCoeff_derivative v z hs
  have hB:⟪x,y⟫_ℝ∈closedBall (1/2:ℝ) (3/4:ℝ):=by
    rw [mem_closedBall,Real.dist_eq,abs_le]
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  unfold surfaceKernelRemainder
  dsimp only
  rw [local_surfaceGradient_product M _ _ y (hG.differentiable_one y) (ha.differentiable (by simp) y),
    inner_add_left,real_inner_smul_left,real_inner_smul_left,
    show ⟪surfaceGradient M (wedgeTransportCoeff x v) y,x⟫_ℝ=_ from hda,wedgeTransportCoeff_value v hs]
  simp only [profileTangentialZero,profileTangentialTransport,wedgeTransportDenom,
    wedgeTransportBump.one_of_mem_closedBall hB,one_mul,inner_sub_left,inner_add_left,real_inner_smul_left]
  dsimp[s,z]
  rw [show ⟪v,x⟫_ℝ=⟪x,v⟫_ℝ from real_inner_comm _ _,
    show ⟪v,y⟫_ℝ=⟪y,v⟫_ℝ from real_inner_comm _ _,
    show ⟪v,surfaceTangent M y x⟫_ℝ=⟪surfaceTangent M y x,v⟫_ℝ from real_inner_comm _ _]
  rw [show ⟪surfaceGradient M G y,x⟫_ℝ=⟪x,surfaceGradient M G y⟫_ℝ from real_inner_comm _ _]
  field_simp [show 1+⟪x,y⟫_ℝ≠0 by linarith [hs.1]] <;> ring

/-- Exact leading density/derivative split for the actual finite profile
family. The derivative on the scalar band profile is not estimated by
its absolute supremum in the final leading constant. -/
theorem profileTangential_derivative_split {M:Set V}{χ f:V→ℝ}(hχ:ContDiff ℝ 1 χ)
    (hf:ContDiff ℝ 1 f){Φ:ℝ→ℝ}(hΦ:ContDiff ℝ 1 Φ)(y:V):
    surfaceGradient M (fun z=>χ z*Φ (f z)) y=
      Φ (f y)•surfaceGradient M χ y+
      (χ y*deriv Φ (f y))•surfaceGradient M f y:=by
  change surfaceGradient M (fun z=>χ z*(Φ ∘ f) z) y=_
  rw [local_surfaceGradient_product M _ _ y (hχ.differentiable_one y)
    ((hΦ.comp hf).differentiable_one y)]
  have hh:surfaceGradient M (fun z=>Φ (f z)) y=deriv Φ (f y)•surfaceGradient M f y:=by
    unfold surfaceGradient gradient
    have hD:=((hΦ.differentiable_one _).hasDerivAt.comp_hasFDerivAt y (hf.differentiable_one y).hasFDerivAt).fderiv
    change fderiv ℝ (fun z=>Φ (f z)) y=_ at hD
    rw [hD,map_smul,map_smul]
  change χ y•surfaceGradient M (fun z=>Φ (f z)) y+Φ (f y)•surfaceGradient M χ y=_
  rw [hh,smul_smul]; exact add_comm _ _

end YauGap.Rotation
