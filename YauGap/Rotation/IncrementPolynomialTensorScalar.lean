module
public import YauGap.Rotation.IncrementScalarPolynomial

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace BigOperators
open YauGap.Geometry YauGap.Hodge YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

def incrementSmoothRestrict (n:ℕ):SmoothSphereTests n→ₗ[ℝ]C(RoundSphere n,ℝ) where
  toFun f:=roundRestrict f.val (SmoothSphereTests.smooth f).continuous
  map_add' f g:=by ext q; rfl
  map_smul' := by
    intro k f
    ext q
    change k*f.val q.val=k*f.val q.val
    rfl

theorem increment_polynomial_smooth_representative {g:C(S,ℝ)}
    (hg:g∈powerSpan (zonalLinear n).range):
    ∃ f:SmoothSphereTests n, incrementSmoothRestrict n f=g:=by
  have hi:powerSpan (zonalLinear n).range≤(incrementSmoothRestrict n).range:=by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨z,k⟩,rfl⟩
    obtain ⟨u,hu⟩:=z.property
    change ((z:C(S,ℝ))^k)∈(incrementSmoothRestrict n).range
    rw [←hu]
    refine ⟨⟨(fun q=>⟪u,q⟫_ℝ^k), (show ContDiff ℝ ∞ (fun q:V=>⟪u,q⟫_ℝ^k) from (innerSL ℝ u).contDiff.pow k)⟩,?_⟩
    apply ContinuousMap.ext
    intro q
    simp [incrementSmoothRestrict,zonalLinear,roundRestrict]
  exact hi hg

theorem increment_polynomial_scalar_approx (g:C(S,ℝ)):
    ∃ a:ℕ→SmoothSphereTests n,
      (∀j,incrementSmoothRestrict n (a j)∈powerSpan (zonalLinear n).range) ∧
      Tendsto (fun j=>incrementSmoothRestrict n (a j)) atTop (𝓝 g):=by
  have hg:g∈closure (powerSpan (zonalLinear n).range:Set C(S,ℝ)):=by
    change g∈(powerSpan (zonalLinear n).range).topologicalClosure
    rw [zonalLinear_powerSpan_dense]
    exact Submodule.mem_top
  obtain ⟨v,hv,hlim⟩:=mem_closure_iff_seq_limit.mp hg
  choose a ha using fun j=>increment_polynomial_smooth_representative (hv j)
  exact ⟨a,fun j=>ha j ▸ hv j,hlim.congr (fun j=>(ha j).symm)⟩

end YauGap.Rotation
