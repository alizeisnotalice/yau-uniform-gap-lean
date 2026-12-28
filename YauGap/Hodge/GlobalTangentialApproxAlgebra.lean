module

public import YauGap.Hodge.ProductTest
public import YauGap.Hodge.CollarBlend
public import YauGap.Hodge.TraceField
public import YauGap.Geometry.ReillyFlux

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function Set
open YauGap.Geometry YauGap.Limit

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)}

/-- A scalar defining function's gradient projected to the interface vanishes
when the function is locally constant on the interface. -/
theorem surfaceTangent_roundGradient_eq_zero_of_local_zero (hM : Hypersurface M)
    {q : LocalAmbient n} (hq : q∈M) {τ : LocalAmbient n→ℝ}
    (hτ : DifferentiableAt ℝ τ q)
    (hzero : ∀ᶠ y in 𝓝[M] q,τ y=0) :
    surfaceTangent M q (roundGradient τ q)=0 := by
  obtain ⟨U,X,hPatch,x,hx,rfl⟩ := hM.2.2.2.1 q hq
  have hX := (hPatch.2.1.contDiffAt (hPatch.1.mem_nhds hx)).differentiableAt (by simp)
  have hUevent : ∀ᶠ y in 𝓝 x,y∈U := hPatch.1.mem_nhds hx
  have hXM : Tendsto X (𝓝 x) (𝓝[M] (X x)) := by
    rw [nhdsWithin, tendsto_inf]
    exact ⟨hX.continuousAt.tendsto,tendsto_principal.mpr
      (hUevent.mono fun y hy => Area.patch_image_subset hPatch Subset.rfl ⟨y,hy,rfl⟩)⟩
  have hloc : τ∘X=ᶠ[𝓝 x] (fun _=> (0:ℝ)) := hXM.eventually hzero
  have hDiff := hloc.fderiv_eq (𝕜 := ℝ)
  rw [(hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x).fderiv] at hDiff
  have hRad : surfaceTangent M (X x) (roundGradient τ (X x))=surfaceGradient M τ (X x) := by
    rw [surfaceTangent_eq_chart hPatch hx,surfaceGradient,surfaceTangent_eq_chart hPatch hx,
      roundGradient,roundProjection,map_sub,map_smul]
    have hS : ∀ᶠ y in 𝓝 x, ‖X y‖=1 := hUevent.mono fun y hy =>
      hM.2.2.1 _ (Area.patch_image_subset hPatch Subset.rfl ⟨y,hy,rfl⟩)
    change tangentProjection X x (gradient τ (X x))-
      ⟪gradient τ (X x),X x⟫_ℝ • tangentProjection X x (X x)=_
    rw [tangentProjection_position_eq_zero hX hS,smul_zero,sub_zero]
    rfl
  rw [hRad]
  have hm : surfaceGradient M τ (X x)∈LinearMap.range (fderiv ℝ X x).toLinearMap := by
    rw [surfaceGradient,surfaceTangent_eq_chart hPatch hx,tangent]
    exact Submodule.starProjection_apply_mem _ _
  obtain ⟨v,hv⟩ := hm
  have he := inner_surfaceGradient_chartDiff hPatch hx hτ v
  change fderiv ℝ X x v=surfaceGradient M τ (X x) at hv
  rw [hv,hDiff,real_inner_self_eq_norm_sq] at he
  simpa using he

/-- The actual alternating product of the transverse smooth coordinate
gradient and the jump in the one-form. -/
def tangentialJumpWedge (τ : LocalAmbient n→ℝ) (W : LocalAmbient n→LocalAmbient n)
    (u v q : LocalAmbient n) : ℝ :=
  ⟪u,radialTangentField W q⟫_ℝ*⟪roundGradient τ q,v⟫_ℝ-
    ⟪v,radialTangentField W q⟫_ℝ*⟪roundGradient τ q,u⟫_ℝ

/-- At a real wall point the wedge vanishes: both tangent-to-sphere
vectors are along the same single normal line. -/
theorem tangentialJumpWedge_zero_on_wall (hM : Hypersurface M)
    {q : LocalAmbient n} (hq : q∈M) {τ : LocalAmbient n→ℝ}
    (hτ : DifferentiableAt ℝ τ q) (hzero : ∀ᶠ y in 𝓝[M] q,τ y=0)
    (W : LocalAmbient n→LocalAmbient n)
    (hCommon : surfaceTangent M q (radialTangentField W q)=0)
    (u v : LocalAmbient n) : tangentialJumpWedge τ W u v q=0 := by
  have hT := surfaceTangent_roundGradient_eq_zero_of_local_zero hM hq hτ hzero
  obtain ⟨U,X,hPatch,x,hx,rfl⟩ := hM.2.2.2.1 q hq
  have hX := (hPatch.2.1.contDiffAt (hPatch.1.mem_nhds hx)).differentiableAt (by simp)
  have hUevent : ∀ᶠ y in 𝓝 x,y∈U := hPatch.1.mem_nhds hx
  have hS : ∀ᶠ y in 𝓝 x, ‖X y‖=1 := hUevent.mono fun y hy =>
    hM.2.2.1 _ (Area.patch_image_subset hPatch Subset.rfl ⟨y,hy,rfl⟩)
  obtain ⟨ν,hνnorm,hν⟩ := exists_unit_sphericalNormal hX hS (hPatch.2.2.1 x hx)
  have h1 : ⟪radialTangentField W (X x),X x⟫_ℝ=0 := by rw [real_inner_comm]; exact inner_radialTangentField_position W _
  have h2 : ⟪roundGradient τ (X x),X x⟫_ℝ=0 := by
    rw [real_inner_comm,roundGradient,inner_roundProjection_eq_zero hS.self_of_nhds]
  have he1 := sphereTangent_decompose hX hS (hPatch.2.2.1 x hx) hνnorm hν h1
  have he2 := sphereTangent_decompose hX hS (hPatch.2.2.1 x hx) hνnorm hν h2
  rw [surfaceTangent_eq_chart hPatch hx] at hCommon hT
  change tangentProjection X x (radialTangentField W (X x))=0 at hCommon
  change tangentProjection X x (roundGradient τ (X x))=0 at hT
  rw [hCommon,zero_add] at he1
  rw [hT,zero_add] at he2
  unfold tangentialJumpWedge
  conv_lhs => rw [he1,he2]
  simp only [real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm ν v,real_inner_comm ν u]
  ring

/-- The exact exterior component product rule for a smooth scalar cutoff. -/
def exteriorComponent (V : LocalAmbient n→LocalAmbient n) (u v q : LocalAmbient n) : ℝ :=
  ⟪u,covariantDerivative V q v⟫_ℝ-⟪v,covariantDerivative V q u⟫_ℝ

theorem exteriorComponent_smul {τ : LocalAmbient n→ℝ}
    {W : LocalAmbient n→LocalAmbient n} {q : LocalAmbient n}
    (hq : ‖q‖=1) (hτ : DifferentiableAt ℝ τ q) (hW : ContDiffAt ℝ 1 W q)
    (u v : LocalAmbient n) :
    exteriorComponent (fun p=>τ p • W p) u v q =
      τ q*exteriorComponent W u v q+tangentialJumpWedge τ W u v q := by
  unfold exteriorComponent tangentialJumpWedge
  rw [covariantDerivative_smul hq hτ hW]
  change ⟪u,τ q • covariantDerivative W q v+⟪roundGradient τ q,v⟫_ℝ • radialTangentField W q⟫_ℝ-
      ⟪v,τ q • covariantDerivative W q u+⟪roundGradient τ q,u⟫_ℝ • radialTangentField W q⟫_ℝ=_
  simp only [inner_add_right,real_inner_smul_right]
  ring

end YauGap.Hodge
