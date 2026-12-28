module

public import YauGap.Hodge.GlobalTangentialApproxSite

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function Metric Set Topology
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n→Bool}

theorem collarStep_bounds (x : ℝ) : 0≤collarStep x ∧ collarStep x≤1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

/-- Actual local one-form approximation with the original branch fields
and a compactly supported smooth partition cutoff. -/
def localTangentialBlend (V : Bool→LocalAmbient n→LocalAmbient n)
    {q : LocalAmbient n} (P : TangentialBlendSite M c V q)
    (ψ : LocalAmbient n→ℝ) (ε : ℝ) (y : LocalAmbient n) : LocalAmbient n :=
  ψ y • V P.side y+collarScalarCoefficient ψ P.τ ε y • (V (!P.side) y-V P.side y)

theorem localTangentialBlend_smooth (V : Bool→LocalAmbient n→LocalAmbient n)
    (hV : ∀ s,ContDiff ℝ ∞ (V s))
    {q : LocalAmbient n} (P : TangentialBlendSite M c V q)
    {ψ : LocalAmbient n→ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : tsupport ψ⊆P.O)
    (ε : ℝ) : ContDiff ℝ ∞ (localTangentialBlend V P ψ ε) :=
  (hψ.smul (hV _)).add ((contDiff_collarScalarCoefficient hψ P.openO P.smoothτ hsupp ε).smul
    ((hV _).sub (hV _)))

theorem localTangentialBlend_trace (V : Bool→LocalAmbient n→LocalAmbient n)
    (hCommon : ∀ y∈M,surfaceTangent M y (radialTangentField (V false) y)=
      surfaceTangent M y (radialTangentField (V true) y))
    {q : LocalAmbient n} (P : TangentialBlendSite M c V q)
    (ψ : LocalAmbient n→ℝ) (ε : ℝ) {y : LocalAmbient n} (hy : y∈M) (hyS : ‖y‖=1) :
    surfaceTangent M y (radialTangentField (localTangentialBlend V P ψ ε) y)=
      ψ y • surfaceTangent M y (radialTangentField (V false) y) := by
  let W := fun z=>V (!P.side) z-V P.side z
  change surfaceTangent M y (radialTangentField (fun z=>ψ z • V P.side z+
    collarScalarCoefficient ψ P.τ ε z • W z) y)=_
  rw [radialTangentField_add]
  change surfaceTangent M y (radialTangentField (fun z=>ψ z • V P.side z) y+
    radialTangentField (fun z=>collarScalarCoefficient ψ P.τ ε z • W z) y)=_
  rw [radialTangentField_smul,radialTangentField_smul]
  change surfaceTangent M y (radialExtension ψ y • radialTangentField (V P.side) y+
    radialExtension (collarScalarCoefficient ψ P.τ ε) y • radialTangentField W y)=_
  rw [radialExtension_eq_on_unit _ hyS,radialExtension_eq_on_unit _ hyS,map_add,map_smul,map_smul]
  have hW : surfaceTangent M y (radialTangentField W y)=0 := by
    dsimp only [W]
    rw [radialTangentField_sub]
    change surfaceTangent M y (radialTangentField (V (!P.side)) y-radialTangentField (V P.side) y)=_
    rw [map_sub]
    cases P.side <;> simp only [Bool.not_false,Bool.not_true] <;> rw [hCommon y hy,sub_self]
  rw [hW,smul_zero,add_zero]
  cases P.side
  · rfl
  · rw [hCommon y hy]

/-- Uniform actual spherical exterior-component bound on a local compact
cutoff blend; the singular transverse derivative is removed by the
genuine collar wedge estimate. -/
theorem localTangentialBlend_component_bound (V : Bool→LocalAmbient n→LocalAmbient n)
    (hV : ∀ s,ContDiff ℝ ∞ (V s))
    {q : LocalAmbient n} (P : TangentialBlendSite M c V q)
    {ψ : LocalAmbient n→ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : tsupport ψ⊆P.O)
    (u v : LocalAmbient n) :
    ∃ C:ℝ,0≤C ∧ ∀ ε,0<ε→∀ y,‖y‖=1→
      |exteriorComponent (localTangentialBlend V P ψ ε) u v y| ≤C := by
  let W := fun z=>V (!P.side) z-V P.side z
  have hW : ContDiff ℝ ∞ W := (hV _).sub (hV _)
  let A : LocalAmbient n→ℝ := fun y=>exteriorComponent (fun z=>ψ z • V P.side z) u v y
  let B : LocalAmbient n→ℝ := fun y=>exteriorComponent W u v y
  let D : LocalAmbient n→ℝ := tangentialJumpWedge ψ W u v
  obtain ⟨K,hK,hKbound⟩ := P.wedgeBound u v
  obtain ⟨L,hL,hLbound⟩ := exists_deriv_collarStep_bound
  let F : LocalAmbient n→ℝ := fun y=>|A y| + |ψ y| * |B y| + |D y| + |ψ y| *(L*K)
  have hF : ContinuousOn F (unitSphere n) := by
    intro y hy
    have hy₀ : y≠0 := by intro h; change ‖y‖=1 at hy; simp [h] at hy
    have hA := contDiffAt_exteriorComponent_one hy₀ (hψ.smul (hV P.side)) u v
    have hB := contDiffAt_exteriorComponent_one hy₀ hW u v
    have hR : ContinuousAt (roundGradient ψ) y := (contDiffAt_sphereProjectedGradient_of_contDiffAt hψ.contDiffAt).continuousAt
    have hT : ContinuousAt (radialTangentField W) y := (contDiffAt_radialTangentField hy₀ hW.contDiffAt).continuousAt
    have hD : ContinuousAt D y := ((continuousAt_const.inner hT).mul (hR.inner continuousAt_const)).sub
      ((continuousAt_const.inner hT).mul (hR.inner continuousAt_const))
    exact (((hA.abs.add (hψ.continuous.continuousAt.abs.mul hB.abs)).add hD.abs).add
      (hψ.continuous.continuousAt.abs.mul continuousAt_const)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_unitSphere n).exists_bound_of_continuousOn hF
  let C' := max C 0
  refine ⟨C',le_max_right _ _,fun ε hε y hy=>?_⟩
  have hy₀ : y≠0 := by intro h; simp [h] at hy
  by_cases hys : y∈tsupport ψ
  · let g := collarScalarCoefficient ψ P.τ ε
    have hg := contDiff_collarScalarCoefficient hψ P.openO P.smoothτ hsupp ε
    have hτ := (P.smoothτ.contDiffAt (P.openO.mem_nhds (hsupp hys))).differentiableAt (by simp)
    have he : exteriorComponent (localTangentialBlend V P ψ ε) u v y=
        A y+g y*B y+tangentialJumpWedge g W u v y := by
      change exteriorComponent (fun z=>ψ z • V P.side z+g z • W z) u v y=_
      have hv0 : ContDiff ℝ ∞ (fun z=>ψ z • V P.side z) := hψ.smul (hV P.side)
      have hv1 : ContDiff ℝ ∞ (fun z=>g z • W z) := hg.smul hW
      rw [exteriorComponent_add_smooth hy₀ hv0 hv1,
        exteriorComponent_smul hy (show DifferentiableAt ℝ g y from hg.differentiable (by simp) y) (hW.contDiffAt.of_le (by simp))]
      dsimp [A,B]
      ring
    rw [he,tangentialJumpWedge_collarCoefficient (hψ.differentiable (by simp) y) hτ ε]
    have hgB : |g y| ≤|ψ y| := by
      change |ψ y*collarStep (P.τ y/ε)| ≤_
      rw [abs_mul,abs_of_nonneg (collarStep_bounds _).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (collarStep_bounds _).2
    have hstep : |collarStep (P.τ y/ε)| ≤1 := by
      rw [abs_of_nonneg (collarStep_bounds _).1]
      exact (collarStep_bounds _).2
    have hsing := collar_wedge_derivative_bound hε hK hL (hKbound y hy (hsupp hys)) hLbound
    have hs' : |(ψ y*(deriv collarStep (P.τ y/ε)/ε))*tangentialJumpWedge P.τ W u v y| ≤|ψ y| *(L*K) := by
      rw [mul_assoc,abs_mul]
      exact mul_le_mul_of_nonneg_left hsing (abs_nonneg _)
    have hC' : F y≤C' := by
      have hh : ‖F y‖≤C' := (hC y hy).trans (le_max_left _ _)
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hh)
    calc
      _≤|A y+g y*B y| + |collarStep (P.τ y/ε)*D y+
          (ψ y*(deriv collarStep (P.τ y/ε)/ε))*tangentialJumpWedge P.τ W u v y| := abs_add_le _ _
      _≤(|A y| + |g y*B y|)+(|collarStep (P.τ y/ε)*D y| +
          |(ψ y*(deriv collarStep (P.τ y/ε)/ε))*tangentialJumpWedge P.τ W u v y|) :=
        add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _≤F y := by
        rw [abs_mul,abs_mul]
        have h1 := mul_le_mul_of_nonneg_right hgB (abs_nonneg (B y))
        have h2 := mul_le_mul_of_nonneg_right hstep (abs_nonneg (D y))
        dsimp [F]
        linarith only [h1,h2,hs']
      _≤C' := hC'
  · have he : localTangentialBlend V P ψ ε=ᶠ[𝓝 y] (fun _=>0) := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hys] with z hz
      have hzero : ψ z=0 := notMem_support.mp (fun h=>hz (subset_closure h))
      simp [localTangentialBlend,collarScalarCoefficient,hzero]
    have hRad : radialTangentField (localTangentialBlend V P ψ ε)=ᶠ[𝓝 y] (fun _=>0) := by
      have hR := (contDiffAt_radialRetraction (k:=1) hy₀).continuousAt
      have hR' : Tendsto radialRetraction (𝓝 y) (𝓝 y) := by
        simpa only [radialRetraction_eq_self_of_norm_eq_one hy] using hR.tendsto
      filter_upwards [hR'.eventually he] with z hz
      unfold radialTangentField
      rw [hz,roundProjection,inner_zero_left,zero_smul,sub_zero]
    have hD := hRad.fderiv_eq (𝕜:=ℝ)
    rw [(hasFDerivAt_const (𝕜:=ℝ) (0:LocalAmbient n) y).fderiv] at hD
    unfold exteriorComponent covariantDerivative
    rw [hD]
    simp only [ContinuousLinearMap.comp_zero,zero_apply,inner_zero_right,sub_self,abs_zero]
    exact le_max_right _ _

end YauGap.Hodge
