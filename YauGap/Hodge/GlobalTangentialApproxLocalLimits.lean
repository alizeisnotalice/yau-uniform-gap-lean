module

public import YauGap.Hodge.GlobalTangentialApproxLocal

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function Metric Set Topology
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n→Bool}

private theorem region_side_unique {y:LocalAmbient n} {s t:Bool} (hy:y∈region M c s) (hz:y∈region M c t) : s=t := by
  cases s <;> cases t
  · rfl
  · exact False.elim (Set.disjoint_left.mp (region_disjoint M c) hy hz)
  · exact False.elim (Set.disjoint_left.mp (region_disjoint M c) hz hy)
  · rfl

/-- Away from the true interface a local blend eventually agrees with
its original smooth branch as an ambient germ, not merely in measure. -/
theorem localTangentialBlend_eventually_eq_of_region
    (V : Bool→LocalAmbient n→LocalAmbient n)
    {q : LocalAmbient n} (P : TangentialBlendSite M c V q)
    {ψ : LocalAmbient n→ℝ} (hsupp : tsupport ψ⊆P.O)
    (ε : ℕ→ℝ) (hε : ∀ j,0<ε j) (hεlim : Tendsto ε atTop (𝓝 0))
    {y : LocalAmbient n} {s : Bool} (hy : y∈region M c s) :
    ∀ᶠ j in atTop,localTangentialBlend V P ψ (ε j)=ᶠ[𝓝 y] fun z=>ψ z • V s z := by
  have hyS : y∈unitSphere n := mem_sphere_zero_iff_norm.mp (region_subset M c s hy).1
  have hyM : y∉M := (region_subset M c s hy).2
  by_cases hys : y∈tsupport ψ
  · have hτne : P.τ y≠0 := fun hz=>hyM ((P.interface y hyS (hsupp hys)).mpr hz)
    have hτc := P.smoothτ.continuousOn.continuousAt (P.openO.mem_nhds (hsupp hys))
    rcases lt_or_gt_of_ne hτne with hneg|hpos
    · have hside : s=P.side := region_side_unique hy (P.negative y hyS (hsupp hys) hneg)
      have hNear : ∀ᶠ z in 𝓝 y,P.τ z<P.τ y/2 :=
        hτc.eventually (gt_mem_nhds (by linarith))
      have hSmall : ∀ᶠ j in atTop,ε j< -(P.τ y)/2 :=
        hεlim.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hSmall] with j hj
      filter_upwards [hNear] with z hz
      have hstep : collarStep (P.τ z/ε j)=0 :=
        collarStep_zero ((div_le_iff₀ (hε j)).mpr (by linarith))
      simp [localTangentialBlend,collarScalarCoefficient,hstep,hside]
    · have hside : s= !P.side := region_side_unique hy (P.positive y hyS (hsupp hys) hpos)
      have hNear : ∀ᶠ z in 𝓝 y,P.τ y/2<P.τ z :=
        hτc.eventually (lt_mem_nhds (by linarith))
      have hSmall : ∀ᶠ j in atTop,ε j<P.τ y/2 :=
        hεlim.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hSmall] with j hj
      filter_upwards [hNear] with z hz
      have hstep : collarStep (P.τ z/ε j)=1 :=
        collarStep_one ((le_div_iff₀ (hε j)).mpr (by linarith))
      simp only [localTangentialBlend,collarScalarCoefficient,hstep,mul_one,hside,smul_sub]
      abel
  · apply Eventually.of_forall
    intro j
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hys] with z hz
    have he : ψ z=0 := notMem_support.mp (fun h=>hz (subset_closure h))
    simp [localTangentialBlend,collarScalarCoefficient,he]

/-- Uniform value bound for each actual local smooth one-form blend. -/
theorem localTangentialBlend_value_bound (V : Bool→LocalAmbient n→LocalAmbient n)
    (hV : ∀ s,ContDiff ℝ ∞ (V s))
    {q : LocalAmbient n} (P : TangentialBlendSite M c V q)
    {ψ : LocalAmbient n→ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ∃ C:ℝ,0≤C ∧ ∀ ε y,‖y‖=1→‖radialTangentField (localTangentialBlend V P ψ ε) y‖≤C := by
  let W := fun z=>V (!P.side) z-V P.side z
  have hW : ContDiff ℝ ∞ W := (hV _).sub (hV _)
  let R : LocalAmbient n→ℝ := fun y=>|ψ y| *(‖radialTangentField (V P.side) y‖+‖radialTangentField W y‖)
  have hR : ContinuousOn R (unitSphere n) := by
    intro y hy
    have hy₀ : y≠0 := by intro h; change ‖y‖=1 at hy; simp [h] at hy
    exact (hψ.continuous.continuousAt.abs.mul
      (((contDiffAt_radialTangentField hy₀ (hV P.side).contDiffAt).continuousAt.norm).add
      (contDiffAt_radialTangentField hy₀ hW.contDiffAt).continuousAt.norm)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_unitSphere n).exists_bound_of_continuousOn hR
  refine ⟨max C 0,le_max_right _ _,fun ε y hy=>?_⟩
  let g := collarScalarCoefficient ψ P.τ ε
  change ‖radialTangentField (fun z=>ψ z • V P.side z+g z • W z) y‖≤_
  rw [radialTangentField_add]
  change ‖radialTangentField (fun z=>ψ z • V P.side z) y+
    radialTangentField (fun z=>g z • W z) y‖≤_
  rw [radialTangentField_smul,radialTangentField_smul]
  change ‖radialExtension ψ y • radialTangentField (V P.side) y+
    radialExtension g y • radialTangentField W y‖≤_
  rw [radialExtension_eq_on_unit _ hy,radialExtension_eq_on_unit _ hy]
  have hg : |g y| ≤|ψ y| := by
    change |ψ y*collarStep (P.τ y/ε)| ≤_
    rw [abs_mul,abs_of_nonneg (collarStep_bounds _).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (collarStep_bounds _).2
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have hh := mul_le_mul_of_nonneg_right hg (norm_nonneg (radialTangentField W y))
  have hR' : R y≤max C 0 := by
    have hh : ‖R y‖≤max C 0 := (hC y hy).trans (le_max_left _ _)
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hh)
  dsimp [R] at hR'
  nlinarith only [hh,hR']

end YauGap.Hodge
