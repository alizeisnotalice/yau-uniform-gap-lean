module

public import YauGap.Hodge.GlobalTangentialApproxLocalLimits
public import YauGap.Sampling.VolumeFiniteCutoffs

@[expose] public noncomputable section

open scoped BigOperators ContDiff InnerProductSpace Topology
open Filter Function Metric Set Topology
open YauGap.Geometry YauGap.Limit YauGap.Separation YauGap.Harmonic

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n→Bool}

theorem radialTangentField_zero_fun :
    radialTangentField (fun _ : LocalAmbient n=> (0:LocalAmbient n))=fun _=>0 := by
  funext q
  simp [radialTangentField,roundProjection]

theorem exteriorComponent_zero_fun (u v q : LocalAmbient n) :
    exteriorComponent (fun _=>0) u v q=0 := by
  unfold exteriorComponent covariantDerivative
  rw [radialTangentField_zero_fun,(hasFDerivAt_const (𝕜:=ℝ) (0:LocalAmbient n) q).fderiv]
  simp [ContinuousLinearMap.comp_zero]

theorem radialTangentField_finset_sum {ι : Type*} (s : Finset ι)
    (V : ι→LocalAmbient n→LocalAmbient n) (q : LocalAmbient n) :
    radialTangentField (fun y=>∑ i∈s,V i y) q=∑ i∈s,radialTangentField (V i) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,radialTangentField_zero_fun]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [radialTangentField_add]
    change radialTangentField (V i) q+radialTangentField (fun y=>∑ j∈s,V j y) q=_
    rw [ih]

theorem exteriorComponent_finset_sum {ι : Type*} (s : Finset ι)
    (V : ι→LocalAmbient n→LocalAmbient n) (hV : ∀ i,ContDiff ℝ ∞ (V i))
    {q : LocalAmbient n} (hq : q≠0) (u v : LocalAmbient n) :
    exteriorComponent (fun y=>∑ i∈s,V i y) u v q=∑ i∈s,exteriorComponent (V i) u v q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,exteriorComponent_zero_fun]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hs : ContDiff ℝ ∞ (fun y=>∑ j∈s,V j y) := ContDiff.sum fun j _=>hV j
    rw [exteriorComponent_add_smooth hq (hV i) hs,ih]

/-- Ambient germ equality at a unit point induces equality of the radial
tangent extensions as germs. -/
theorem radialTangentField_eventuallyEq {V W : LocalAmbient n→LocalAmbient n}
    {q : LocalAmbient n} (hq : ‖q‖=1) (he : V=ᶠ[𝓝 q] W) :
    radialTangentField V=ᶠ[𝓝 q] radialTangentField W := by
  have hq₀ : q≠0 := by intro h; simp[h] at hq
  have hR := (contDiffAt_radialRetraction (k:=1) hq₀).continuousAt
  have hR' : Tendsto radialRetraction (𝓝 q) (𝓝 q) := by
    simpa only [radialRetraction_eq_self_of_norm_eq_one hq] using hR.tendsto
  filter_upwards [hR'.eventually he] with y hy
  unfold radialTangentField
  rw [hy]

/-- All global approximating one-forms are constructed simultaneously
using a finite actual smooth partition subordinate to the sphere/chart
cover. Tangential trace is exact, and value/exterior norms are bounded
on the entire sphere, including the shrinking collars. -/
theorem exists_globalTangentialSmoothAtlas (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    (V : Bool→LocalAmbient n→LocalAmbient n) (hV : ∀ s,ContDiff ℝ ∞ (V s))
    (hCommon : ∀ y∈M,surfaceTangent M y (radialTangentField (V false) y)=
      surfaceTangent M y (radialTangentField (V true) y)) :
    ∃ (A : ℕ→LocalAmbient n→LocalAmbient n) (C D : ℝ),
      (∀ j,ContDiff ℝ ∞ (A j)) ∧ 0≤C ∧ 0≤D ∧
      (∀ j y,‖y‖=1→‖radialTangentField (A j) y‖≤C) ∧
      (∀ j y,‖y‖=1→exteriorEnergy (A j) y≤D) ∧
      (∀ j,∀ y∈M,surfaceTangent M y (radialTangentField (A j) y)=
         surfaceTangent M y (radialTangentField (V false) y)) ∧
      (∀ s y,y∈region M c s→∀ᶠ j in atTop,
        radialTangentField (A j)=ᶠ[𝓝 y] radialTangentField (V s)) := by
  classical
  let P (q : unitSphere n) : TangentialBlendSite M c V q := Classical.choice
    (exists_tangentialBlendSite hM hc V hV hCommon q.property)
  let O (q : unitSphere n) := (P q).O
  have hCover : unitSphere n⊆⋃ q,O q := fun y hy=>mem_iUnion.mpr
    ⟨⟨y,hy⟩,(P ⟨y,hy⟩).memO⟩
  obtain ⟨s,ψ,hψ,_,hSum⟩ := Sampling.exists_finite_smooth_cutoffs_of_isCompact
    (isCompact_unitSphere n) O (fun q=>(P q).openO) hCover
  let ε (j:ℕ) := (1:ℝ)/(j+1)
  have hε (j:ℕ) : 0<ε j := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε,Function.comp_def,one_div] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let U (i:s) (j:ℕ) := localTangentialBlend V (P i.val) (ψ i) (ε j)
  let A (j:ℕ) (y:LocalAmbient n) := ∑ i:s,U i j y
  have hUs (i:s) (j:ℕ) : ContDiff ℝ ∞ (U i j) :=
    localTangentialBlend_smooth V hV (P i.val) (hψ i).1 (hψ i).2.2 (ε j)
  have hAs (j:ℕ) : ContDiff ℝ ∞ (A j) := ContDiff.sum fun i _=>hUs i j
  choose C hC hCbound using fun i:s=>localTangentialBlend_value_bound V hV (P i.val) (hψ i).1
  choose D hD hDbound using fun (i:s) (a b:Fin (n+2))=>
    localTangentialBlend_component_bound V hV (P i.val) (hψ i).1 (hψ i).2.2
      (coordinateVector a) (coordinateVector b)
  let C' := ∑ i:s,C i
  let D' := 1/2*∑ a:Fin (n+2),∑ b:Fin (n+2),(∑ i:s,D i a b)^2
  have hC' : 0≤C' := Finset.sum_nonneg fun i _=>hC i
  have hD' : 0≤D' := by dsimp [D']; positivity
  refine ⟨A,C',D',hAs,hC',hD',?_,?_,?_,?_⟩
  · intro j y hy
    dsimp only [A]
    rw [radialTangentField_finset_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _=>hCbound i (ε j) y hy)
  · intro j y hy
    have hy₀ : y≠0 := by intro h; simp [h] at hy
    change 1/2*∑ a:Fin (n+2),∑ b:Fin (n+2),
      (exteriorComponent (A j) (coordinateVector a) (coordinateVector b) y)^2≤D'
    dsimp only [D']
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro b _
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ _
    dsimp only [A]
    rw [exteriorComponent_finset_sum _ _ (fun i=>hUs i j) hy₀]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _=>hDbound i a b (ε j) (hε j) y hy)
  · intro j y hy
    dsimp only [A]
    rw [radialTangentField_finset_sum,map_sum]
    have hyS := hM.2.2.1 _ hy
    rw [Finset.sum_congr rfl (fun i _=>localTangentialBlend_trace V hCommon (P i.val) (ψ i) (ε j) hy hyS),
      ← Finset.sum_smul,hSum y hyS,one_smul]
  · intro t y hy
    have hyS : ‖y‖=1 := mem_sphere_zero_iff_norm.mp (region_subset M c t hy).1
    have hy₀ : y≠0 := by intro h; simp[h] at hyS
    have hLoc (i:s) : ∀ᶠ j in atTop,U i j=ᶠ[𝓝 y] fun z=>ψ i z • V t z :=
      localTangentialBlend_eventually_eq_of_region V (P i.val) (hψ i).2.2 ε hε hεlim hy
    filter_upwards [eventually_all.mpr hLoc] with j hj
    let B : LocalAmbient n→LocalAmbient n := fun z=>(∑ i:s,ψ i z) • V t z
    have hA : A j=ᶠ[𝓝 y] B := by
      filter_upwards [eventually_all.mpr hj] with z hz
      change ∑ i:s,U i j z=(∑ i:s,ψ i z) • V t z
      rw [Finset.sum_congr rfl (fun i _=>hz i),← Finset.sum_smul]
    refine (radialTangentField_eventuallyEq hyS hA).trans ?_
    have hN : ∀ᶠ z in 𝓝 y,z≠0 := isOpen_ne.mem_nhds hy₀
    filter_upwards [hN] with z hz
    have hh := hSum (radialRetraction z) (norm_radialRetraction hz)
    change roundProjection (radialRetraction z) (B (radialRetraction z))=
      roundProjection (radialRetraction z) (V t (radialRetraction z))
    change roundProjection (radialRetraction z) ((∑ i:s,ψ i (radialRetraction z)) • V t (radialRetraction z))=_
    rw [hh,one_smul]

end YauGap.Hodge
