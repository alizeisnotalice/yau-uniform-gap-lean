module

public import YauGap.Frequency.PhysicalFilterError
public import YauGap.Hodge.FilteredGraph
public import YauGap.Normalization.SelectedComponents

/-! # Actual centered Sobolev defect for the same full resolvent filters -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal InnerProductSpace

namespace YauGap.Frequency

open YauGap.Normal Resolvent Intrinsic Normalization Hodge Geometry

variable {n : ℕ} {M : Set (E (n+2))}

/-- Actual centered smooth graph element of a given ambient trace. -/
def centeredPhysicalTest (hM : Hypersurface M) (u : SmoothPhysicalTrace n) : testSpace hM :=
  ⟨centeredPair hM (smoothPair hM u.value u.smooth),
    centeredPair_mem_testSpace hM ⟨u.value,u.smooth,rfl⟩⟩

theorem embed_centeredPhysicalTest (hM : Hypersurface M) (u : SmoothPhysicalTrace n) :
    embed hM (centeredPhysicalTest hM u) =
      (centered hM).orthogonalProjectionOnto (u.vec hM) := rfl

theorem projection_fullP (hM : Hypersurface M) {t : ℝ} (ht : 0<t)
    (x : ScalarL2 M) :
    (centered hM).orthogonalProjectionOnto (fullP hM t x) =
      (inverseNormal hM).P t ((centered hM).orthogonalProjectionOnto x) := by
  let π := (centered hM).orthogonalProjectionOnto
  let T := inverseNormal hM
  have he : π (fullP hM t x) = π x - T.R t (π x) := by
    change π (x - (T.R t (π x)).val) = _
    rw [map_sub,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact he.trans (eq_sub_of_add_eq (T.split ht (π x))).symm

theorem projection_fullR (hM : Hypersurface M) {t : ℝ} (ht : 0<t)
    (x : ScalarL2 M) :
    (centered hM).orthogonalProjectionOnto (fullR hM t x) =
      (inverseNormal hM).R t ((centered hM).orthogonalProjectionOnto x) := by
  let π := (centered hM).orthogonalProjectionOnto
  have hh := congrArg π (full_split hM t x)
  change π (fullP hM t x+fullR hM t x)=π x at hh
  rw [map_add,projection_fullP hM ht] at hh
  exact add_left_cancel (hh.trans ((inverseNormal hM).split ht (π x)).symm)

theorem centeredPhysicalTest_resolvent (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (u : SmoothPhysicalTrace n) :
    centeredPhysicalTest hM (u.resolvent hM hn ht) =
      Normal.P hM hn t (centeredPhysicalTest hM u) := by
  apply embed_injective hM
  rw [embed_centeredPhysicalTest,SmoothPhysicalTrace.vec_resolvent,projection_fullP hM ht,
    embed_P hM hn ht,embed_centeredPhysicalTest]

theorem centeredPhysicalTest_residual (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (u : SmoothPhysicalTrace n) :
    centeredPhysicalTest hM (u.residual hM hn ht) =
      Normal.R hM hn t (centeredPhysicalTest hM u) := by
  apply embed_injective hM
  rw [embed_centeredPhysicalTest,SmoothPhysicalTrace.vec_residual,projection_fullR hM ht,
    embed_R hM hn ht,embed_centeredPhysicalTest]

theorem centeredPhysicalTest_scale (hM : Hypersurface M) (r : ℝ) (u : SmoothPhysicalTrace n) :
    centeredPhysicalTest hM (u.scale r) = r • centeredPhysicalTest hM u := by
  apply embed_injective hM
  rw [map_smul,embed_centeredPhysicalTest,SmoothPhysicalTrace.vec_scale,map_smul,embed_centeredPhysicalTest]

theorem actual_centeredPhysicalTest_repr (hM : Hypersurface M) (u : SmoothPhysicalTrace n) :
    let c := ∫ x,u.value x ∂areaProbability M
    let f := fun x=>u.value x-c
    let hf := u.smooth.sub (contDiff_const (c:=c))
    (centeredPhysicalTest hM u).val = smoothPair hM f hf := by
  let x := u.vec hM
  let π := (centered hM).orthogonalProjectionOnto
  obtain ⟨c,hc⟩ := remove_constant hM x
  let f₀ := fun q=>u.value q-c
  have hf₀ : ContDiff ℝ ∞ f₀ := u.smooth.sub contDiff_const
  have h₀ : (embed hM (centeredPhysicalTest hM u)).val=surfaceL2 hM f₀ hf₀.continuous := by
    rw [embed_centeredPhysicalTest,surfaceL2_sub hM u.smooth.continuous (continuous_const (y:=c)),
      const_surfaceL2]
    exact (sub_eq_of_eq_add hc).symm
  have hr := repr_of_value hM (centeredPhysicalTest hM u) hf₀ h₀
  have hmean := repr_mean hM hr
  have hI := surface_integrable_of_continuousOn hM u.smooth.continuous.continuousOn
  have hA := area_pos hM
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hC : c = ∫ q,u.value q∂areaProbability M := by
    change (∫ q,u.value q-c∂surfaceMeasure M)=0 at hmean
    rw [integral_sub hI (integrable_const c),integral_const,smul_eq_mul,
      show (surfaceMeasure M).real univ=area M from rfl] at hmean
    rw [integral_areaProbability hM]
    apply (eq_div_iff hA.ne').2
    nlinarith
  dsimp only
  rw [←hC]
  exact hr

theorem center_mass_identity (hM : Hypersurface M) (u : SmoothPhysicalTrace n) :
    let c := ∫ x,u.value x∂areaProbability M
    surfaceMass M (fun x=>u.value x-c)=surfaceMass M u.value-c^2*area M := by
  let c := ∫ x,u.value x∂areaProbability M
  let : IsFiniteMeasure (surfaceMeasure M) := surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hf := surface_integrable_of_continuousOn hM u.smooth.continuous.continuousOn
  have hf₂ := surface_integrable_of_continuousOn hM (u.smooth.continuous.pow 2).continuousOn
  change Integrable (fun x=>(u.value x)^2) (surfaceMeasure M) at hf₂
  have hμ : c*area M = ∫ x,u.value x∂surfaceMeasure M := by
    dsimp [c]
    rw [integral_areaProbability hM]
    field_simp [(area_pos hM).ne']
  change surfaceMass M (fun x=>u.value x-c)=surfaceMass M u.value-c^2*area M
  unfold surfaceMass
  rw [show (fun x=>(u.value x-c)^2) =
    ((fun x=>(u.value x)^2)-(fun x=>(2*c)*u.value x))+(fun _=>c^2) by
      funext x; simp only [Pi.add_apply,Pi.sub_apply];ring]
  rw [integral_add' (hf₂.sub (hf.const_mul (2*c))) (integrable_const (c^2))]
  simp only [Pi.sub_apply]
  rw [integral_sub hf₂ (hf.const_mul (2*c)),integral_const_mul,integral_const,smul_eq_mul,
    show (surfaceMeasure M).real univ=area M from rfl,←hμ]
  ring

theorem centeredPhysicalTest_defect (hM : Hypersurface M) (u : SmoothPhysicalTrace n) :
    B hM (centeredPhysicalTest hM u) (centeredPhysicalTest hM u) =
      area M*centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) u.value := by
  let c := ∫ x,u.value x∂areaProbability M
  have hr := actual_centeredPhysicalTest_repr hM u
  change (centeredPhysicalTest hM u).val=smoothPair hM (fun x=>u.value x-c) (u.smooth.sub contDiff_const) at hr
  rw [B_eq hM hr hr,thresholdForm,dirichletForm_self,surfaceInner_self]
  have hE : dirichletEnergy M (fun x=>u.value x-c)=dirichletEnergy M u.value := by
    unfold dirichletEnergy
    simp only [surfaceGradient_sub_const]
  rw [hE,center_mass_identity hM u,centeredIntrinsicDefect_areaProbability hM]
  change _ = area M*((dirichletEnergy M u.value-(n:ℝ)/2*surfaceMass M u.value)/area M+(n:ℝ)/2*c^2)
  field_simp [(area_pos hM).ne'] <;> ring

/-- Defect under one actual resolvent or residual, including the original
constant mode through exact centering. -/
theorem centeredPhysicalTest_step_contract (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (u : SmoothPhysicalTrace n) :
    B hM (centeredPhysicalTest hM (u.resolvent hM hn ht)) (centeredPhysicalTest hM (u.resolvent hM hn ht))≤
        B hM (centeredPhysicalTest hM u) (centeredPhysicalTest hM u) ∧
    B hM (centeredPhysicalTest hM (u.residual hM hn ht)) (centeredPhysicalTest hM (u.residual hM hn ht))≤
        B hM (centeredPhysicalTest hM u) (centeredPhysicalTest hM u) := by
  rw [centeredPhysicalTest_resolvent,centeredPhysicalTest_residual]
  exact B_contract hM hn ht _

theorem centeredPhysicalTest_scale_defect (hM : Hypersurface M)
    (a : ℝ) (u : SmoothPhysicalTrace n) :
    B hM (centeredPhysicalTest hM (u.scale a)) (centeredPhysicalTest hM (u.scale a))=
      a^2*B hM (centeredPhysicalTest hM u) (centeredPhysicalTest hM u) := by
  rw [centeredPhysicalTest_scale,map_smul]
  change a • B hM (a • centeredPhysicalTest hM u) (centeredPhysicalTest hM u)=_
  rw [map_smul]
  change a*(a*B hM (centeredPhysicalTest hM u) (centeredPhysicalTest hM u))=_
  ring

theorem centeredPhysicalTest_resolvent_iterate_contract (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (k : ℕ) (u : SmoothPhysicalTrace n) :
    let v := (SmoothPhysicalTrace.resolvent hM hn ht)^[k] u
    B hM (centeredPhysicalTest hM v) (centeredPhysicalTest hM v)≤
      B hM (centeredPhysicalTest hM u) (centeredPhysicalTest hM u) := by
  dsimp only
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ((centeredPhysicalTest_step_contract hM hn ht _).1).trans ih

theorem centeredPhysicalTest_residual_iterate_contract (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (k : ℕ) (u : SmoothPhysicalTrace n) :
    let v := (SmoothPhysicalTrace.residual hM hn ht)^[k] u
    B hM (centeredPhysicalTest hM v) (centeredPhysicalTest hM v)≤
      B hM (centeredPhysicalTest hM u) (centeredPhysicalTest hM u) := by
  dsimp only
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact ((centeredPhysicalTest_step_contract hM hn ht _).2).trans ih

/-- The actual full filtered quadratic defect of all five symbols is
bounded by the original centered defect, up to the fixed binomial factor. -/
theorem physicalFilter_defect_contract (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (p a b : ℕ) (u : SmoothPhysicalTrace n) :
    let v := physicalFilter hM hn ht p a b u
    B hM (centeredPhysicalTest hM v) (centeredPhysicalTest hM v) ≤
      ((4:ℝ)^p)^2*B hM (centeredPhysicalTest hM u) (centeredPhysicalTest hM u) := by
  dsimp only [physicalFilter]
  rw [centeredPhysicalTest_scale_defect]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (centeredPhysicalTest_resolvent_iterate_contract hM hn ht a _).trans
    (centeredPhysicalTest_residual_iterate_contract hM hn ht b u)

theorem physicalFilter_areaProbability_defect_contract (hM : Hypersurface M) (hn : 0<n)
    {t : ℝ} (ht : 0<t) (p a b : ℕ) (u : SmoothPhysicalTrace n) :
    centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2)
      (physicalFilter hM hn ht p a b u).value ≤
      ((4:ℝ)^p)^2*centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) u.value := by
  have hh := physicalFilter_defect_contract hM hn ht p a b u
  dsimp only at hh
  rw [centeredPhysicalTest_defect,centeredPhysicalTest_defect] at hh
  apply le_of_mul_le_mul_left ?_ (area_pos hM)
  convert hh using 1 <;> ring

end YauGap.Frequency
