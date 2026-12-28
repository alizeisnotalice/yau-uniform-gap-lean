module

public import YauGap.Hodge.FilteredGraph

@[expose] public noncomputable section

open scoped InnerProductSpace Topology ContDiff
open Filter Function Set
open YauGap.Resolvent YauGap.Normal

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (E (n+2))}

/-- The intrinsic graph norm splits contractively for the two positive normal
resolvent factors. This extends the exact smooth normal calculus by closure. -/
theorem graph_filtered_norm_split (hM : Hypersurface M) {s : ℝ} (hs : 0<s)
    {T U D : graphClosure hM} (hSplit : U+D=T)
    (hU : U.val.fst=fullP hM s T.val.fst) (hD : D.val.fst=fullR hM s T.val.fst)
    (hcross : 0≤graphThreshold M U.val D.val) :
    ‖U‖^2+‖D‖^2≤‖T‖^2 := by
  have hScalar := full_cross hM hs T.val.fst
  rw [← hU,← hD] at hScalar
  have hG : 0≤⟪U,D⟫_ℝ := by
    change 0≤⟪U.val,D.val⟫_ℝ
    rw [WithLp.prod_inner_apply]
    change 0 ≤ ⟪U.val.fst,D.val.fst⟫_ℝ+⟪U.val.snd,D.val.snd⟫_ℝ
    unfold graphThreshold at hcross
    nlinarith only [hcross,hScalar,mul_nonneg (show 0≤(n:ℝ)/2 by positivity) hScalar]
  rw [← hSplit,norm_add_sq_real]
  linarith

/-- The first actual normal factor on the closed intrinsic graph. -/
def graphPValue (hM : Hypersurface M) (hn : 0<n) {s : ℝ} (hs : 0<s)
    (T : graphClosure hM) : graphClosure hM :=
  (exists_graph_filtered hM hn hs T).choose

theorem graphPValue_spec (hM : Hypersurface M) (hn : 0<n) {s : ℝ} (hs : 0<s)
    (T : graphClosure hM) :
    (graphPValue hM hn hs T).val.fst=fullP hM s T.val.fst :=
  (exists_graph_filtered hM hn hs T).choose_spec.choose_spec.2.1

def graphPLinear (hM : Hypersurface M) (hn : 0<n) {s : ℝ} (hs : 0<s) :
    graphClosure hM →ₗ[ℝ] graphClosure hM where
  toFun := graphPValue hM hn hs
  map_add' x y := by
    apply injective_Jambient hM
    change (graphPValue hM hn hs (x+y)).val.fst=
      (graphPValue hM hn hs x).val.fst+(graphPValue hM hn hs y).val.fst
    rw [graphPValue_spec,graphPValue_spec,graphPValue_spec]
    exact map_add _ _ _
  map_smul' a x := by
    apply injective_Jambient hM
    change (graphPValue hM hn hs (a • x)).val.fst=a • (graphPValue hM hn hs x).val.fst
    rw [graphPValue_spec,graphPValue_spec]
    exact map_smul _ _ _

theorem graphPValue_contract (hM : Hypersurface M) (hn : 0<n) {s : ℝ} (hs : 0<s)
    (T : graphClosure hM) : ‖graphPValue hM hn hs T‖≤‖T‖ := by
  obtain ⟨D,hS,hU,hD,hDc,hDD,hUD⟩ := (exists_graph_filtered hM hn hs T).choose_spec
  have h := graph_filtered_norm_split hM hs hS hU hD hUD
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (le_add_of_nonneg_right (sq_nonneg ‖D‖)).trans h

def graphFullP (hM : Hypersurface M) (hn : 0<n) {s : ℝ} (hs : 0<s) :
    graphClosure hM →L[ℝ] graphClosure hM :=
  (graphPLinear hM hn hs).mkContinuous 1 (fun x => by
    change ‖graphPValue hM hn hs x‖≤1*‖x‖
    rw [one_mul]
    exact graphPValue_contract hM hn hs x)

def graphFullR (hM : Hypersurface M) (hn : 0<n) {s : ℝ} (hs : 0<s) :
    graphClosure hM →L[ℝ] graphClosure hM :=
  ContinuousLinearMap.id ℝ _ - graphFullP hM hn hs

theorem graphFullP_spec (hM : Hypersurface M) (hn : 0<n) {s : ℝ} (hs : 0<s)
    (T : graphClosure hM) :
    (graphFullP hM hn hs T).val.fst=fullP hM s T.val.fst :=
  graphPValue_spec hM hn hs T

theorem graphFullR_spec (hM : Hypersurface M) (hn : 0<n) {s : ℝ} (hs : 0<s)
    (T : graphClosure hM) :
    (graphFullR hM hn hs T).val.fst=fullR hM s T.val.fst := by
  change T.val.fst-(graphFullP hM hn hs T).val.fst=_
  rw [graphFullP_spec]
  exact sub_eq_iff_eq_add.mpr ((full_split hM s T.val.fst).symm.trans (add_comm _ _))

theorem graphFullR_centered_cross (hM : Hypersurface M) (hn : 0<n) {s : ℝ} (hs : 0<s)
    (T : graphClosure hM) :
    (graphFullR hM hn hs T).val.fst ∈ centered hM ∧
    0≤graphThreshold M (graphFullR hM hn hs T).val (graphFullR hM hn hs T).val ∧
    0≤graphThreshold M (graphFullP hM hn hs T).val (graphFullR hM hn hs T).val := by
  obtain ⟨U,D,hS,hU,hD,hDc,hDD,hUD⟩ := exists_graph_filtered hM hn hs T
  have hU' : graphFullP hM hn hs T=U := injective_Jambient hM ((graphFullP_spec hM hn hs T).trans hU.symm)
  have hD' : graphFullR hM hn hs T=D := injective_Jambient hM ((graphFullR_spec hM hn hs T).trans hD.symm)
  rw [hU',hD']
  exact ⟨hDc,hDD,hUD⟩

end YauGap.Hodge
