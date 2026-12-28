module
public import YauGap.Rotation.ContactIntrinsicMeasurable
public import YauGap.Green.Pullback

/-! Lipschitz pullback cutoffs and almost-everywhere linearity of the
true intrinsic trace gradient, transported by the exact area formula. -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory YauGap Geometry Metric Matrix
open scoped Topology ContDiff BigOperators NNReal Matrix InnerProductSpace
namespace YauGap.Rotation
variable {n d:ℕ} {M:Set (E (n+2))} {O:Set (E n)} {X:E n→E (n+2)}

theorem locallyLipschitz_compact_global {f:E d→ℝ} (hf:LocallyLipschitz f) (hc:HasCompactSupport f) :
    ∃ K:ℝ≥0,LipschitzWith K f := by
  let S:=cthickening 1 (tsupport f)
  have hS:IsCompact S:=hc.isCompact.cthickening
  obtain ⟨A,hA⟩:=hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  obtain ⟨B,hB⟩:=hc.exists_bound_of_continuous hf.continuous
  let C:ℝ≥0:=⟨max 0 B,le_max_left _ _⟩
  have hC (x:E d):‖f x‖≤(C:ℝ):=(hB x).trans (le_max_right _ _)
  refine ⟨A+C,LipschitzWith.of_dist_le_mul fun x y=>?_⟩
  by_cases hx:x∈S
  · by_cases hy:y∈S
    · exact (hA.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (le_add_of_nonneg_right (show 0≤C by positivity) : A≤A+C) : (A:ℝ)≤(↑(A+C):ℝ)) dist_nonneg)
    · have hy0:f y=0:=notMem_support.mp fun h=>hy (mem_cthickening_of_dist_le y y 1 (tsupport f) (subset_tsupport _ h) (by simp))
      by_cases hxt:x∈tsupport f
      · have H:1<dist x y:=by
          by_contra! h
          exact hy (mem_cthickening_of_dist_le y x 1 (tsupport f) hxt (by rwa [dist_comm]))
        rw [hy0,dist_zero_right]
        exact (hC x).trans ((le_mul_of_one_le_right (by positivity : 0≤(C:ℝ)) H.le).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_add_of_nonneg_left (show 0≤A by positivity) : C≤A+C)) dist_nonneg))
      · have hx0:f x=0:=notMem_support.mp fun h=>hxt (subset_tsupport _ h)
        simp [hx0,hy0]
        <;> positivity
  · have hx0:f x=0:=notMem_support.mp fun h=>hx (mem_cthickening_of_dist_le x x 1 (tsupport f) (subset_tsupport _ h) (by simp))
    by_cases hyt:y∈tsupport f
    · have H:1<dist x y:=by
        by_contra! h
        exact hx (mem_cthickening_of_dist_le x y 1 (tsupport f) hyt h)
      rw [hx0,dist_zero_left]
      exact (hC y).trans ((le_mul_of_one_le_right (by positivity : 0≤(C:ℝ)) H.le).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_add_of_nonneg_left (show 0≤A by positivity) : C≤A+C)) dist_nonneg))
    · have hy0:f y=0:=notMem_support.mp fun h=>hyt (subset_tsupport _ h)
      simp [hx0,hy0]
      <;> positivity

theorem pullTest_lipschitz (hX:Patch M O X) {f:E (n+2)→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hc:HasCompactSupport (Green.pullTest O X f))
    (hs:tsupport (Green.pullTest O X f)⊆O) :
    ∃ C:ℝ≥0,LipschitzWith C (Green.pullTest O X f) := by
  apply locallyLipschitz_compact_global _ hc
  intro x
  by_cases hx:x∈tsupport (Green.pullTest O X f)
  · obtain ⟨A,t,ht,hA⟩:=((hX.2.1.contDiffAt (hX.1.mem_nhds (hs hx))).of_le
      (show (1:ℕ∞ω)≤∞ by simp)).exists_lipschitzOnWith
    refine ⟨K*A,t∩O,inter_mem ht (hX.1.mem_nhds (hs hx)),?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    have he₁:Green.pullTest O X f a=f (X a):=indicator_of_mem ha.2 _
    have he₂:Green.pullTest O X f b=f (X b):=indicator_of_mem hb.2 _
    rw [he₁,he₂]
    exact (hf.dist_le_mul _ _).trans ((mul_le_mul_of_nonneg_left (hA.dist_le_mul a ha.1 b hb.1) (by positivity :0≤(K:ℝ))).trans_eq (by push_cast;ring))
  · let t:=(tsupport (Green.pullTest O X f))ᶜ
    refine ⟨0,t,(isClosed_tsupport _).isOpen_compl.mem_nhds hx,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    have h₁:Green.pullTest O X f a=0:=notMem_support.mp fun h=>ha (subset_tsupport _ h)
    have h₂:Green.pullTest O X f b=0:=notMem_support.mp fun h=>hb (subset_tsupport _ h)
    simp [h₁,h₂]

theorem chartTrace_ae_diff (hX:Patch M O X) {f:E (n+2)→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) : ∀ᵐ x ∂(volume.restrict O),DifferentiableAt ℝ (f∘X) x := by
  have hR (a:O):∃ r>0,closedBall a.1 r⊆O:=Metric.nhds_basis_closedBall.mem_iff.mp (hX.1.mem_nhds a.2)
  choose r hr hB using hR
  let W (a:O):Set (E n):=ball a.1 (r a)
  have hCover:(⋃ a:O,W a)=O:=by
    apply Subset.antisymm
    · exact iUnion_subset fun a=>ball_subset_closedBall.trans (hB a)
    · exact fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩
  obtain ⟨T,hT,hEq⟩:=TopologicalSpace.isOpen_iUnion_countable W (fun _=>isOpen_ball)
  have hAE (a:O):∀ᵐ x ∂(volume.restrict (W a)),DifferentiableAt ℝ (f∘X) x:=by
    obtain ⟨C,hC⟩:=(hX.2.1.mono (hB a)).exists_lipschitzOnWith
      (by simp) (convex_closedBall _ _) (isCompact_closedBall _ _)
    have h:=hf.comp_lipschitzOnWith (hC.mono (show W a⊆closedBall a.1 (r a) from ball_subset_closedBall))
    filter_upwards [h.ae_differentiableWithinAt (μ:=volume) isOpen_ball.measurableSet,
      ae_restrict_mem (μ:=volume) (show MeasurableSet (W a) from isOpen_ball.measurableSet)] with x hx hxW
    exact hx.differentiableAt (isOpen_ball.mem_nhds hxW)
  rw [←hCover,←hEq,ae_restrict_biUnion_iff W hT]
  exact fun a _=>hAE a

theorem intrinsicTraceGradient_add_ae (hM:Hypersurface M)
    {f g:E (n+2)→ℝ} {Kf Kg:ℝ≥0} (hf:LipschitzWith Kf f) (hg:LipschitzWith Kg g) :
    intrinsicTraceGradient M (fun x=>f x+g x)=ᵐ[surfaceMeasure M]
      fun x=>intrinsicTraceGradient M f x+intrinsicTraceGradient M g x := by
  let P (x:E (n+2)):Prop:=intrinsicTraceGradient M (fun x=>f x+g x) x=
      intrinsicTraceGradient M f x+intrinsicTraceGradient M g x
  have hp:MeasurableSet {x|P x}:=measurableSet_eq_fun
      (intrinsicTraceGradient_measurable hM _) ((intrinsicTraceGradient_measurable hM f).add (intrinsicTraceGradient_measurable hM g))
  have hLoc (O:Set (E n)) (X:E n→E (n+2)) (hX:Patch M O X):
      ∀ᵐ x ∂((surfaceMeasure M).restrict (X '' O)),P x:=by
    rw [Area.surfaceMeasure_chart hX hX.1.measurableSet (Subset.rfl:O⊆O)]
    apply (ae_map_iff (Area.aemeasurable_chart (Area.regular_of_patch hX) hX.1.measurableSet (Subset.rfl:O⊆O)) hp).2
    apply (Area.chartMeasure_ac X O).ae_le
    filter_upwards [chartTrace_ae_diff hX hf,chartTrace_ae_diff hX hg,ae_restrict_mem (μ:=volume) hX.1.measurableSet]
      with x hx hy hxO
    unfold P
    rw [intrinsicTraceGradient_eq_chart hX hxO,intrinsicTraceGradient_eq_chart hX hxO,intrinsicTraceGradient_eq_chart hX hxO]
    have heq:(fun y=>f y+g y)∘X=(f∘X)+(g∘X):=rfl
    rw [heq]
    unfold chartGradAlong chartGradCoeffs
    rw [fderiv_add hx hy]
    have hD (i:Fin n):(fderiv ℝ (f∘X) x+fderiv ℝ (g∘X) x) (coordinateVector i)=
        fderiv ℝ (f∘X) x (coordinateVector i)+fderiv ℝ (g∘X) x (coordinateVector i):=rfl
    simp only [hD,Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib,add_smul,map_add]
  have hchart (x:M):∃ O X V,Patch M O X ∧ IsOpen V ∧ x.1∈V ∧ X '' O=M∩V:=by
    obtain ⟨O,X,hX,hx⟩:=hM.2.2.2.1 x.1 x.2
    obtain ⟨V,hV,he⟩:=hX.2.2.2.2
    rw [he] at hx
    exact ⟨O,X,V,hX,hV,hx.2,he⟩
  choose O X V hX hV hPt hImg using hchart
  obtain ⟨I,hI⟩:=hM.1.elim_finite_subcover V hV (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,hPt _⟩)
  have hCover:(⋃ i∈I,X i '' O i)=M:=by
    apply Subset.antisymm
    · intro x hx
      simp only [mem_iUnion] at hx
      obtain ⟨i,hi,hx⟩:=hx
      rw [hImg i] at hx
      exact hx.1
    · intro x hx
      have H:=hI hx
      simp only [mem_iUnion] at H
      obtain ⟨i,hi,hv⟩:=H
      exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,(hImg i).symm ▸ ⟨hx,hv⟩⟩⟩
  have hAE:∀ᵐ x ∂((surfaceMeasure M).restrict M),P x:=by
    have H:∀ᵐ x ∂((surfaceMeasure M).restrict (⋃ i∈I,X i '' O i)),P x:=
      (ae_restrict_biUnion_finset_iff _ I P).mpr fun i _=>hLoc _ _ (hX i)
    rwa [hCover] at H
  have heq:(surfaceMeasure M).restrict M=surfaceMeasure M:=by
    unfold surfaceMeasure
    rw [Measure.restrict_restrict_of_subset (Subset.rfl:M⊆M)]
  rwa [heq] at hAE

end YauGap.Rotation
