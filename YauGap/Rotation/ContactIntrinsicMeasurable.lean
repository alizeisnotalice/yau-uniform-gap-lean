module
public import YauGap.Rotation.ContactIntrinsicGradient
public import YauGap.Area.Integral

/-! The intrinsic trace derivative is an actual measurable ambient
vector field, with no measurable choice of chart required: coordinate
invariance transports Borel chart derivatives across a finite cover. -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory YauGap Geometry Metric Matrix
open scoped Topology ContDiff BigOperators NNReal Matrix InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ} {M:Set (E (n+2))} {O:Set (E n)} {X:E n→E (n+2)}

theorem chartGradAlong_measurable_subtype (hX:Patch M O X) (p:E n→ℝ) :
    Measurable (fun x:O=>chartGradAlong X p x.1) := by
  have hA (i j:Fin n):Measurable (fun x:O=>(metric X x.1)⁻¹ i j):=by
    apply Continuous.measurable
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (Green.smooth_inverse_metric_entry hX x.2 i j).continuousAt.comp continuous_subtypeVal.continuousAt
  have hD (j:Fin n):Measurable (fun x:O=>coordD p x.1 j):=
    (ContinuousLinearMap.apply ℝ ℝ (coordinateVector j)).continuous.measurable.comp
      ((measurable_fderiv ℝ p).comp measurable_subtype_coe)
  have hC:Measurable (fun x:O=>chartGradCoeffs X p x.1):=by
    unfold chartGradCoeffs
    apply Finset.measurable_sum
    intro i _
    apply Measurable.fun_smul _ measurable_const
    unfold Matrix.mulVec dotProduct
    apply Finset.measurable_sum
    intro j _
    exact (hA i j).mul (hD j)
  unfold chartGradAlong
  have hL:Measurable (fun x:O=>fderiv ℝ X x.1):=(measurable_fderiv ℝ X).comp measurable_subtypeVal
  have hEval:Continuous (fun z:(E n→L[ℝ] E (n+2))×E n=>z.1 z.2):=continuous_fst.clm_apply continuous_snd
  exact hEval.measurable.comp (hL.prodMk hC)

theorem intrinsicTraceGradient_zero_off {f:E (n+2)→ℝ} {x:E (n+2)} (hx:x∉M) :
    intrinsicTraceGradient M f x=0 := by
  classical
  unfold intrinsicTraceGradient
  apply dif_neg
  rintro ⟨p,O,X,a,hX,ha,he,_⟩
  exact hx (he ▸ (Area.patch_image_subset hX (Subset.rfl:O⊆O) ⟨a,ha,rfl⟩))

theorem intrinsicTraceGradient_measurable_chart_set (hM:IsCompact M) (hX:Patch M O X)
    (f:E (n+2)→ℝ) {B:Set (E (n+2))} (hB:MeasurableSet B) :
    MeasurableSet ((intrinsicTraceGradient M f) ⁻¹' B ∩ X '' O) := by
  have hrange:range (O.domRestrict X)=X '' O:=by
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a.1,a.2,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,ha⟩,rfl⟩
  have hRangeM:MeasurableSet (range (O.domRestrict X)):=by
    obtain ⟨V,hV,he⟩:=hX.2.2.2.2
    rw [hrange,he]
    exact hM.measurableSet.inter hV.measurableSet
  have hEmb:=hX.2.2.2.1.measurableEmbedding hRangeM
  have hMchart:MeasurableSet ((fun a:O=>chartGradAlong X (f∘X) a.1) ⁻¹' B):=
    hB.preimage (chartGradAlong_measurable_subtype hX _)
  have heq:(intrinsicTraceGradient M f) ⁻¹' B ∩ X '' O=
      (O.domRestrict X) '' ((fun a:O=>chartGradAlong X (f∘X) a.1) ⁻¹' B) := by
    ext x
    constructor
    · rintro ⟨hx,a,ha,rfl⟩
      refine ⟨⟨a,ha⟩,?_,rfl⟩
      change chartGradAlong X (f∘X) a∈B
      rw [←intrinsicTraceGradient_eq_chart hX ha]
      exact hx
    · rintro ⟨a,ha,rfl⟩
      refine ⟨?_,a.1,a.2,rfl⟩
      change intrinsicTraceGradient M f (X a.1)∈B
      rw [intrinsicTraceGradient_eq_chart hX a.2]
      exact ha
  rw [heq]
  exact hEmb.measurableSet_image.mpr hMchart

theorem intrinsicTraceGradient_measurable (hM:Hypersurface M) (f:E (n+2)→ℝ) :
    Measurable (intrinsicTraceGradient M f) := by
  classical
  have hchart (x:M):∃ O X V,Patch M O X ∧ IsOpen V ∧ x.1∈V ∧ X '' O=M∩V:=by
    obtain ⟨O,X,hX,hx⟩:=hM.2.2.2.1 x.1 x.2
    obtain ⟨V,hV,he⟩:=hX.2.2.2.2
    rw [he] at hx
    exact ⟨O,X,V,hX,hV,hx.2,he⟩
  choose O X V hX hV hPt hImg using hchart
  obtain ⟨I,hI⟩:=hM.1.elim_finite_subcover V hV
    (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,hPt _⟩)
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
  intro B hB
  have hP:MeasurableSet ((intrinsicTraceGradient M f) ⁻¹' B ∩ M):=by
    have he:(⋃ i∈I,(intrinsicTraceGradient M f) ⁻¹' B ∩ X i '' O i)=
          (intrinsicTraceGradient M f) ⁻¹' B ∩ M:=by
      calc
        _=(intrinsicTraceGradient M f) ⁻¹' B ∩ (⋃ i∈I,X i '' O i):=by simp [inter_iUnion]
        _=_:=congrArg (fun S=>(intrinsicTraceGradient M f) ⁻¹' B ∩ S) hCover
    rw [←he]
    exact MeasurableSet.biUnion I.finite_toSet.countable
      (fun i _=>intrinsicTraceGradient_measurable_chart_set hM.1 (hX i) f hB)
  have ho:MeasurableSet ((intrinsicTraceGradient M f) ⁻¹' B ∩ Mᶜ):=by
    by_cases h:0∈B
    · have heq:(intrinsicTraceGradient M f) ⁻¹' B ∩ Mᶜ=Mᶜ:=by
        ext x
        constructor
        · exact And.right
        · intro hx
          exact ⟨by change intrinsicTraceGradient M f x∈B;rw [intrinsicTraceGradient_zero_off hx];exact h,hx⟩
      rw [heq]
      exact hM.1.measurableSet.compl
    · have heq:(intrinsicTraceGradient M f) ⁻¹' B ∩ Mᶜ=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx,hxm⟩
        change intrinsicTraceGradient M f x∈B at hx
        rw [intrinsicTraceGradient_zero_off hxm] at hx
        exact h hx
      rw [heq]
      exact MeasurableSet.empty
  have he:(intrinsicTraceGradient M f) ⁻¹' B ∩ M ∪ ((intrinsicTraceGradient M f) ⁻¹' B ∩ Mᶜ)=
      (intrinsicTraceGradient M f) ⁻¹' B:=by rw [←inter_union_distrib_left,union_compl_self,inter_univ]
  rw [←he]
  exact hP.union ho

end YauGap.Rotation
