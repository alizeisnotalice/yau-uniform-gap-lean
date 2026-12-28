module
public import YauGap.Rotation.ContactGlobalWeak
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Global Caccioppoli inequality for the genuine weighted logarithmic
distance, on the rotated hypersurface equipped with its actual area.
The gradient is intrinsic, including at points where the ambient
distance is not differentiable. -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory YauGap Geometry Metric Matrix
open scoped Topology ContDiff BigOperators NNReal Matrix InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ} {M M':Set (E (n+2))} {v:E (n+2)→ℝ} {L:ℝ}
 {O:Set (E n)} {X:E n→E (n+2)} {R:Set (E (n+2))}

theorem surface_ae_chart (hM:Hypersurface M) {P:E (n+2)→Prop}
    (hP:MeasurableSet {x|P x})
    (hLocal:∀ O X,Patch M O X→∀ᵐ a ∂(volume.restrict O),P (X a)) :
    ∀ᵐ x ∂surfaceMeasure M,P x := by
  classical
  have hLoc (O:Set (E n)) (X:E n→E (n+2)) (hX:Patch M O X):
      ∀ᵐ x ∂((surfaceMeasure M).restrict (X '' O)),P x:=by
    rw [Area.surfaceMeasure_chart hX hX.1.measurableSet (Subset.rfl:O⊆O)]
    apply (ae_map_iff (Area.aemeasurable_chart (Area.regular_of_patch hX) hX.1.measurableSet (Subset.rfl:O⊆O)) hP).2
    exact (Area.chartMeasure_ac X O).ae_le (hLocal O X hX)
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

theorem intrinsicTraceGradient_square_ae (hM:Hypersurface M) {η:E (n+2)→ℝ} {K:ℝ≥0}
    (hη:LipschitzWith K η) :
    intrinsicTraceGradient M (fun x=>η x^2)=ᵐ[surfaceMeasure M]
      fun x=>(2*η x)•intrinsicTraceGradient M η x := by
  apply surface_ae_chart hM
  · exact measurableSet_eq_fun (intrinsicTraceGradient_measurable hM _)
      ((measurable_const.mul hη.continuous.measurable).smul (intrinsicTraceGradient_measurable hM _))
  · intro O X hX
    filter_upwards [chartTrace_ae_diff hX hη,ae_restrict_mem (μ:=volume) hX.1.measurableSet] with a ha haO
    rw [intrinsicTraceGradient_eq_chart hX haO,intrinsicTraceGradient_eq_chart hX haO]
    have he:(fun x=>η x^2)∘X=(η∘X)*(η∘X):=by funext x;simp [pow_two]
    have hD:fderiv ℝ ((η∘X)*(η∘X)) a=(2*η (X a))•fderiv ℝ (η∘X) a:=by
      rw [fderiv_mul ha ha]
      ext w
      simp [smul_eq_mul]
      ring
    rw [he]
    unfold chartGradAlong chartGradCoeffs
    rw [hD]
    have h (i:Fin n):((metric X a)⁻¹ *ᵥ fun j=>((2*η (X a))•fderiv ℝ (η∘X) a) (coordinateVector j)) i=
        (2*η (X a))*((metric X a)⁻¹ *ᵥ fun j=>fderiv ℝ (η∘X) a (coordinateVector j)) i:=by
      unfold Matrix.mulVec dotProduct
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hclm:((2*η (X a))•fderiv ℝ (η∘X) a) (coordinateVector j)=
          (2*η (X a))*fderiv ℝ (η∘X) a (coordinateVector j):=rfl
      change (metric X a)⁻¹ i j * ((2*η (X a))•fderiv ℝ (η∘X) a) (coordinateVector j)=
        (2*η (X a))*((metric X a)⁻¹ i j*fderiv ℝ (η∘X) a (coordinateVector j))
      rw [hclm]
      ring
    simp_rw [h,←smul_smul,←Finset.smul_sum,map_smul]

theorem chartTrace_derivative_norm_le (hX:Patch M O X) {a:E n} (ha:a∈O)
    {η:E (n+2)→ℝ} {K:ℝ≥0} (hη:LipschitzWith K η) (hd:DifferentiableAt ℝ (η∘X) a) (w:E n):
    ‖fderiv ℝ (η∘X) a w‖≤(K:ℝ)*‖fderiv ℝ X a w‖ := by
  let γ (t:ℝ):E n:=a+t•w
  have hγ:HasDerivAt γ w 0:=by
    simpa [γ] using (((hasDerivAt_id (0:ℝ)).smul_const w).const_add a)
  have hγ0:γ 0=a:=by simp [γ]
  have hA:HasDerivAt (fun t=>η (X (γ t))) (fderiv ℝ (η∘X) a w) 0:=by
    have H:HasFDerivAt (η∘X) (fderiv ℝ (η∘X) a) (γ 0):=by rw [hγ0];exact hd.hasFDerivAt
    exact H.comp_hasDerivAt (0:ℝ) hγ
  have hB:HasDerivAt (fun t=>X (γ t)) (fderiv ℝ X a w) 0:=by
    have H:HasFDerivAt X (fderiv ℝ X a) (γ 0):=by
      rw [hγ0]
      exact ((hX.2.1.contDiffAt (hX.1.mem_nhds ha)).differentiableAt (by simp)).hasFDerivAt
    exact H.comp_hasDerivAt (0:ℝ) hγ
  have hlimA:=hA.tendsto_slope_zero_right.norm
  have hlimB:= (tendsto_const_nhds (x:=(K:ℝ))).mul hB.tendsto_slope_zero_right.norm
  apply le_of_tendsto_of_tendsto hlimA hlimB
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  simp only [zero_add,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (show 0<t from ht)]
  rw [←mul_assoc,mul_comm (K:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hη.norm_sub_le _ _) (inv_nonneg.mpr (show 0≤t from ht.le))

theorem intrinsicTraceGradient_lipschitz_bound (hM:Hypersurface M) {η:E (n+2)→ℝ} {K:ℝ≥0}
    (hη:LipschitzWith K η) (x:E (n+2)) :
    ‖intrinsicTraceGradient M η x‖≤(K:ℝ) := by
  by_cases hx:x∈M
  · obtain ⟨O,X,hX,a,ha,rfl⟩:=hM.2.2.2.1 x hx
    rw [intrinsicTraceGradient_eq_chart hX ha]
    by_cases hd:DifferentiableAt ℝ (η∘X) a
    · let w:=chartGradCoeffs X (η∘X) a
      let p:=chartGradAlong X (η∘X) a
      have hP:p=fderiv ℝ X a w:=rfl
      have H:=chartTrace_derivative_norm_le hX ha hη hd w
      have he: fderiv ℝ (η∘X) a w=‖p‖^2:=by
        rw [←chartGradAlong_inner_tangent hX ha (η∘X) w,←hP,real_inner_self_eq_norm_sq]
      rw [he,Real.norm_of_nonneg (sq_nonneg _),←hP] at H
      change ‖p‖≤(K:ℝ)
      by_contra! h
      have H':0<‖p‖*(‖p‖-(K:ℝ)):=mul_pos ((show 0≤(K:ℝ) by positivity).trans_lt h) (sub_pos.mpr h)
      nlinarith only [H,H']
    · simp [chartGradAlong,chartGradCoeffs,fderiv_zero_of_not_differentiableAt hd,Matrix.mulVec,dotProduct]
  · simp [intrinsicTraceGradient_zero_off hx]

theorem contactGlobalCaccioppoli (hM:Hypersurface M) (hM':Hypersurface M') (hn:0<n)
    (hv:ContinuousOn v M) (hBounds:∀ y∈M,0≤v y∧v y≤1)
    (hne:(Contacts.competitors M v).Nonempty) {C₃:ℝ} (hL:0<L) (hC:0≤C₃)
    (hSmooth:∀ (V:Set (E n)) (Y:E n→E (n+2)),Patch M V Y→
      ∀ b∈V,0<v (Y b)→ContDiffAt ℝ ∞ (v∘Y) b)
    (hLap:∀ (V:Set (E n)) (Y:E n→E (n+2)),Patch M V Y→
      ∀ b∈V,0<v (Y b)→ -C₃≤localLaplacian Y (v∘Y) b)
    (hR:IsOpen R)
    (hD:∀ a∈M'∩R,0<Contacts.distance M v L a)
    (hContacts:∀ x∈M'∩R,∃ y∈M,1/4<v y ∧
          Contacts.distance M v L x=Contacts.cost v L x y ∧ dist x y≤1)
    {η:E (n+2)→ℝ} {Kη:ℝ≥0} (hη:LipschitzWith Kη η) (hc:HasCompactSupport η)
    (hSR:M'∩tsupport η⊆R) :
    let U:=weightedLogDistance M v L
    let c:=Contacts.contactCoercivity n L
    (∫ x,η x^2*‖intrinsicTraceGradient M' U x‖^2∂surfaceMeasure M')≤
      (2*(1+2*L*C₃)/c)*(∫ x,η x^2∂surfaceMeasure M')+
      (4/c^2)*(∫ x,‖intrinsicTraceGradient M' η x‖^2∂surfaceMeasure M') := by
  let U:=weightedLogDistance M v L
  let c:=Contacts.contactCoercivity n L
  let C:=1+2*L*C₃
  let μ:=surfaceMeasure M'
  let ψ (x:E (n+2)):ℝ:=η x^2
  have hcp:0<c:=Contacts.contactCoercivity_pos (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn.ne')) hL
  obtain ⟨Kψ,hψ⟩:=lipschitz_square_compact hη hc
  have hψS:tsupport ψ⊆tsupport η:=closure_mono (fun x hx=>mem_support.mpr (fun h=>hx (by simp [ψ,h])))
  have hψc:HasCompactSupport ψ:=hc.isCompact.of_isClosed_subset (isClosed_tsupport _) hψS
  obtain ⟨hF,hRHS,H⟩:=contactGlobalWeak hM hM' hn hv hBounds hne hL hC hSmooth hLap hR hD hContacts
    hψ hψc (fun x hx=>hSR ⟨hx.1,hψS hx.2⟩) (fun x=>sq_nonneg (η x))
  let E₀ (x:E (n+2)):ℝ:=ψ x*‖intrinsicTraceGradient M' U x‖^2
  let V₀ (x:E (n+2)):ℝ:=‖intrinsicTraceGradient M' η x‖^2
  letI : IsFiniteMeasure μ:=surfaceMeasure_finite hM'.1 hM'.2.2.2.1
  have hT:Integrable ψ μ:=hψ.continuous.integrable_of_hasCompactSupport hψc
  have heR:contactSurfaceRHS M' U ψ L C₃=fun x=>C*ψ x-c*E₀ x:=by
    funext x
    unfold contactSurfaceRHS C c E₀
    ring
  rw [heR] at hRHS H
  have hEi:Integrable E₀ μ:=by
    have he:E₀=fun x=>c⁻¹*(C*ψ x-(C*ψ x-c*E₀ x)):=by
      funext x
      field_simp [hcp.ne']
      <;> ring
    rw [he]
    exact ((hT.const_mul C).sub hRHS).const_mul _
  have hVm:Measurable V₀:=(intrinsicTraceGradient_measurable hM' η).norm.pow_const 2
  have hVi:Integrable V₀ μ:=by
    apply (integrable_const ((Kη:ℝ)^2)).mono' hVm.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (intrinsicTraceGradient_lipschitz_bound hM' hη x) _
  have hY:∀ᵐ x ∂μ,contactSurfaceFlux M' U ψ x≤c/2*E₀ x+2/c*V₀ x:=by
    filter_upwards [intrinsicTraceGradient_square_ae hM' hη] with x hx
    unfold contactSurfaceFlux
    change intrinsicTraceGradient M' ψ x=(2*η x)•intrinsicTraceGradient M' η x at hx
    rw [hx,real_inner_smul_right]
    let a:=intrinsicTraceGradient M' U x
    let b:=intrinsicTraceGradient M' η x
    have Hsq:0≤‖(c*η x/2)•a-b‖^2:=sq_nonneg _
    rw [←real_inner_self_eq_norm_sq] at Hsq
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm b a,real_inner_self_eq_norm_sq] at Hsq
    rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,←real_inner_comm b a] at Hsq
    have Hmul:=mul_nonneg (show 0≤2/c by positivity) Hsq
    change 2*η x*⟪a,b⟫_ℝ≤c/2*(η x^2*‖a‖^2)+2/c*‖b‖^2
    have he:2/c*((c*η x/2*(c*η x/2*‖a‖^2)-c*η x/2*⟪a,b⟫_ℝ)-(c*η x/2*⟪a,b⟫_ℝ-‖b‖^2))=
        c/2*(η x^2*‖a‖^2)+2/c*‖b‖^2-2*η x*⟪a,b⟫_ℝ:=by
      field_simp [hcp.ne']
      <;> ring
    nlinarith only [Hmul,he]
  have hYI:=integral_mono_ae hF ((hEi.const_mul (c/2)).add (hVi.const_mul (2/c))) hY
  change (∫ x,contactSurfaceFlux M' U ψ x∂μ)≤∫ x,c/2*E₀ x+2/c*V₀ x∂μ at hYI
  rw [integral_add (hEi.const_mul _) (hVi.const_mul _),integral_const_mul,integral_const_mul] at hYI
  rw [integral_sub (hT.const_mul _) (hEi.const_mul _),integral_const_mul,integral_const_mul] at H
  have hAbs:c/2*(∫ x,E₀ x∂μ)≤C*(∫ x,ψ x∂μ)+2/c*(∫ x,V₀ x∂μ):=by linarith only [H,hYI]
  change (∫ x,E₀ x∂μ)≤(2*C/c)*(∫ x,ψ x∂μ)+(4/c^2)*(∫ x,V₀ x∂μ)
  apply (mul_le_mul_iff_left₀ (show 0<c/2 by positivity)).mp
  calc
    _≤C*(∫ x,ψ x∂μ)+2/c*(∫ x,V₀ x∂μ):=by simpa only [mul_comm] using hAbs
    _=((2*C/c)*(∫ x,ψ x∂μ)+(4/c^2)*(∫ x,V₀ x∂μ))*(c/2):=by
      field_simp [hcp.ne']
      <;> ring

end YauGap.Rotation
