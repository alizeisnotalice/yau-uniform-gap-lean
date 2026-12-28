module

public import YauGap.Normalization.ScalarSard
public import YauGap.Geometry.ReillyFaceGeometry
public import YauGap.RayleighChartMeasure

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter Function Topology
open scoped ContDiff ENNReal NNReal InnerProductSpace
open YauGap.Geometry

namespace YauGap.Normalization

set_option maxHeartbeats 4000000

/-- Every regular threshold on the actual hypersurface has a genuine
smooth patch in which the scalar sublevel is exactly the positive
coordinate half-space. The chart center is zero, so its last coordinate
vanishes exactly. -/
theorem exists_regular_sublevel_patch {k : ℕ} {M : Set (E ((k+1)+2))}
    (hM : Hypersurface M) {f : E ((k+1)+2)→ℝ} (hf : ContDiff ℝ ∞ f)
    {x : E ((k+1)+2)} (hx : x∈M) {t : ℝ} (ht : f x=t)
    (hreg : surfaceGradient M f x≠0) :
    ∃ (U : Set (E (k+1))) (X : E (k+1)→E ((k+1)+2)) (z : E (k+1)),
      Patch M U X ∧ z∈U ∧ X z=x ∧ z (Fin.last k)=0 ∧
      ∀ y∈U, f (X y)<t ↔ 0<y (Fin.last k) := by
  classical
  obtain ⟨U,X,hPatch,a,ha,rfl⟩ := hM.2.2.2.1 x hx
  let g : E (k+1)→ℝ := fun y => t-f (X y)
  have hgOn : ContDiffOn ℝ ∞ g U := contDiffOn_const.sub (hf.comp_contDiffOn hPatch.2.1)
  have hg := hgOn.contDiffAt (hPatch.1.mem_nhds ha)
  have hg0 : g a=0 := sub_eq_zero.mpr ht.symm
  have hgn : fderiv ℝ g a≠0 := by
    intro h
    have h' : fderiv ℝ (f∘X) a=0 := by
      have he : fderiv ℝ g a= -fderiv ℝ (f∘X) a := fderiv_const_sub t
      rw [h] at he
      simpa using (neg_eq_zero.mp he.symm)
    have hm : surfaceGradient M f (X a)∈LinearMap.range (fderiv ℝ X a).toLinearMap := by
      rw [surfaceGradient,surfaceTangent_eq_chart hPatch ha,tangent]
      exact Submodule.starProjection_apply_mem _ _
    obtain ⟨v,hv⟩ := hm
    have he := inner_surfaceGradient_chartDiff hPatch ha (hf.differentiable (by simp) _) v
    change fderiv ℝ X a v=surfaceGradient M f (X a) at hv
    rw [hv,h',real_inner_self_eq_norm_sq] at he
    simp at he
    exact hreg he
  let L := fderiv ℝ g a
  have hL : L.toLinearMap≠0 := by
    intro h
    apply hgn
    ext v
    exact DFunLike.congr_fun h v
  have hsurj : L.range=⊤ := Module.Dual.range_eq_top_of_ne_zero hL
  have hdim : Module.finrank ℝ L.ker=k := by
    have hh := Module.Dual.finrank_ker_add_one_of_ne_zero hL
    change Module.finrank ℝ L.ker+1=Module.finrank ℝ (E (k+1)) at hh
    simp at hh
    omega
  let B : E k ≃L[ℝ] L.ker := (LinearEquiv.ofFinrankEq (R:=ℝ) (E k) L.ker (show Module.finrank ℝ (E k)=Module.finrank ℝ L.ker by simp [hdim])).toContinuousLinearEquiv
  let A : E (k+1) ≃L[ℝ] (ℝ×L.ker) :=
    (coordinateFaceSplit (Fin.last k)).trans
      ((B.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)).trans (ContinuousLinearEquiv.prodComm ℝ L.ker ℝ))
  have hA (y : E (k+1)) : (A y).1=y (Fin.last k) :=
    coordinateFaceSplit_apply_snd (Fin.last k) y
  have hd : HasStrictFDerivAt g L a := hg.hasStrictFDerivAt_fderiv (by simp)
  let H := L.ker_closedComplemented_of_finiteDimensional_range
  let φ : ImplicitFunctionData ℝ (E (k+1)) ℝ L.ker :=
    { leftFun := g
      leftDeriv := L
      rightFun := fun y => Classical.choose H (y-a)
      rightDeriv := Classical.choose H
      pt := a
      hasStrictFDerivAt_leftFun := hd
      hasStrictFDerivAt_rightFun := (Classical.choose H).comp_hasStrictFDerivAt ((hasStrictFDerivAt_id a).sub_const a)
      range_leftDeriv := hsurj
      range_rightDeriv := LinearMap.range_eq_of_proj (Classical.choose_spec H)
      isCompl_ker := LinearMap.isCompl_of_proj (Classical.choose_spec H) }
  let F : E (k+1)→E (k+1) := A.symm ∘ φ.prodFun
  have hFcoord (y : E (k+1)) : F y (Fin.last k)=g y := by
    rw [← hA,show A (F y)=φ.prodFun y from A.apply_symm_apply _]
    rw [ImplicitFunctionData.prodFun_apply]
  have hF0 : F a=0 := by
    change A.symm (φ.prodFun a)=0
    rw [ImplicitFunctionData.prodFun_apply]
    change A.symm (g a,Classical.choose H (a-a))=0
    simp [hg0]
  have hRight : ContDiff ℝ ∞ φ.rightFun := by
    change ContDiff ℝ ∞ (fun y => Classical.choose H (y-a))
    fun_prop
  have hLeft : ContDiffOn ℝ ∞ φ.leftFun U := hgOn
  have hProd : ContDiffOn ℝ ∞ φ.prodFun U := by
    have he : φ.prodFun=(fun y => (φ.leftFun y,φ.rightFun y)) := funext fun y => φ.prodFun_apply y
    rw [he]
    exact hLeft.prodMk hRight.contDiffOn
  have hFOn : ContDiffOn ℝ ∞ F U := A.symm.contDiff.comp_contDiffOn hProd
  have hFat := hFOn.contDiffAt (hPatch.1.mem_nhds ha)
  let C := φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv φ.range_leftDeriv φ.range_rightDeriv φ.isCompl_ker
  let J := C.trans A.symm
  have hDF : HasStrictFDerivAt F (J : E (k+1)→L[ℝ] E (k+1)) a :=
    A.symm.toContinuousLinearMap.hasStrictFDerivAt.comp a φ.hasStrictFDerivAt
  let e₀ := hDF.toOpenPartialHomeomorph F
  have he₀ : (e₀ : E (k+1)→E (k+1))=F := rfl
  have hsrc : a∈e₀.source := hDF.mem_toOpenPartialHomeomorph_source
  have hInv : ∀ᶠ y in 𝓝 a, fderiv ℝ F y ∈ range ((↑) : (E (k+1)≃L[ℝ] E (k+1))→E (k+1)→L[ℝ] E (k+1)) := by
    have hc := hFat.continuousAt_fderiv (by simp)
    have hj := J.nhds
    rw [← hDF.hasFDerivAt.fderiv] at hj
    exact hc.eventually_mem hj
  have hNear : e₀.source∩U∩{y | fderiv ℝ F y ∈ range ((↑) : (E (k+1)≃L[ℝ] E (k+1))→E (k+1)→L[ℝ] E (k+1))}∈𝓝 a :=
    inter_mem (inter_mem (e₀.open_source.mem_nhds hsrc) (hPatch.1.mem_nhds ha)) hInv
  obtain ⟨r,hr,hrB⟩ := Metric.mem_nhds_iff.mp hNear
  let S : Set (E (k+1)) := ball a r
  have hSsrc : S⊆e₀.source := fun y hy => (hrB hy).1.1
  have hSU : S⊆U := fun y hy => (hrB hy).1.2
  let e := e₀.restrOpen S isOpen_ball
  have heSrc : e.source=S := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_eq_right.mpr hSsrc
  have heF : (e : E (k+1)→E (k+1))=F := he₀
  have hea : a∈e.source := by rw [heSrc]; exact mem_ball_self hr
  have hzero : (0:E (k+1))∈e.target := by
    have hh := e.map_source hea
    rw [heF,hF0] at hh
    exact hh
  have hInvSmooth (y : E (k+1)) (hy : y∈e.target) : ContDiffAt ℝ ∞ e.symm y := by
    have hys : e.symm y∈S := by rw [← heSrc]; exact e.map_target hy
    obtain ⟨L',hL'⟩ := (hrB hys).2
    have hF' := hFOn.contDiffAt (hPatch.1.mem_nhds (hSU hys))
    have hD := (hF'.differentiableAt (by simp)).hasFDerivAt
    rw [← hL',← heF] at hD
    exact e.contDiffAt_symm hy hD (by rwa [heF])
  have hInvInjective (y : E (k+1)) (hy : y∈e.target) : Injective (fderiv ℝ e.symm y) := by
    have hNear : ∀ᶠ z in 𝓝 y,z∈e.target := e.open_target.mem_nhds hy
    have hEq : (e ∘ e.symm)=ᶠ[𝓝 y] (id : E (k+1)→E (k+1)) :=
      hNear.mono fun z hz => e.right_inv hz
    have hh := hEq.fderiv_eq (𝕜:=ℝ)
    have hys : e.symm y∈S := by rw [← heSrc]; exact e.map_target hy
    have hdiff : DifferentiableAt ℝ e (e.symm y) := by
      rw [heF]
      exact (hFOn.contDiffAt (hPatch.1.mem_nhds (hSU hys))).differentiableAt (by simp)
    rw [fderiv_comp _ hdiff ((hInvSmooth y hy).differentiableAt (by simp)),fderiv_id] at hh
    intro u v huv
    have h := DFunLike.congr_fun hh u
    have h' := DFunLike.congr_fun hh v
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at h h'
    rw [← h,← h',huv]
  let Y := X ∘ e.symm
  refine ⟨e.target,Y,0,?_,hzero,?_,by simp,?_⟩
  · refine ⟨e.open_target,?_,?_,?_,?_⟩
    · intro y hy
      have hys : e.symm y∈S := by rw [← heSrc]; exact e.map_target hy
      exact ((hPatch.2.1.contDiffAt (hPatch.1.mem_nhds (hSU hys))).comp y (hInvSmooth y hy)).contDiffWithinAt
    · intro y hy
      have hys : e.symm y∈S := by rw [← heSrc]; exact e.map_target hy
      rw [fderiv_comp _ ((hPatch.2.1.contDiffAt (hPatch.1.mem_nhds (hSU hys))).differentiableAt (by simp))
        ((hInvSmooth y hy).differentiableAt (by simp))]
      exact (hPatch.2.2.1 _ (hSU hys)).comp (hInvInjective y hy)
    · let j : e.target→U := fun y => ⟨e.symm y,hSU (heSrc ▸ e.map_target y.property)⟩
      have hj : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.mp e.symm.toPartialHomeomorph.isEmbedding_restrict
      exact hPatch.2.2.2.1.comp hj
    · obtain ⟨O,hO,_,himg⟩ := exists_open_of_patch_ball hPatch hr hSU
      refine ⟨O,hO,?_⟩
      change (X ∘ e.symm) '' e.target=M∩O
      have hIm : e.symm '' e.target=S := e.symm_image_target_eq_source.trans heSrc
      calc
        (X ∘ e.symm) '' e.target = X '' (e.symm '' e.target) := by
          ext w
          constructor
          · rintro ⟨v,hv,rfl⟩
            exact ⟨e.symm v,⟨v,hv,rfl⟩,rfl⟩
          · rintro ⟨q,⟨v,hv,rfl⟩,rfl⟩
            exact ⟨v,hv,rfl⟩
        _ = M∩O := by rw [hIm]; exact himg
  · have he0 : e a=0 := by rw [heF,hF0]
    change X (e.symm 0)=X a
    rw [← he0,e.left_inv hea]
  · intro y hy
    have he : F (e.symm y)=y := by rw [← heF]; exact e.right_inv hy
    have h := hFcoord (e.symm y)
    rw [he] at h
    change f (X (e.symm y))<t↔0<y (Fin.last k)
    rw [h]
    dsimp [g]
    exact sub_pos.symm

end YauGap.Normalization
