module

public import YauGap.Hodge.WeakConstantGradientCharge
public import YauGap.Hodge.HessianNorm

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Separation

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n→Bool}

/-- For the genuine common scalar trace and its actual normal charge,
the tangent-to-sphere first gradient has precisely the normal jump. -/
theorem roundGradient_jump_of_common_trace (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool→LocalAmbient n→ℝ}
    (hf : ∀ s q, q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {a b : LocalAmbient n→ℝ}
    (hTrace : ∀ s,EqOn (f s) a M) (hCharge : EqOn b (sphereTraceCharge M c f) M)
    {q : LocalAmbient n} (hq : q∈M) :
    radialTangentField (gradient (f false)) q-radialTangentField (gradient (f true)) q=
      b q • outwardSphereNormal M c q := by
  obtain ⟨U,X,hPatch,x,hx,rfl⟩ := hM.2.2.2.1 q hq
  have hU : ∀ᶠ y in 𝓝 x,y∈U := hPatch.1.mem_nhds hx
  have hXM (y : LocalModel n) (hy : y∈U) : X y∈M := Area.patch_image_subset hPatch Subset.rfl ⟨y,hy,rfl⟩
  have hX := hPatch.2.1.contDiffAt (hPatch.1.mem_nhds hx)
  obtain ⟨N,hN,hNe⟩ := exists_ambient_outwardSphereNormal hM hc (hXM x hx)
  let ν := N∘X
  have he : ∀ᶠ y in 𝓝 x,outwardSphereNormal M c (X y)=ν y := by
    filter_upwards [hU,hX.continuousAt.tendsto.eventually hNe] with y hy h
    exact h (hXM y hy)
  have hν : IsLocalUnitNormal X ν x := by
    refine ⟨(hN.comp x hX).differentiableAt (by simp),?_⟩
    filter_upwards [hU,he] with y hy hy'
    have hn := outwardSphereNormal_spec hM hc (hXM y hy)
    rw [hy'] at hn
    exact ⟨hn.1,(normalComponents_at_chart hPatch hy _).mp ⟨hn.2.1,hn.2.2.1⟩⟩
  have hInside (s : Bool) : X x∈closure (region M c s) := by
    rw [hc.region_closure hM s]
    exact Or.inr (hXM x hx)
  have hTrace' : f false∘X=ᶠ[𝓝 x] f true∘X := hU.mono fun y hy=>
    (hTrace false (hXM y hy)).trans (hTrace true (hXM y hy)).symm
  have hs : ∀ᶠ y in 𝓝 x,‖X y‖=1 := hU.mono fun y hy=>hM.2.2.1 _ (hXM y hy)
  have hXd := hX.differentiableAt (by simp)
  have hd (s : Bool) := (hf s _ (hInside s)).differentiableAt (by simp)
  have hB := boundaryGradientCoordinate_eq_of_trace hXd hs (hPatch.2.2.1 x hx) (hd false) (hd true) hTrace'
  have hEq : normalDerivative X ν (f false) x-normalDerivative X ν (f true) x=b (X x) := by
    have h := hCharge (hXM x hx)
    rw [sphereTraceCharge,he.self_of_nhds,map_neg,← sub_eq_add_neg] at h
    exact h.symm
  unfold radialTangentField
  rw [radialRetraction_eq_self_of_norm_eq_one hs.self_of_nhds,← roundGradient,← roundGradient,
    roundGradient_eq_tangent_add_normal hXd hs (hPatch.2.2.1 x hx) hν,
    roundGradient_eq_tangent_add_normal hXd hs (hPatch.2.2.1 x hx) hν,
    hB,add_sub_add_left_eq_sub,← sub_smul,hEq,he.self_of_nhds]

/-- Rank-one smooth test of the literal distributional Hessian jump.
By bilinearity and finite summation this is the tensor identity
∇p = T_reg dV − b ν⊗ν dμ. It does not require harmonicity. -/
theorem weak_tensor_Hessian_jump (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool→LocalAmbient n→ℝ}
    (hf : ∀ s q, q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q)
    {a b : LocalAmbient n→ℝ}
    (hTrace : ∀ s,EqOn (f s) a M) (hCharge : EqOn b (sphereTraceCharge M c f) M)
    {Y Z : LocalAmbient n→LocalAmbient n} (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) :
    (∫ q in sphere 0 1 \ M,glueSphereRegions M c
      (fun s q => ⟪covariantDerivative (gradient (f s)) q (radialTangentField Y q),radialTangentField Z q⟫_ℝ+
        ⟪radialTangentField (gradient (f s)) q,covariantDerivative Z q (radialTangentField Y q)⟫_ℝ+
        ⟪radialTangentField (gradient (f s)) q,radialTangentField Z q⟫_ℝ*
          sphereDivergence (radialTangentField Y) q) q ∂μHE[n+1]) =
    ∫ q in M,b q*⟪outwardSphereNormal M c q,radialTangentField Y q⟫_ℝ*
      ⟪outwardSphereNormal M c q,radialTangentField Z q⟫_ℝ ∂μHE[n] := by
  let W s := radialTangentField (gradient (f s))
  let V := radialTangentField Y
  let B := radialTangentField Z
  let G (s : Bool) (q : LocalAmbient n) := ⟪W s q,B q⟫_ℝ
  let F (s : Bool) (q : LocalAmbient n) := G s q • V q
  let Ω := sphere (0:LocalAmbient n) 1 \ M
  have hSq (s : Bool) (q : LocalAmbient n) (hq : q∈closure (region M c s)) : ‖q‖=1 := by
    have hh := closure_minimal ((region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    simpa only [mem_sphere,dist_zero_right] using hh
  have hW (s q) (hq : q∈closure (region M c s)) : ContDiffAt ℝ ∞ (W s) q := by
    have hq₁ := hSq s q hq
    have hq₀ : q≠0 := by intro h; simp [h] at hq₁
    apply contDiffAt_radialTangentField hq₀
    rw [radialRetraction_eq_self_of_norm_eq_one hq₁]
    exact contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)
  have hVs (q : LocalAmbient n) (hq : q≠0) : ContDiffAt ℝ ∞ V q := contDiffAt_radialTangentField hq hY.contDiffAt
  have hBs (q : LocalAmbient n) (hq : q≠0) : ContDiffAt ℝ ∞ B q := contDiffAt_radialTangentField hq hZ.contDiffAt
  have hF (s q) (hq : q∈closure (region M c s)) : ContDiffAt ℝ ∞ (F s) q := by
    have hq₁ := hSq s q hq
    have hq₀ : q≠0 := by intro h; simp [h] at hq₁
    exact ((hW s q hq).inner ℝ (hBs q hq₀)).smul (hVs q hq₀)
  have hFt (s : Bool) (q : LocalAmbient n) (hq : ‖q‖=1) : ⟪q,F s q⟫_ℝ=0 := by
    simp [F,V,real_inner_smul_right,inner_radialTangentField_position]
  have hSt := integral_sphereRegions_stokes hM hc hF hFt (g:=fun _ => (1:ℝ)) contDiff_const
  have hConst : fderiv ℝ (fun _ : LocalAmbient n => (1:ℝ))=0 :=
    funext fun q=>(hasFDerivAt_const (𝕜:=ℝ) 1 q).fderiv
  simp only [sphereDivergenceTest,hConst,Pi.zero_apply,zero_apply,add_zero,one_mul] at hSt
  let E (s : Bool) (q : LocalAmbient n) :=
    ⟪covariantDerivative (gradient (f s)) q (V q),B q⟫_ℝ+
      ⟪W s q,covariantDerivative Z q (V q)⟫_ℝ+G s q*sphereDivergence V q
  have hLocal (s q) (hq : q∈region M c s) : sphereDivergence (F s) q=E s q := by
    have hq₁ := hSq s q (subset_closure hq)
    have hq₀ : q≠0 := by intro h; simp [h] at hq₁
    have hWd := (hW s q (subset_closure hq)).differentiableAt (by simp)
    have hBd := (hBs q hq₀).differentiableAt (by simp)
    have hVd := (hVs q hq₀).differentiableAt (by simp)
    have hG := hWd.hasFDerivAt.inner ℝ hBd.hasFDerivAt
    have hG' : fderiv ℝ (G s) q (V q)=
        ⟪fderiv ℝ (W s) q (V q),B q⟫_ℝ+⟪W s q,fderiv ℝ B q (V q)⟫_ℝ := by
      change fderiv ℝ (fun t => ⟪W s t,B t⟫_ℝ) q (V q)=_
      rw [fderiv_inner_apply ℝ hWd hBd]
      ring
    have hWtan : ⟪q,W s q⟫_ℝ=0 := inner_radialTangentField_position _ _
    have hBtan : ⟪q,B q⟫_ℝ=0 := inner_radialTangentField_position _ _
    have hVtan : ⟪V q,q⟫_ℝ=0 := (real_inner_comm _ _).trans (inner_radialTangentField_position _ _)
    change sphereDivergence (fun y=>G s y • V y) q=E s q
    rw [sphereDivergence_smul hVd hG.differentiableAt hVtan,hG']
    have he1 : ⟪covariantDerivative (gradient (f s)) q (V q),B q⟫_ℝ=
        ⟪fderiv ℝ (W s) q (V q),B q⟫_ℝ := calc
      _=⟪B q,covariantDerivative (gradient (f s)) q (V q)⟫_ℝ := real_inner_comm _ _
      _=⟪B q,fderiv ℝ (W s) q (V q)⟫_ℝ := covariantDerivative_tangent_component _ hBtan _
      _=_ := real_inner_comm _ _
    have he2 : ⟪W s q,covariantDerivative Z q (V q)⟫_ℝ=⟪W s q,fderiv ℝ B q (V q)⟫_ℝ :=
      covariantDerivative_tangent_component _ hWtan _
    unfold E
    rw [he1,he2]
    dsimp [G]
    ring
  have hBulk : EqOn (glueSphereRegions M c (sphereDivergence∘F)) (glueSphereRegions M c E) Ω := by
    intro q hq
    have hh : q∈region M c false∪region M c true := by rwa [region_union]
    have hOne (s : Bool) (hs : q∈region M c s) :
      glueSphereRegions M c (sphereDivergence∘F) q=glueSphereRegions M c E q := by
      rw [eqOn_glueSphereRegions _ s hs,eqOn_glueSphereRegions _ s hs]
      exact hLocal s q hs
    exact hh.elim (hOne false) (hOne true)
  have hFlux : EqOn (sphereRegionJump M c F)
    (fun q=>b q*⟪outwardSphereNormal M c q,V q⟫_ℝ*⟪outwardSphereNormal M c q,B q⟫_ℝ) M := by
    intro q hq
    have hj : W false q-W true q=b q • outwardSphereNormal M c q :=
      roundGradient_jump_of_common_trace hM hc hf hTrace hCharge hq
    unfold sphereRegionJump F
    rw [← sub_smul,real_inner_smul_left,show G false q-G true q=⟪W false q-W true q,B q⟫_ℝ by
      rw [inner_sub_left],hj,real_inner_smul_left]
    have he : ⟪V q,outwardSphereNormal M c q⟫_ℝ=⟪outwardSphereNormal M c q,V q⟫_ℝ := real_inner_comm _ _
    rw [he]
    ring
  rw [setIntegral_congr_fun (isClosed_sphere.measurableSet.diff hM.1.measurableSet) hBulk,
    setIntegral_congr_fun hM.1.measurableSet hFlux] at hSt
  exact hSt

end YauGap.Hodge
