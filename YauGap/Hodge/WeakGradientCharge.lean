module

public import YauGap.Hodge.ChamberDivergence
public import YauGap.Hodge.BoundaryStress
public import YauGap.Geometry.ReillyClassical

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Separation

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n → Bool}

/-- The adapted-frame round trace equals the Euclidean Laplacian for an
actual radially constant ambient representative. -/
theorem roundTraceAtBoundary_of_radial
    {X ν : LocalModel n → LocalAmbient n} {x : LocalModel n} {f : LocalAmbient n → ℝ}
    (hX : DifferentiableAt ℝ X x) (hs : ∀ᶠ y in 𝓝 x, ‖X y‖=1)
    (himm : Function.Injective (fderiv ℝ X x)) (hν : IsLocalUnitNormal X ν x)
    (hf : ContDiffAt ℝ 2 f (X x)) (hE : ∀ᶠ y in 𝓝 (X x), fderiv ℝ f y y=0) :
    roundTraceAtBoundary X ν f x = Laplacian.laplacian f (X x) := by
  let q := X x
  let b := stdOrthonormalBasis ℝ (LinearMap.range (fderiv ℝ X x).toLinearMap)
  have hdim : Module.finrank ℝ (LinearMap.range (fderiv ℝ X x).toLinearMap) = n := by
    rw [LinearMap.finrank_range_of_inj (by exact himm)]
    simp
  let b' : OrthonormalBasis (Fin n) ℝ (LinearMap.range (fderiv ℝ X x).toLinearMap) :=
    b.reindex (finCongr hdim)
  let e := adaptedSphereFrame (ν x) b'
  let eFull : Fin (n+2) → LocalAmbient n := Fin.cons q e
  obtain ⟨hνnorm,hνmem⟩ := hν.2.self_of_nhds
  have he : Orthonormal ℝ eFull := orthonormal_adaptedSphereFrame hX hs hνnorm hνmem b'
  have hSpan : Submodule.span ℝ (Set.range eFull)=⊤ := he.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
  let B := OrthonormalBasis.mk he hSpan.ge
  have hB : (B : Fin (n+2) → LocalAmbient n)=eFull := OrthonormalBasis.coe_mk he hSpan.ge
  have h0 : fderiv ℝ f q q=0 := hE.self_of_nhds
  have hE0 : ∀ᶠ y in 𝓝 q, fderiv ℝ f y y=(0:ℝ)*f y := hE.mono fun _ hy => by rw [zero_mul,hy]
  have hTrace : roundTraceAtBoundary X ν f x = frameLaplacian eFull f q := by
    rw [roundTraceAtBoundary_eq_sphericalHessianTrace himm hf b']
    rw [sphericalHessianTrace_eq_sphericalFrameLaplacian e he hf,
      sphericalFrameLaplacian_eq_of_euler e hf 0 hE0]
    change frameLaplacian eFull f q - _ * fderiv ℝ f q q = _
    rw [h0,mul_zero,sub_zero]
  rw [hTrace,← hB,frameLaplacian_eq_laplacian_at B hf]

/-- Weak regular-Hessian divergence on the separated sphere. The vector test
may be genuinely piecewise smooth; only its boundary tangential trace has to agree.
All chamber derivatives and interface terms are those of the same physical fields. -/
theorem weak_regularHessian_gradientCharge
    (hM : Hypersurface M) (hc : GlobalSides (wall M) c)
    {f : Bool → LocalAmbient n → ℝ} {Y : Bool → LocalAmbient n → LocalAmbient n}
    (hf : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (f s) q)
    (hE : ∀ s q, q ∈ closure (region M c s) → ∀ᶠ y in 𝓝 q, fderiv ℝ (f s) y y=0)
    (hL : ∀ s q, q ∈ region M c s → Laplacian.laplacian (f s) q=0)
    {a b : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hTrace : ∀ s, EqOn (f s) a M) (hCharge : EqOn b (sphereTraceCharge M c f) M)
    (hY : ∀ s q, q ∈ closure (region M c s) → ContDiffAt ℝ ∞ (Y s) q)
    (hYTrace : EqOn (Y false) (Y true) M) :
    (∫ q in sphere 0 1 \ M, glueSphereRegions M c
      (fun s q => covariantTensorPair (gradient (f s)) (Y s) q +
        (n:ℝ)*⟪radialTangentField (gradient (f s)) q,radialTangentField (Y s) q⟫_ℝ) q ∂μHE[n+1]) =
      ∫ q in M, ⟪surfaceGradient M b q,radialTangentField (Y false) q⟫_ℝ ∂μHE[n] := by
  let W s := radialTangentField (gradient (f s))
  let Z s := radialTangentField (Y s)
  let F s := projectedMixedCovariantField (W s) (Z s)
  let E (s : Bool) (q : LocalAmbient n) := covariantTensorPair (gradient (f s)) (Y s) q +
      (n:ℝ)*⟪W s q,Z s q⟫_ℝ
  have hSq (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (region M c s)) : ‖q‖=1 := by
    have hh := closure_minimal ((region_subset M c s).trans sdiff_subset) isClosed_sphere hq
    simpa only [mem_sphere,dist_zero_right] using hh
  have hW (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (region M c s)) :
      ContDiffAt ℝ ∞ (W s) q := by
    have hq₁ := hSq s q hq
    have hq₀ : q ≠ 0 := by intro h; simp [h] at hq₁
    apply contDiffAt_radialTangentField hq₀
    rw [radialRetraction_eq_self_of_norm_eq_one (hSq s q hq)]
    exact contDiffAt_sphereGradient_of_contDiffAt (hf s q hq)
  have hZ (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (region M c s)) :
      ContDiffAt ℝ ∞ (Z s) q := by
    have hq₁ := hSq s q hq
    have hq₀ : q ≠ 0 := by intro h; simp [h] at hq₁
    apply contDiffAt_radialTangentField hq₀
    rw [radialRetraction_eq_self_of_norm_eq_one (hSq s q hq)]
    exact hY s q hq
  have hF (s : Bool) (q : LocalAmbient n) (hq : q ∈ closure (region M c s)) :
      ContDiffAt ℝ ∞ (F s) q := contDiffAt_projectedMixedCovariantField (hW s q hq) (hZ s q hq)
  have hFt (s : Bool) (q : LocalAmbient n) (hq : ‖q‖=1) : ⟪q,F s q⟫_ℝ=0 :=
    projectedMixedCovariantField_tangent _ _ hq
  have hSt := integral_sphereRegions_stokes hM hc hF hFt (g := fun _ => (1:ℝ)) contDiff_const
  have hConst : fderiv ℝ (fun _ : LocalAmbient n => (1:ℝ))=0 := by
    funext q
    exact (hasFDerivAt_const (𝕜 := ℝ) 1 q).fderiv
  simp only [sphereDivergenceTest,hConst,Pi.zero_apply,zero_apply,add_zero,one_mul] at hSt
  have hInterior (s : Bool) (q : LocalAmbient n) (hq : q ∈ region M c s) :
      sphereDivergence (F s) q=E s q := by
    have hq₁ := hSq s q (subset_closure hq)
    have hh := chamber_ambientDivergence_tangent_derivative_zero hM hc s (hf s) (hE s) (hL s)
      hq (inner_radialTangentField_position (Y s) q)
    dsimp [F,E,W,Z]
    rw [sphereDivergence_projectedMixedCovariantField hq₁ (hW s q (subset_closure hq)) (hZ s q (subset_closure hq)),
      sphereDivergence_mixedGradient hq₁ ((hf s q (subset_closure hq)).of_le (by simp))
        ((hW s q (subset_closure hq)).of_le (by simp))
        ((hZ s q (subset_closure hq)).differentiableAt (by simp)) hh]
  let Ω := sphere (0 : LocalAmbient n) 1 \ M
  have hBulk : EqOn (glueSphereRegions M c (sphereDivergence ∘ F))
      (glueSphereRegions M c E) Ω := by
    intro q hq
    have hq' : q ∈ region M c false ∪ region M c true := by rwa [region_union]
    have hOne (s : Bool) (hqs : q ∈ region M c s) :
        glueSphereRegions M c (sphereDivergence ∘ F) q=glueSphereRegions M c E q := by
      rw [eqOn_glueSphereRegions (sphereDivergence ∘ F) s hqs,eqOn_glueSphereRegions E s hqs]
      exact hInterior s q hqs
    exact hq'.elim (hOne false) (hOne true)
  have hFlux : EqOn (sphereRegionJump M c F) (fun q => ⟪surfaceGradient M b q,Z false q⟫_ℝ) M := by
    intro q hq
    obtain ⟨U,X,hPatch,x,hx,rfl⟩ := hM.2.2.2.1 q hq
    have hU : ∀ᶠ y in 𝓝 x, y ∈ U := hPatch.1.mem_nhds hx
    have hXM (y : LocalModel n) (hy : y ∈ U) : X y ∈ M :=
      Area.patch_image_subset hPatch Subset.rfl ⟨y,hy,rfl⟩
    have hX := hPatch.2.1.contDiffAt (hPatch.1.mem_nhds hx)
    obtain ⟨N,hN,hNe⟩ := exists_ambient_outwardSphereNormal hM hc (hXM x hx)
    let ν := N ∘ X
    have he : ∀ᶠ y in 𝓝 x, outwardSphereNormal M c (X y)=ν y := by
      filter_upwards [hU,hX.continuousAt.tendsto.eventually hNe] with y hy h
      exact h (hXM y hy)
    have hν : IsLocalUnitNormal X ν x := by
      refine ⟨(hN.comp x hX).differentiableAt (by simp),?_⟩
      filter_upwards [hU,he] with y hy hy'
      have hn := outwardSphereNormal_spec hM hc (hXM y hy)
      rw [hy'] at hn
      exact ⟨hn.1,(normalComponents_at_chart hPatch hy _).mp ⟨hn.2.1,hn.2.2.1⟩⟩
    have hCharge' : normalDerivative X ν (f false)-normalDerivative X ν (f true) =ᶠ[𝓝 x] b ∘ X := by
      filter_upwards [hU,he] with y hy hy'
      have h := hCharge (hXM y hy)
      rw [sphereTraceCharge,hy',map_neg,← sub_eq_add_neg] at h
      exact h.symm
    have hTrace' (s : Bool) : f s ∘ X =ᶠ[𝓝 x] a ∘ X := hU.mono fun y hy => hTrace s (hXM y hy)
    have hInside (s : Bool) : X x ∈ closure (region M c s) := by
      rw [hc.region_closure hM s]
      exact Or.inr (hXM x hx)
    have hs : ∀ᶠ y in 𝓝 x, ‖X y‖=1 := hU.mono fun y hy => hM.2.2.1 _ (hXM y hy)
    have hq₁ := hs.self_of_nhds
    have ht (s : Bool) : roundTraceAtBoundary X ν (f s) x=0 :=
      (roundTraceAtBoundary_of_radial (hX.differentiableAt (by simp)) hs (hPatch.2.2.1 x hx) hν
        ((hf s _ (hInside s)).of_le (by simp)) (hE s _ (hInside s))).trans
        (chamber_laplacian_zero_on_closure hM hc s (hf s) (hE s) (hL s) (hInside s))
    have hZe : Z false (X x)=Z true (X x) := by
      dsimp [Z,radialTangentField]
      rw [radialRetraction_eq_self_of_norm_eq_one hq₁,hYTrace (hXM x hx)]
    have hνorth : ⟪X x,ν x⟫_ℝ=0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hν.2.self_of_nhds.2.2
    have hpair (s : Bool) : ⟪F s (X x),ν x⟫_ℝ =
        roundHessian (f s) (X x) (Z s (X x)) (ν x) := by
      dsimp [F]
      rw [projectedMixedCovariantField_eq hq₁ ((hW s _ (hInside s)).differentiableAt (by simp))]
      unfold mixedCovariantField
      rw [inner_add_left,real_inner_smul_left,hνorth,mul_zero,add_zero,real_inner_comm (ν x) _]
      rw [← covariantDerivative_tangent_component (gradient (f s)) hνorth]
      exact covariantGradient_eq_roundHessian ((hf s _ (hInside s)).of_le (by simp)) hq₁ hνorth
        (inner_radialTangentField_position (Y s) _)
    change ⟪F false (X x)-F true (X x),outwardSphereNormal M c (X x)⟫_ℝ=_
    rw [he.self_of_nhds,inner_sub_left,hpair false,hpair true,← hZe]
    exact boundaryHessianNormalJump_intrinsic hM hPatch hx hν ((hf false _ (hInside false)).of_le (by simp))
      ((hf true _ (hInside true)).of_le (by simp)) (hb.differentiable (by simp) _)
      ((hTrace' false).trans (hTrace' true).symm) ((ht false).trans (ht true).symm) hCharge'
      (real_inner_comm _ _ |>.trans (inner_radialTangentField_position (Y false) _))
  rw [setIntegral_congr_fun (isClosed_sphere.measurableSet.diff hM.1.measurableSet) hBulk,
    setIntegral_congr_fun hM.1.measurableSet hFlux] at hSt
  exact hSt

end

end YauGap.Hodge
