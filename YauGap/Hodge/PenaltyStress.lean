module

public import YauGap.Hodge.GraphResolvent
public import YauGap.Hodge.WeakStressLimit
public import YauGap.Geometry.ReillyNormalPair

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Separation YauGap.Resolvent YauGap.Normal

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)}

/-- The exact smooth normal mismatch is controlled in the coexact trace
pairing by the positive graph cross defect and the normal penalty energy. -/
theorem smooth_mismatch_coexact_bound (hM : Hypersurface M) (hn : 0<n) {s : ℝ} (hs : 0<s)
    {a : LocalAmbient n → ℝ} (ha : ContDiff ℝ ∞ a) (p : sphereMeanZeroSpace n)
    (hTrace : sphereJetTrace hM p=surfaceL2 hM a ha.continuous)
    (V : ℕ → LocalAmbient n → LocalAmbient n) (hV : ∀ i, ContDiff ℝ ∞ (V i))
    {z : OneFormJetL2 n} {η : VectorL2 M}
    (hz : Tendsto (fun i => oneFormJetL2 (V i) (hV i)) atTop (𝓝 z))
    (hη : Tendsto (fun i => surfaceTangentFieldL2 hM (V i) (hV i)) atTop (𝓝 η)) :
    let A := smoothGraphVector hM a ha
    let U := graphFullP hM hn hs A
    let D := graphFullR hM hn hs A
    |⟪D.val.snd,η⟫_ℝ| ≤
      (Real.sqrt (2*s*graphThreshold M U.val D.val)+
        (n:ℝ)*s*‖sphereGradientVolume n p‖)*‖z‖ := by
  let A := smoothGraphVector hM a ha
  let U := graphFullP hM hn hs A
  let D := graphFullR hM hn hs A
  obtain ⟨u,hu,hup⟩ := fullP_smooth hM hn hs ha
  have hU : U=smoothGraphVector hM u hu := by
    apply injective_Jambient hM
    change U.val.fst=surfaceL2 hM u hu.continuous
    rw [graphFullP_spec]
    exact hup.symm
  obtain ⟨c,hc⟩ := Separation.exists_global_sides hM hn
  choose F hF hRep using Extension.smooth_harmonicSideJet hM hc hu
  let f := radialExtension ∘ F
  obtain ⟨hf,hRad,hHar,hTr⟩ := radial_sides_of_ae_valueSlot hM hc hu hF hRep
  obtain ⟨b,hb,hB,hPair,_,hBulk,hHess,hNonneg⟩ := normalPair_reilly_of_ae_valueSlot hM hc hu hF hRep
  let q := fullFlux hM s (surfaceL2 hM a ha.continuous)
  have hq : surfaceL2 hM b hb.continuous=q :=
    Reciprocal.unique (centered hM) (inverseNormal hM) hPair (by rw [hup]; exact fullP_graph hM hs _)
  have hD : D=s • smoothGraphVector hM b hb := by
    apply injective_Jambient hM
    change D.val.fst=s • surfaceL2 hM b hb.continuous
    rw [graphFullR_spec,hq]
    rfl
  have hBD : graphThreshold M U.val D.val=s*thresholdForm M u b := by
    rw [hU,hD]
    unfold graphThreshold thresholdForm
    change ⟪surfaceGradientL2 hM u (hu.of_le (by simp : (1:ℕ∞ω) ≤ ∞)),
      s • surfaceGradientL2 hM b (hb.of_le (by simp : (1:ℕ∞ω) ≤ ∞))⟫_ℝ-
      (n:ℝ)/2*⟪surfaceL2 hM u hu.continuous,s • surfaceL2 hM b hb.continuous⟫_ℝ =
      s*(dirichletForm M u b- (n:ℝ)/2*surfaceInner M u b)
    rw [real_inner_smul_right,real_inner_smul_right,inner_surfaceGradientL2,inner_surfaceL2]
    ring
  have hηB := weak_gradientCharge_coexact_trace_energy_bound hM hc hf
    (fun s _ _ => Eventually.of_forall (hRad s)) hHar hu hb hTr hB V hV hz hη
  have hμ : sphereVolume n=(μHE[n+1] : Measure (LocalAmbient n)).restrict (sphere 0 1 \ M) :=
    sphereVolume_eq_chamberVolume hM
  have hHE : (∫ q in sphere 0 1 \ M,
      glueSphereRegions M c (sphereHessianSquared ∘ f) q ∂μHE[n+1]) =
        2*thresholdForm M u b := by simpa only [← hμ,f] using hHess
  have hPE : (∫ q in sphere 0 1 \ M,
      glueSphereRegions M c (fun s q => ‖radialTangentField (gradient (f s)) q‖^2) q ∂μHE[n+1]) =
        ‖sphereGradientVolume n (spherePoissonJet hM q)‖^2 := by
    obtain ⟨_,hData⟩ := normalPair_of_ae_valueSlot hM hc hu hb hF hRep hB
    change (sideGradientL2 (unitSphere n) (spherePoissonJet hM (surfaceL2 hM b hb.continuous)).val :
        LocalAmbient n → LocalAmbient n) =ᵐ[sphereVolume n] glueSphereRegions M c (gradient ∘ f) at hData
    rw [hq] at hData
    rw [← hμ]
    let L := sideGradientL2 (unitSphere n) (spherePoissonJet hM q).val
    have hEq (μ ν : Measure (LocalAmbient n)) (h : μ=ν) (v : Lp (LocalAmbient n) 2 μ) :
        (vectorLpMeasureIso h v : LocalAmbient n → LocalAmbient n) =ᵐ[ν] v := by
      subst ν
      exact EventuallyEq.rfl
    have hIso : (sphereGradientVolume n (spherePoissonJet hM q) : LocalAmbient n → LocalAmbient n)
        =ᵐ[sphereVolume n] L := hEq _ _ (sideMeasure_unitSphere n) L
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    have hS : ∀ᵐ y ∂sphereVolume n, y ∈ sphere (0:LocalAmbient n) 1 \ M := by
      rw [hμ]
      exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
    apply integral_congr_ae
    filter_upwards [hS,hData,hIso] with y hy hy' hi
    rw [hi,show L y=glueSphereRegions M c (gradient ∘ f) y from hy',real_inner_self_eq_norm_sq]
    have hy'': y ∈ region M c false ∪ region M c true := by rwa [region_union]
    have hOne (t : Bool) (ht : y ∈ region M c t) :
        glueSphereRegions M c (fun s q => ‖radialTangentField (gradient (f s)) q‖^2) y =
          ‖glueSphereRegions M c (gradient ∘ f) y‖^2 := by
      rw [eqOn_glueSphereRegions (fun s q => ‖radialTangentField (gradient (f s)) q‖^2) t ht,
        eqOn_glueSphereRegions (gradient ∘ f) t ht]
      have hy₁ : ‖y‖=1 := by simpa only [mem_sphere,dist_zero_right] using hy.1
      change ‖radialTangentField (gradient (f t)) y‖^2=‖gradient (f t) y‖^2
      have h0 : ⟪y,gradient (f t) y⟫_ℝ=0 := by
        rw [real_inner_comm (gradient (f t) y) y,inner_gradient_left]
        exact hRad t y
      rw [radialTangentField_eq (gradient (f t)) hy₁ h0]
    exact hy''.elim (hOne false) (hOne true)
  have hpen := normalPenalty_of_sphereJet hM hs p
  change 2*‖fullR hM s (sphereJetTrace hM p)‖^2+
    s*‖sphereGradientVolume n (spherePoissonJet hM (fullFlux hM s (sphereJetTrace hM p)))‖^2 ≤
    s*‖sphereGradientVolume n p‖^2 at hpen
  rw [hTrace] at hpen
  have hgrad : ‖sphereGradientVolume n (spherePoissonJet hM q)‖ ≤ ‖sphereGradientVolume n p‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change 2*‖fullR hM s (surfaceL2 hM a ha.continuous)‖^2+
      s*‖sphereGradientVolume n (spherePoissonJet hM q)‖^2 ≤ s*‖sphereGradientVolume n p‖^2 at hpen
    by_contra! hbad
    have hbad' := mul_lt_mul_of_pos_left hbad hs
    nlinarith only [hpen,hbad',sq_nonneg ‖fullR hM s (surfaceL2 hM a ha.continuous)‖]
  -- Scaling the physical estimate by s gives the mismatch charge.
  rw [hHE,hPE,Real.sqrt_sq (norm_nonneg _)] at hηB
  change |⟪D.val.snd,η⟫_ℝ| ≤ _
  conv_lhs => rw [hD]
  change |⟪s • surfaceGradientL2 hM b (hb.of_le (by simp : (1:ℕ∞ω) ≤ ∞)),η⟫_ℝ| ≤ _
  rw [real_inner_smul_left,abs_mul,abs_of_pos hs]
  have hh := mul_le_mul_of_nonneg_left hηB hs.le
  -- Since the mismatch potential is s times the normal solution, its regular
  -- energy scales quadratically; in the manuscript's notation this is 2s B(U,D).
  refine hh.trans ?_
  rw [hBD,show 2*s*(s*thresholdForm M u b)=s^2*(2*thresholdForm M u b) by ring,
    Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs.le]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hgrad' := mul_le_mul_of_nonneg_left hgrad (show 0≤(n:ℝ)*s by positivity)
  nlinarith only [hgrad']


/-- Strong sphere and intrinsic graph convergence of the same Hodge
approximants passes the actual smooth penalty stress bound to the limit. -/
theorem mismatch_coexact_bound_of_graph_approx (hM : Hypersurface M) (hn : 0<n)
    {s : ℝ} (hs : 0<s) (p : sphereMeanZeroSpace n) (T : graphClosure hM)
    (A : ℕ → SmoothSphereTests n)
    (hP : Tendsto (fun j => centeredSphereJetIn n (centerSphereTest (A j).val (A j).property))
      atTop (𝓝 p))
    (hT : Tendsto (fun j => smoothGraphVector hM (centerSphereTest (A j).val (A j).property).val.val
      (centerSphereTest (A j).val (A j).property).val.property) atTop (𝓝 T))
    (V : ℕ → LocalAmbient n → LocalAmbient n) (hV : ∀ i, ContDiff ℝ ∞ (V i))
    {z : OneFormJetL2 n} {η : VectorL2 M}
    (hz : Tendsto (fun i => oneFormJetL2 (V i) (hV i)) atTop (𝓝 z))
    (hη : Tendsto (fun i => surfaceTangentFieldL2 hM (V i) (hV i)) atTop (𝓝 η)) :
    let U := graphFullP hM hn hs T
    let D := graphFullR hM hn hs T
    |⟪D.val.snd,η⟫_ℝ|≤
      (Real.sqrt (2*s*graphThreshold M U.val D.val)+(n:ℝ)*s*‖sphereGradientVolume n p‖)*‖z‖ := by
  let a j := centerSphereTest (A j).val (A j).property
  let p' j := centeredSphereJetIn n (a j)
  let T' j := smoothGraphVector hM (a j).val.val (a j).val.property
  let U j := graphFullP hM hn hs (T' j)
  let D j := graphFullR hM hn hs (T' j)
  let U₀ := graphFullP hM hn hs T
  let D₀ := graphFullR hM hn hs T
  have hUb : Tendsto U atTop (𝓝 U₀) := ((graphFullP hM hn hs).continuous.tendsto T).comp hT
  have hDb : Tendsto D atTop (𝓝 D₀) := ((graphFullR hM hn hs).continuous.tendsto T).comp hT
  let S := (WithLp.sndL 2 ℝ (ScalarL2 M) (VectorL2 M)).comp (graphClosure hM).subtypeL
  have hleft : Tendsto (fun j => |⟪(D j).val.snd,η⟫_ℝ|) atTop (𝓝 |⟪D₀.val.snd,η⟫_ℝ|) := by
    exact (((S.continuous.tendsto D₀).comp hDb).inner tendsto_const_nhds).abs
  have hF₁ : Tendsto (fun j => (U j).val) atTop (𝓝 U₀.val) :=
    ((graphClosure hM).subtypeL.continuous.tendsto U₀).comp hUb
  have hF₂ : Tendsto (fun j => (D j).val) atTop (𝓝 D₀.val) :=
    ((graphClosure hM).subtypeL.continuous.tendsto D₀).comp hDb
  have hcross := (tendsto_graphThreshold hF₁ hF₂).const_mul (2*s)
  have hgrad := ((sphereGradientVolume n).continuous.tendsto p |>.comp hP).norm.const_mul ((n:ℝ)*s)
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hcross)
  have hright : Tendsto (fun j => (Real.sqrt (2*s*graphThreshold M (U j).val (D j).val)+
      (n:ℝ)*s*‖sphereGradientVolume n (p' j)‖)*‖z‖) atTop
      (𝓝 ((Real.sqrt (2*s*graphThreshold M U₀.val D₀.val)+(n:ℝ)*s*‖sphereGradientVolume n p‖)*‖z‖)) :=
    (hsqrt.add hgrad).mul_const _
  refine le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall fun j => ?_)
  exact smooth_mismatch_coexact_bound hM hn hs (SmoothSphereTests.smooth (a j).val) (p' j)
    (sphereJetTrace_centered_of_hypersurface hM (a j)) V hV hz hη

end YauGap.Hodge
