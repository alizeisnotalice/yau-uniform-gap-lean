module
public import YauGap.Rotation.ProfileTangentialDualSelectedFinal
public import YauGap.Rotation.ProjectorVariableActualSpatialLocal
public import YauGap.Rotation.RootWedgeValueSchur

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric Finset
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation YauGap.Spectral
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2≤n}

def profileFrameU (T:ActualSelectedSamplingFrame (n:=n) P hn) (i:ℕ)(j:ℤ):Set V :=
  projectorVariable_spatialActive T i j ∪ (unitSphere n)ᶜ

def profileFrameO (T:ActualSelectedSamplingFrame (n:=n) P hn) (d:ℝ)(i:ℕ)(j:ℤ):Set V :=
  unitSphere n ∩ projectorVariable_spatialS T d i j

def profileFrameS (T:ActualSelectedSamplingFrame (n:=n) P hn) (d:ℝ)(i:ℕ)(j:ℤ):Set V :=
  thickening (d*T.F.r i j) (projectorVariable_spatialActive T i j)

/-- These are the genuine nonzero cutoff patch, its closed output
enlargement, and the open test neighborhood. All constants come from
the same previously selected physical frame. -/
theorem profileFrame_patch (T:ActualSelectedSamplingFrame (n:=n) P hn):
    ∃ d g R B F A:ℝ,0<d∧8*d*Real.exp T.Lc≤1/8∧0<g∧0<R∧0<B∧0≤F∧1≤A∧
    let Q:=P.filtered (show 0<n by omega)
    let U:=profileFrameU T
    let O:=profileFrameO T d
    let S:=profileFrameS T d
    (∀ i j, MeasurableSet (U i j) ∧ MeasurableSet (O i j) ∧ IsOpen (S i j)) ∧
    (∀ i j,j∈T.F.I i→LipschitzOnWith ((A/T.F.r i j).toNNReal) (T.F.chi i j) (unitSphere n)) ∧
    (∀ i j,j∈T.F.I i→closure {x∈unitSphere n|T.F.chi i j x≠0}⊆S i j) ∧
    (∀ i q,((T.F.I i).filter fun j=>q∈S i j).card≤13) ∧
    (∀ i j q,q∉U i j→T.F.chi i j q=0) ∧
    (∀ i j,j∈T.F.I i→∀ x∈Q.M i,x∉O i j→∀ y∈Q.M i,y∈U i j→d*T.F.r i j≤dist x y) ∧
    (∀ i j,j∈T.F.I i→∀ x s,0<s→s≤g*T.F.r i j/2→
      (Q.area i).restrict (U i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/T.F.r i j)*s^n) ∧
      (Q.area i).restrict (O i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/T.F.r i j)*s^n)) ∧
    (∀ i j,j∈T.F.I i→∀ q∈O i j,T.F.A i j q=1) ∧
    (∀ i j,j∈T.F.I i→∀ q ∈ Q.M i,T.F.A i j q≠1→T.F.chi i j q=0) ∧
    (∀ i,(∫q in ⋃j∈T.F.I i,projectorVariable_spatialS T d i j,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i)≤F) ∧
    (∀ i j,j∈T.F.I i→∀ s q,q∈S i j→q∈region (Q.M i) (Q.c i) s→
      |(Q.B i).chambers s q|≤B∧‖roundGradient ((Q.B i).chambers s) q‖≤B/T.F.r i j) := by
  obtain ⟨d,g,Mass,B,F,hd,hdSmall,hg,hMass,hB,hF,hAone,hGrowth,hFbound,hEnergy,hGrad,hUpper⟩:=
    projectorVariable_actual_spatial_local T
  let T':=projectorVariable_frameContact T
  obtain ⟨b₀,A₀,hb₀,hA₀,hχ⟩:=actualSpatial_family_physicalLip hn T.Kpos T.δpos T.a_pos T.Cpos T.Lcpos T.εpos
  let A:=max 1 A₀
  let R:=2^n*Mass
  let Q:=P.filtered (show 0<n by omega)
  have hI i j (hj:j∈T.F.I i):T.G.N ≤ i :=by by_contra h; simp [ActualSpatialCutoffFamily.I,h] at hj
  have hSsub i j:profileFrameS T d i j⊆projectorVariable_spatialS T d i j:=by
    have hr:0<T.F.r i j:=by unfold ActualSpatialCutoffFamily.r;positivity
    exact (thickening_subset_cthickening _ _).trans (cthickening_mono (by nlinarith [mul_pos hd hr]) _)
  have hActive i j:projectorVariable_spatialActive T i j⊆projectorVariable_spatialS T d i j:=
    subset_closure.trans (closure_subset_cthickening _ _)
  have hMeas i j:MeasurableSet (projectorVariable_spatialActive T i j):=by
    apply ((isCompact_unitSphere n).isClosed).measurableSet.inter
    exact (measurableSet_eq_fun (T.F.chi_measurable i j T.Lcpos) measurable_const).compl
  refine ⟨d,g,R,B,F,A,hd,hdSmall,hg,by dsimp[R];positivity,hB,hF,le_max_left _ _,?_⟩
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,hEnergy,?_⟩
  · intro i j
    exact ⟨(hMeas i j).union ((isCompact_unitSphere n).isClosed).measurableSet.compl,
      ((isCompact_unitSphere n).isClosed).measurableSet.inter isClosed_cthickening.measurableSet,isOpen_thickening⟩
  · intro i j hj
    have hr:0<T.F.r i j:=(T.F.scale i j hj).1
    apply LipschitzOnWith.of_dist_le_mul
    rw [Real.coe_toNNReal _ (div_nonneg (zero_le_one.trans (le_max_left _ _)) hr.le)]
    intro x hx y hy
    rw [Real.dist_eq]
    exact (((hχ T.cap_pos (T.cap_small.trans (by norm_num)) P T.G T.F
       (fun i hi=>T'.lower_Ddist i hi) (fun i hi=>T'.upper_Ddist i hi)
       i (hI i j hj) j hj).1 y hy x hx).1).trans
       (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right _ _) hr.le) dist_nonneg)
  · intro i j hj
    change closure (projectorVariable_spatialActive T i j)⊆profileFrameS T d i j
    exact (closure_subset_cthickening (d*T.F.r i j/2) _).trans
      (cthickening_subset_thickening' (mul_pos hd (T.F.scale i j hj).1)
        (by nlinarith [mul_pos hd (T.F.scale i j hj).1]) _)
  · intro i q
    apply (Finset.card_le_card (show (T.F.I i).filter (fun j=>q∈profileFrameS T d i j) ⊆
      (T.F.I i).filter (fun j=>q∈projectorVariable_spatialS T d i j) from ?_)).trans
      (projectorVariable_spatial_overlap T hd hdSmall i q)
    intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,hSsub i j (Finset.mem_filter.mp hj).2⟩
  · intro i j q hq
    by_contra h
    have hSphere:q∈unitSphere n:=by by_contra hS; exact hq (Or.inr hS)
    exact hq (Or.inl ⟨hSphere,h⟩)
  · intro i j hj x hx hxO y hy hyU
    have hxS: x∈unitSphere n:=(Q.hM i).2.2.1 x hx
    have hyS: y∈unitSphere n:=(Q.hM i).2.2.1 y hy
    have hyA:y∈projectorVariable_spatialActive T i j:=hyU.resolve_right (by simpa using hyS)
    by_contra h
    apply hxO
    refine ⟨hxS,mem_cthickening_of_dist_le x y _ _ ?_ ?_⟩
    · exact hyA
    · exact (lt_of_not_ge h).le.trans (by nlinarith [mul_pos hd (T.F.scale i j hj).1])
  · intro i j hj x s hs hsg
    let μ:=Q.area i
    have hμ:∀ᵐ q∂μ,q∈unitSphere n:=(Measure.ae_smul_measure
      (ae_restrict_mem (μ:=(μHE[n]:Measure V)) (Q.hM i).1.measurableSet) _).mono
      (fun q h=>(Q.hM i).2.2.1 q h)
    have he:μ.restrict (profileFrameU T i j)=μ.restrict (projectorVariable_spatialActive T i j):=by
      apply Measure.restrict_congr_set
      filter_upwards [hμ] with q hq
      simp [profileFrameU,hq]
    have hR (D:Set V)(hD:MeasurableSet D)
      (hDS:∀y∈D,y∈unitSphere n∧y∈projectorVariable_spatialS T d i j):
      μ.restrict D (ball x s)≤ENNReal.ofReal (R*P.σ i/T.F.r i j*s^n):=by
      apply root_wedge_restricted_ball_growth μ D hD s
      intro y hy
      have h:=hGrowth i j hj y (hDS y hy).2 (hDS y hy).1 (2*s) (by positivity) (by linarith)
      refine h.trans_eq ?_
      congr 1
      dsimp[R];rw[mul_pow];ring
    rw [he]
    exact ⟨hR _ (hMeas i j) (fun y hy=>⟨hy.1,hActive i j hy⟩),
      hR _ (((isCompact_unitSphere n).isClosed).measurableSet.inter isClosed_cthickening.measurableSet)
        (fun y hy=>hy)⟩
  · intro i j hj q hq
    exact hAone i j hj q hq.2 hq.1
  · intro i j hj q hq ha
    by_contra hnz
    have hs: q∈unitSphere n:=(Q.hM i).2.2.1 q hq
    exact ha (hAone i j hj q (hActive i j ⟨hs,hnz⟩) hs)
  · intro i j hj s q hq hs
    exact hGrad i j hj s q (hSsub i j hq) hs
end YauGap.Rotation
