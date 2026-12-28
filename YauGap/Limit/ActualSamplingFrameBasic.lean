module
public import YauGap.Limit.ActualSamplingFrameFamily
public import YauGap.Rotation.ProjectorVariableActualSpatialGeometry
public import YauGap.Sampling.ActualSpatialCutoffOverlap

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling YauGap.Normalization YauGap.Frequency
namespace YauGap.Limit
variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G₀" => orthogonalStabilizer (0:V)

set_option maxHeartbeats 2500000

/-- The fixed finite family inherits the actual fourfold spatial
overlap. Repeating a spatial cutoff over the fixed profile list
only increases the mainpair's fixed-list constant. -/
theorem ActualSamplingFixedFamily.card_overlap
    (F:ActualSamplingFixedFamily n)(i:ℕ)(x:V)
    (h:((F.I i).filter (fun r=>F.χ i r x≠0)).card≤4):
    ((univ:Finset (F.Index i)).filter (fun j=>F.χ i j.1 x≠0)).card≤4*F.J.card:=by
  classical
  let A:Finset (F.Index i):=univ.filter (fun j=>F.χ i j.1 x≠0)
  let B:Finset ℤ:=(F.I i).filter (fun r=>F.χ i r x≠0)
  let f:↥A→↥B×↥F.J:=fun j=>⟨⟨j.val.1.val,mem_filter.mpr
    ⟨j.val.1.property,(mem_filter.mp j.property).2⟩⟩,j.val.2⟩
  have hf:Injective f:=by
    intro x y h
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun p:↥B×↥F.J=>p.1.val) h
    · exact congrArg (fun p:↥B×↥F.J=>p.2) h
  calc
    A.card=Fintype.card ↥A:=(Fintype.card_coe A).symm
    _≤Fintype.card (↥B×↥F.J):=Fintype.card_le_of_injective f hf
    _=B.card*F.J.card:=by rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe]
    _≤_:=Nat.mul_le_mul_right _ h

/-- True all-index positive trace band from the actual spatial value
gate. Earlier empty scale lists are included. -/
theorem actualSamplingFrame_band {P:SelectedPhysicalData M hM}{hn:2≤n}
    (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(r:ℤ)(hr:r∈T.F.I i)
    {x:V}(hx:x∈(P.filtered (by omega :0<n)).M i)(hχ:T.F.chi i r x≠0):
    (P.filtered (by omega :0<n)).f i x∈Icc (1/4:ℝ) 4:=by
  have hi:T.G.N ≤ i:=by
    by_contra h
    simp [ActualSpatialCutoffFamily.I,h] at hr
  let Q:=P.filtered (by omega :0<n)
  let U:=(Q.B i).value
  let H:=(T.G.H i).A.value
  let Z:=(T.G.D i hi).Z.value
  have he:T.F.chi i r x=actualSpatialChi T.K T.δ (U x) (H x) (Z x) (T.F.t i x) r:=by
    simp only [ActualSpatialCutoffFamily.chi,dite_eq_left hi]
    rfl
  have hA:=actualSpatialChi_margin (show actualSpatialChi T.K T.δ (U x) (H x) (Z x) (T.F.t i x) r≠0 by rwa [←he])
  have hBand: (1/4:ℝ)<U x∧U x<4:=
    ⟨((actualSpatialScores_outer T.Kpos T.δpos).mp (fun j=>(hA.1 j).trans (by norm_num))).1,
     ((actualSpatialScores_outer T.Kpos T.δpos).mp (fun j=>(hA.1 j).trans (by norm_num))).2.1⟩
  have hU:U x=Q.f i x:=(Q.B i).eqOn_value hx
  rw [hU] at hBand
  exact ⟨hBand.1.le,hBand.2.le⟩

/-- A uniform pointwise bound valid eventually also gives a finite
all-index bound, since each actual compact profile has the genuine
fixed-surface smooth value approximation and there are only finitely
many exceptional indices. -/
theorem ActualSamplingFixedFamily.all_size_of_eventual (F:ActualSamplingFixedFamily n)
    {B:ℝ}(hB:0≤B)
    (h:∀ᶠ i in atTop,∀j:F.Index i,∀x∈F.Q.M i,F.χ i j.1 x≠0→|F.coefficient i j x|≤B):
    ∃C:ℝ,0≤C∧∀i,∀j:F.Index i,∀x∈F.Q.M i,F.χ i j.1 x≠0→|F.coefficient i j x|≤C:=by
  obtain ⟨N,hN⟩:=eventually_atTop.mp h
  let A(i:ℕ):ℝ:=∑j:F.Index i,(F.data i j).B
  have hA(i:ℕ):0≤A i:=sum_nonneg fun j _=>(F.data i j).nonneg
  let C:=max B (∑i∈range N,A i)
  refine ⟨C,hB.trans (le_max_left _ _),?_⟩
  intro i j x hx hχ
  by_cases hi:N ≤ i
  · exact (hN i hi j x hx hχ).trans (le_max_left _ _)
  · have hS:x∈unitSphere n:=(F.Q.hM i).2.2.1 x hx
    have hval:|F.coefficient i j x|≤(F.data i j).B:=by
      rw [←Real.norm_eq_abs]
      exact le_of_tendsto ((F.data i j).value_limit x hS).norm
        (Eventually.of_forall fun k=>(F.data i j).value_bound k x hS)
    have hval' : (F.data i j).B≤A i:=single_le_sum
      (fun j _=>(F.data i j).nonneg) (mem_univ j)
    have hAi:A i≤∑i∈range N,A i:=single_le_sum (fun i _=>hA i) (mem_range.mpr (lt_of_not_ge hi))
    exact (hval.trans (hval'.trans hAi)).trans (le_max_right _ _)

/-- Actual fixed-list unrotated convergence and both intrinsic
cutoff budgets from the original selected frame and contact
Caccioppoli. Constants here may depend on the fixed list. -/
theorem actualSamplingFrame_basic
    {P:SelectedPhysicalData M hM}{hn:2≤n}(T:ActualSelectedSamplingFrame P hn)
    {μ:Measure G₀}{a:S}{ν:Measure (orthogonalStabilizer (a:V))}{w:V}
    (D:ActualSelectedSamplingKernelData T μ ν w)
    (b:ℝ)(hb:0<b)(hbb:b≤D.b₀)
    (J:Finset ℝ)(φ:ℝ→ℝ→ℝ)
    (hφ:∀m∈J,ContDiff ℝ ∞ (φ m)∧HasCompactSupport (φ m)∧∀u,0≤φ m u)
    (hSq:∀u,∑m∈J,φ m u^2≤1):
    let F:=D.family b hb hbb J φ hφ hSq
    (∀i x,((univ:Finset (F.Index i)).filter (fun j=>F.χ i j.1 x≠0)).card≤4*J.card)∧
    (∀i,∀x∈F.Q.M i,∀j:F.Index i,F.χ i j.1 x≠0→F.Q.f i x∈Icc (1/4:ℝ) 4)∧
    Tendsto (fun i=>actualProfileSamplingUnrotated F.Q F.I F.χ F.J F.φ i-
      actualProfileSamplingLHS F.Q F.I F.χ F.J F.φ i) atTop (𝓝 0)∧
    ∃B:ℝ,0≤B∧
      (∀ᶠ i in atTop,∑j:F.Index i,∫x,‖intrinsicTraceGradient (F.Q.M i) (F.χ i j.1) x‖^2∂F.Q.area i≤B)∧
      ∀ᶠ i in atTop,∑j:F.Index i,∫x,(F.χ i j.1 x)^2∂F.Q.area i≤B:=by
  let F:=D.family b hb hbb J φ hφ hSq
  let Q:=F.Q
  let T':=projectorVariable_frameContact T
  obtain ⟨A,hA,hMass⟩:=T.F.actualSpatial_family_mass T.Kpos T.δpos T.Bnonneg T.Lcpos
  obtain ⟨W,hW,hEnergy⟩:=T'.actualSpatial_contact_family_energy hn T.a_pos T.Kpos T.δpos
    T.cap_pos T.εpos T.Lcpos (by linarith [T.Λone]) T.Bnonneg
  obtain ⟨L,hL,hp,hq,hpL,hqL⟩:=actualProduct_fixed_profile_constants (fun j:↥J=>φ j)
    (fun j=>(hφ j j.property).1) (fun j=>(hφ j j.property).2.1)
  have hProfile(m:ℝ)(hm:m∈J)(v u:ℝ):|φ m v-φ m u|≤L*|v-u|:=by
    simpa only [Real.norm_eq_abs] using
      (Convex.norm_image_sub_le_of_norm_deriv_le (s:=(univ:Set ℝ))
        (fun u _=>(hφ m hm).1.differentiable (by simp) u)
        (fun u _=>by simpa only [Real.norm_eq_abs] using hp ⟨m,hm⟩ u)
        convex_univ (mem_univ u) (mem_univ v))
  have hOver(i:ℕ)(x:V):(∑r∈F.I i,F.χ i r x)≤4:=by
    classical
    let U:Finset ℤ:=(F.I i).filter (fun r=>F.χ i r x≠0)
    have he:(∑r∈F.I i,F.χ i r x)=(∑r∈U,F.χ i r x):=by
      rw [sum_subset (show U⊆F.I i from filter_subset _ _) (fun r hr hr'=>by
        by_contra h;exact hr' (mem_filter.mpr ⟨hr,h⟩))]
    rw [he]
    have hU:U.card≤4:=(T.F.actualSpatial_family_overlap i x).2
    calc
      _≤∑r∈U,(1:ℝ):=sum_le_sum (fun r hr=>(T.F.chi_range i r x).2)
      _=(U.card:ℝ):=by simp
      _≤4:=by exact_mod_cast hU
  change _∧_∧_∧_
  refine ⟨fun i x=>F.card_overlap i x (T.F.actualSpatial_family_overlap i x).2,?_,?_,?_⟩
  · intro i x hx j hχ
    exact actualSamplingFrame_band T i j.1 j.1.property hx hχ
  · exact actualSampling_unrotated_selected P (by omega) F.I F.χ F.J F.φ
      hA.le (by norm_num) hL
      (Eventually.of_forall fun i r hr=>⟨F.χ_measurable i r hr,F.χ_range i r hr⟩)
      (hMass.mono fun i hi=>hi.1) (Eventually.of_forall fun i x _=>hOver i x)
      (fun m hm=>(hφ m hm).1.continuous)
      (fun m hm u=>F.profile_range ⟨m,hm⟩ u) hProfile
  · let B:ℝ:=(J.card:ℝ)*(W+A)
    refine ⟨B,by dsimp[B];positivity,?_,?_⟩
    · filter_upwards [eventually_ge_atTop T.G.N] with i hi
      have he:=F.index_sum i (fun r _=>∫x,‖intrinsicTraceGradient (Q.M i) (F.χ i r) x‖^2∂Q.area i)
      change (∑j:F.Index i,∫x,‖intrinsicTraceGradient (Q.M i) (F.χ i j.1) x‖^2∂Q.area i)≤B
      rw [he]
      simp only [sum_const,nsmul_eq_mul,←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hEnergy i hi).2.1.trans (le_add_of_nonneg_right hA.le)) (Nat.cast_nonneg _)
    · filter_upwards [hMass] with i hi
      letI:IsFiniteMeasure (Q.area i):=Q.area_finite i
      have hI(r:ℤ)(hr:r∈F.I i):Integrable (F.χ i r) (Q.area i):=Integrable.of_bound
        (F.χ_measurable i r hr).aestronglyMeasurable 1 (ae_of_all _ fun x=>by
          rw [Real.norm_of_nonneg (F.χ_range i r hr x).1];exact (F.χ_range i r hr x).2)
      have hII(r:ℤ)(hr:r∈F.I i):Integrable (fun x=>(F.χ i r x)^2) (Q.area i):=
        Integrable.of_bound ((F.χ_measurable i r hr).pow_const 2).aestronglyMeasurable 1 (ae_of_all _ fun x=>by
          change ‖(F.χ i r x)^2‖≤1
          rw [norm_pow,Real.norm_of_nonneg (F.χ_range i r hr x).1]
          exact pow_le_one₀ (F.χ_range i r hr x).1 (F.χ_range i r hr x).2)
      have hSq:(∑r∈F.I i,∫x,(F.χ i r x)^2∂Q.area i)≤A:=by
        refine (sum_le_sum fun r hr=>integral_mono_ae (hII r hr) (hI r hr)
          (ae_of_all _ fun x=>by change (F.χ i r x)^2≤F.χ i r x
                                 nlinarith only [mul_le_mul_of_nonneg_left (F.χ_range i r hr x).2 (F.χ_range i r hr x).1])).trans hi.1
      have he:=F.index_sum i (fun r _=>∫x,(F.χ i r x)^2∂Q.area i)
      change (∑j:F.Index i,∫x,(F.χ i j.1 x)^2∂Q.area i)≤B
      rw [he]
      simp only [sum_const,nsmul_eq_mul,←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hSq.trans (le_add_of_nonneg_left hW.le)) (Nat.cast_nonneg _)

end YauGap.Limit
