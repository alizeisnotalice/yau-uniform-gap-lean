module
public import YauGap.Rotation.ProfileTangentialDualFramePatch
public import YauGap.Rotation.IncrementGroupedActualVolume
public import YauGap.Rotation.ProjectorVariableActualProfileBounds
public import YauGap.Sampling.LocalGreenLocalValueSurfaceVolume

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric Finset
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation YauGap.Spectral
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2≤n}

/-- Actual ambient-center spherical ball bound, not restricted to a
center on the sphere. Doubling the radius changes only n. -/
theorem profileFrame_sphereBall_growth (n:ℕ):
    ∃ Vc:ℝ,0<Vc∧∀ x:LocalAmbient n,∀ s:ℝ,0<s→s≤1/2→
      sphereVolume n (ball x s)≤ENNReal.ofReal (Vc*s^(n+1)):=by
  obtain ⟨K,hK,hB⟩:=localChord_sphereVolume_growth n
  refine ⟨2^(n+1)*K,by positivity,?_⟩
  intro x s hs hs1
  have hμ: (sphereVolume n).restrict (unitSphere n)=sphereVolume n:=Measure.restrict_restrict_of_subset Subset.rfl
  rw [←hμ]
  apply root_wedge_restricted_ball_growth _ _ (isCompact_unitSphere n).measurableSet s
  intro y hy
  exact (measure_mono ball_subset_closedBall).trans ((hB y hy (2*s) (by positivity) (by linarith)).trans_eq (by congr 1;rw[mul_pow];ring))

/-- Uniform finite-profile bounds, with derivative constants allowed
to depend on the finite list; only the vanishing term uses them. -/
theorem profileFrame_profileConstants {ι:Type*}[Fintype ι](Φ:ι→ℝ→ℝ)
    (hΦ:∀m,ContDiff ℝ ∞ (Φ m))(hC:∀m,HasCompactSupport (Φ m)):
    ∃ L L':ι→ℝ≥0,∃ C:ℝ,0<C∧
      (∀m,LipschitzWith (L m) (deriv (Φ m)))∧
      (∀m,LipschitzWith (L' m) (deriv (deriv (Φ m))))∧
      (∀m s,‖deriv (deriv (Φ m)) s‖≤(L m:ℝ))∧
      (∀m,(L m:ℝ)≤C)∧(∀m s,|deriv (Φ m) s|≤C):=by
  choose L L' hL hL' hD using fun m=>projectorVariable_profile_bounds
    (ContDiff.deriv' (by simpa using hΦ m)) (hC m).deriv
  choose B hB using fun m=>(ContDiff.deriv' (by simpa using hΦ m) :ContDiff ℝ ∞ (deriv (Φ m))).continuous.bounded_above_of_compact_support (hC m).deriv
  let C:=1+(∑m:ι,((L m:ℝ)+max 0 (B m)))
  have h0 m:0≤(L m:ℝ)+max 0 (B m):=by positivity
  refine ⟨L,L',C,by dsimp[C];linarith [Finset.sum_nonneg (s:=Finset.univ) (fun m _=>h0 m)],hL,hL',hD,?_,?_⟩
  · intro m
    have h:=single_le_sum (fun k (_:k∈Finset.univ)=>h0 k) (Finset.mem_univ m)
    dsimp[C];linarith [le_max_left 0 (B m)]
  · intro m s
    have h:=single_le_sum (fun k (_:k∈Finset.univ)=>h0 k) (Finset.mem_univ m)
    have hm:=hB m s
    rw[Real.norm_eq_abs] at hm
    dsimp[C];linarith [le_max_right 0 (B m),(L m).coe_nonneg]

/-- True band energy controls the finite-profile derivative term using
the actual cutoff square sum ≤4. It need not control all gradients
globally; the cutoff support is inside the enlarged band. -/
theorem profileFrame_derivative_budget (T:ActualSelectedSamplingFrame P hn)
    (d:ℝ){F:ℝ}(hF:0≤F)
    (hEnergy:∀i,(∫q in ⋃j∈T.F.I i,projectorVariable_spatialS T d i j,
      ‖surfaceGradient ((P.filtered (show 0<n by omega)).M i) ((P.filtered (show 0<n by omega)).f i) q‖^2∂
      (P.filtered (show 0<n by omega)).area i)≤F)
    {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ)(hΦ:∀m,ContDiff ℝ ∞ (Φ m))
    {C:ℝ}(hC:0≤C)(hBound:∀m s,|deriv (Φ m) s|≤C):
    let Q:=P.filtered (show 0<n by omega)
    ∀i,(∑j∈T.F.I i,∑m∈J,∫q,‖(deriv (Φ m) (Q.f i q)*T.F.chi i j q)•surfaceGradient (Q.M i) (Q.f i) q‖^2∂
      (Q.area i).restrict (profileFrameU T i j))≤4*C^2*(J.card:ℝ)*F:=by
  intro Q i
  let μ:=Q.area i
  let I:=T.F.I i
  let U:=profileFrameU T i
  let S:=⋃ j∈I,projectorVariable_spatialS T d i j
  let w:=fun q=>‖surfaceGradient (Q.M i) (Q.f i) q‖^2
  let H:=fun j m q=>‖(deriv (Φ m) (Q.f i q)*T.F.chi i j q)•surfaceGradient (Q.M i) (Q.f i) q‖^2
  have hwi:Integrable w μ:=((memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))).smul_measure ENNReal.ofReal_ne_top).integrable_norm_pow (by decide)
  have hμ:∀ᵐ q∂μ,q∈Q.M i:=Measure.ae_smul_measure (ae_restrict_mem (μ:=(μHE[n]:Measure V)) (Q.hM i).1.measurableSet) _
  have hSm:MeasurableSet S:=MeasurableSet.biUnion I.countable_toSet (fun j hj=>isClosed_cthickening.measurableSet)
  have hH (j:ℤ)(m:ι)(q:V):H j m q≤C^2*(T.F.chi i j q)^2*w q:=by
    dsimp[H,w]
    simp only [norm_smul,Real.norm_eq_abs,abs_mul,mul_pow,sq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by rw[←sq_abs (deriv (Φ m) (Q.f i q))];exact pow_le_pow_left₀ (abs_nonneg _) (hBound m _) 2)
      (sq_nonneg _)) (sq_nonneg _)
  have hHi j m:Integrable (H j m) μ:=by
    apply (hwi.const_mul (C^2)).mono'
    · exact (((((measurable_deriv (Φ m)).comp (Q.hf i).continuous.measurable).mul
        (T.F.chi_measurable i j T.Lcpos)).smul (profileSurfaceGradient_measurable (Q.hM i) ((Q.hf i).of_le (by simp)))).norm.pow_const 2).aestronglyMeasurable
    · apply ae_of_all
      intro q
      rw[Real.norm_of_nonneg (sq_nonneg _)]
      exact (hH j m q).trans (by
        have hχ:(T.F.chi i j q)^2≤1:=by simpa using pow_le_pow_left₀ (T.F.chi_range i j q).1 (T.F.chi_range i j q).2 2
        calc
          _≤C^2*1*w q:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hχ (sq_nonneg C)) (sq_nonneg _)
          _=_:=by ring)
  have hPoint:∀ᵐ q∂μ,(∑j∈I,∑m∈J,H j m q)≤S.indicator (fun q=>4*C^2*(J.card:ℝ)*w q) q:=by
    filter_upwards[hμ] with q hq
    by_cases hqS:q∈S
    · rw[indicator_of_mem hqS]
      calc
        _≤∑j∈I,∑m∈J,C^2*(T.F.chi i j q)^2*w q:=sum_le_sum (fun j _=>sum_le_sum (fun m _=>hH j m q))
        _=C^2*(J.card:ℝ)*w q*(∑j∈I,(T.F.chi i j q)^2):=by rw [Finset.mul_sum];apply sum_congr rfl;intro j hj;simp only [sum_const,nsmul_eq_mul];ring
        _≤_:=by
          have hh:=mul_le_mul_of_nonneg_left (increment_actual_cutoff_sq_sum T.F i q) (show 0≤C^2*(J.card:ℝ)*w q by dsimp[w];positivity)
          dsimp[I] at *;nlinarith only [hh]
    · rw[indicator_of_notMem hqS]
      have hzero j (hj:j∈I):T.F.chi i j q=0:=by
        by_contra h
        apply hqS
        apply mem_iUnion.mpr
        refine ⟨j,mem_iUnion.mpr ⟨hj,?_⟩⟩
        exact subset_closure.trans (closure_subset_cthickening _ _) (show q∈projectorVariable_spatialActive T i j from ⟨(Q.hM i).2.2.1 q hq,h⟩)
      exact sum_nonpos fun j hj=>sum_nonpos fun m hm=>by simp [H,hzero j hj]
  calc
    _≤∑ j∈I,∑m∈J,∫q,H j m q∂μ:=sum_le_sum fun j hj=>sum_le_sum fun m hm=>
      by simpa only [setIntegral_univ] using setIntegral_mono_set (s:=U j) (t:=Set.univ) (hHi j m).integrableOn (Eventually.of_forall fun _=>sq_nonneg _) (Eventually.of_forall fun _ _=>mem_univ _)
    _=∫q,∑j∈I,∑m∈J,H j m q∂μ:=by rw[integral_finsetSum I (fun j _=>integrable_finsetSum J (fun m _=>hHi j m))];apply sum_congr rfl;intro j hj;rw[integral_finsetSum J (fun m _=>hHi j m)]
    _≤∫q,S.indicator (fun q=>4*C^2*(J.card:ℝ)*w q) q∂μ:=
      integral_mono_ae (integrable_finsetSum I (fun j _=>integrable_finsetSum J (fun m _=>hHi j m)))
        ((hwi.const_mul _).indicator hSm) hPoint
    _≤_:=by
      rw[integral_indicator hSm,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hEnergy i) (by positivity)
end YauGap.Rotation
