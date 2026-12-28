module
public import YauGap.Rotation.ExponentialUniformKernel
public import YauGap.Rotation.ExponentialSphericalKernel
public import YauGap.Rotation.ExponentialRadialGreen

@[expose] public noncomputable section
open Set Metric MeasureTheory MeasureTheory.Measure Real
open scoped InnerProductSpace ENNReal
namespace YauGap.Rotation

variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
local notation "S" => sphere (0:F) 1
local notation "G" => orthogonalStabilizer (0:F)

/-- The actual unconditioned angular-density receiver, with only the ambient
short-ball normalization. Empty fibers contribute exactly zero. -/
def sphericalAngularReceiver (μ:Measure G) {y:S} (ν:Measure (orthogonalStabilizer (y:F)))
    (v:F) (t:ℝ) (x:S) (u z:F):ℝ:=
  (∫ U in sphericalShortFiber y v t x,
    (1-⟪u,stabilizerValue 0
      (sphericalRotationRepresentative y v x*stabilizerInclusion (y:F) U) z⟫_ℝ^2) ∂ν)/
      (μ (shortRotationBall F t)).toReal

theorem sphericalAngularReceiver_nonneg {μ:Measure G} {y:S}
    {ν:Measure (orthogonalStabilizer (y:F))} (v:F) (t:ℝ) (x:S)
    {u z:F} (hu:‖u‖=1) (hz:‖z‖=1):
    0≤sphericalAngularReceiver μ ν v t x u z:=by
  unfold sphericalAngularReceiver
  apply div_nonneg _ ENNReal.toReal_nonneg
  apply integral_nonneg
  intro U
  have H := abs_real_inner_le_norm u (stabilizerValue 0
      (sphericalRotationRepresentative y v x*stabilizerInclusion (y:F) U) z)
  rw [hu,one_mul,show ‖stabilizerValue 0
      (sphericalRotationRepresentative y v x*stabilizerInclusion (y:F) U) z‖=1 from
    (ContinuousLinearMap.norm_map_of_mem_unitary
      (sphericalRotationRepresentative y v x*stabilizerInclusion (y:F) U).1.property z).trans hz] at H
  change 0≤1-⟪u,stabilizerValue 0 (sphericalRotationRepresentative y v x*stabilizerInclusion (y:F) U) z⟫_ℝ^2
  nlinarith [abs_nonneg ⟪u,stabilizerValue 0
      (sphericalRotationRepresentative y v x*stabilizerInclusion (y:F) U) z⟫_ℝ,
      sq_abs ⟪u,stabilizerValue 0
      (sphericalRotationRepresentative y v x*stabilizerInclusion (y:F) U) z⟫_ℝ]

theorem sphericalAngularReceiver_eq_product {μ:Measure G} {y:S}
    {ν:Measure (orthogonalStabilizer (y:F))} [IsFiniteMeasure ν]
    (v:F) (t:ℝ) (x:S) (u z:F):
    sphericalAngularReceiver μ ν v t x u z=
      sphericalShortHaarKernel μ ν v t x*sphericalShortHaarAngle ν v t x u z:=by
  let E:=sphericalShortFiber y v t x
  let f (U:orthogonalStabilizer (y:F)):ℝ:=1-⟪u,stabilizerValue 0
      (sphericalRotationRepresentative y v x*stabilizerInclusion (y:F) U) z⟫_ℝ^2
  change (∫ U in E,f U∂ν)/(μ (shortRotationBall F t)).toReal=
    ((ν E).toReal/(μ (shortRotationBall F t)).toReal)*((∫ U in E,f U∂ν)/(ν E).toReal)
  by_cases hE:ν E=0
  · have h0:ν.restrict E=0:=restrict_eq_zero.mpr hE
    simp [h0,hE]
  · have hR:(ν E).toReal≠0:=ENNReal.toReal_ne_zero.mpr ⟨hE,measure_ne_top _ _⟩
    field_simp [hR]

/-- Joint measurability of the real density for fixed pole and arbitrary
measurable target, angular vectors. Needed before integrating the comparison. -/
theorem sphericalAngularReceiver_measurable {μ:Measure G} {y:S}
    {ν:Measure (orthogonalStabilizer (y:F))} [IsFiniteMeasure ν]
    (v:F) {t:ℝ} (hB:MeasurableSet (shortRotationBall F t)):
    Measurable (fun p:S×(F×F)=>sphericalAngularReceiver μ ν v t p.1 p.2.1 p.2.2):=by
  let E:=shortRotationBall F t
  let R (p:(S×(F×F))×orthogonalStabilizer (y:F)):G:=
    sphericalRotationRepresentative y v p.1.1*stabilizerInclusion (y:F) p.2
  have hR:Measurable R:=((measurable_sphericalRotationRepresentative y v).comp
    (measurable_fst.comp measurable_fst)).mul ((measurable_stabilizerInclusion (y:F)).comp measurable_snd)
  have hU:Measurable (fun p:(S×(F×F))×orthogonalStabilizer (y:F)=>
    stabilizerValue 0 (R p) p.1.2.2):=
    (show Continuous (fun p:(F→L[ℝ]F)×F=>p.1 p.2) from continuous_fst.clm_apply continuous_snd).measurable.comp
      (((isometry_stabilizerValue (0:F)).continuous.measurable.comp hR).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hF:Measurable (fun p:(S×(F×F))×orthogonalStabilizer (y:F)=>
    (1-⟪p.1.2.1,stabilizerValue 0 (R p) p.1.2.2⟫_ℝ^2)):=
    measurable_const.sub (((show Continuous (fun p:F×F=>⟪p.1,p.2⟫_ℝ) from
      continuous_fst.inner continuous_snd).measurable.comp
      ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk hU)).pow_const 2)
  have hS:MeasurableSet (R⁻¹' E):=hB.preimage hR
  have hM:Measurable fun p:(S×(F×F))×orthogonalStabilizer (y:F)=>
      (R⁻¹' E).indicator (fun p=>1-⟪p.1.2.1,stabilizerValue 0 (R p) p.1.2.2⟫_ℝ^2) p:=
    hF.indicator hS
  have H:Measurable (fun p:S×(F×F)=>∫ U,
      (R⁻¹' E).indicator (fun p=>1-⟪p.1.2.1,stabilizerValue 0 (R p) p.1.2.2⟫_ℝ^2) (p,U) ∂ν):=
    hM.stronglyMeasurable.integral_prod_right'.measurable
  have hEq (p:S×(F×F)) : (∫ U,
      (R⁻¹' E).indicator (fun p=>1-⟪p.1.2.1,stabilizerValue 0 (R p) p.1.2.2⟫_ℝ^2) (p,U) ∂ν) =
      ∫ U in sphericalShortFiber y v t p.1,
        (1-⟪p.2.1,stabilizerValue 0 (R (p,U)) p.2.2⟫_ℝ^2) ∂ν:=by
    have hFib : MeasurableSet (sphericalShortFiber y v t p.1):=
      hB.preimage (measurable_const.mul (measurable_stabilizerInclusion (y:F)))
    rw [←integral_indicator hFib]
    apply integral_congr_ae
    refine ae_of_all _ fun U=>?_
    rfl
  have he:(fun p:S×(F×F)=>sphericalAngularReceiver μ ν v t p.1 p.2.1 p.2.2)=
      (fun p=> (∫ U,(R⁻¹' E).indicator (fun p=>1-⟪p.1.2.1,stabilizerValue 0 (R p) p.1.2.2⟫_ℝ^2) (p,U) ∂ν)/
        (μ (shortRotationBall F t)).toReal):=by
    funext p
    rw [hEq]
    rfl
  rw [he]
  exact H.div_const _

/-- The true angular weighted numerator on all pairs, including exterior and
zero measure fibers, inherits the dimension-uniform pointwise comparison. -/
theorem sphericalAngularReceiver_lower (n:ℕ) (hn:2≤n):
    ∃ δ c:ℝ,0<δ ∧ 0<c ∧
      ∀ (b:OrthonormalBasis (Fin (n+2)) ℝ F) (y x:S) {v:F},
        ‖v‖=1→⟪(y:F),v⟫_ℝ=0→
        ∀ {μ:Measure G} [IsHaarMeasure μ] [IsProbabilityMeasure μ]
          {ν:Measure (orthogonalStabilizer (y:F))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
          {t:ℝ},0<t→t<δ→∀ u z:F,‖u‖=1→‖z‖=1→⟪(y:F),z⟫_ℝ=0→
          c*(edgeWeight n (sphericalRotationDistance y x/t)/t^(n+1))*
            (1-⟪u,planarTransport (y:F) (sphericalPlaneDirection y v x) z
                (sphericalRotationDistance y x)⟫_ℝ^2)≤
            sphericalAngularReceiver μ ν v t x u z:=by
  obtain ⟨δ,cK,CK,cA,CA,hδ,hcK,hCK,hcA,hCA,hCmp⟩:=sphericalShortHaarKernel_comparison n hn
  refine ⟨δ,cK*cA,hδ,mul_pos hcK hcA,?_⟩
  intro b y x v hv hyv μ _ _ ν _ _ t ht htδ u z hu hz hyz
  let l:=sphericalRotationDistance y x
  let W:=edgeWeight n (l/t)/t^(n+1)
  let θ:=1-⟪u,planarTransport (y:F) (sphericalPlaneDirection y v x) z l⟫_ℝ^2
  have hW:0≤W:=div_nonneg (edgeWeight_nonneg _ _) (pow_nonneg ht.le _)
  have hN:=sphericalAngularReceiver_nonneg (μ:=μ) (ν:=ν) v t x hu hz
  change (cK*cA)*W*θ≤_
  by_cases hlt:l<t
  · by_cases hθ:0≤θ
    · obtain ⟨hK,_,hA⟩:=hCmp b y x hv hyv (μ:=μ) (ν:=ν) ht htδ
      have hA':cA*(θ+t^2*(1-l/t))≤sphericalShortHaarAngle ν v t x u z:=
        (hA hlt u z hu hz hyz).1
      have hsmall:0≤t^2*(1-l/t):=mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((div_le_one ht).mpr hlt.le))
      have hθA:cA*θ≤sphericalShortHaarAngle ν v t x u z:=
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsmall) hcA.le).trans hA'
      rw [sphericalAngularReceiver_eq_product]
      have hK0:0≤sphericalShortHaarKernel μ ν v t x:=(mul_nonneg hcK.le hW).trans hK
      calc
        _=(cK*W)*(cA*θ):=by ring
        _≤_:=mul_le_mul hK hθA (mul_nonneg hcA.le hθ) hK0
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hcK.le hcA.le) hW)
        (le_of_not_ge hθ)).trans hN
  · have hn₀:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
    have he:edgeWeight n (l/t)=0:=by
      rw [edgeWeight,max_eq_right (sub_nonpos.mpr ((one_le_div ht).mpr (le_of_not_gt hlt))),
        Real.zero_rpow (show (n:ℝ)*(n+1)/4≠0 by positivity)]
    have hW0:W=0:=by simp [W,he]
    rw [hW0,mul_zero,zero_mul]
    exact hN

end YauGap.Rotation
