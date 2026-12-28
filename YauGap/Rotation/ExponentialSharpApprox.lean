module

public import YauGap.Rotation.ExponentialBallInversion
public import YauGap.Rotation.ExponentialGreenHaarAverage
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Calculus.FDeriv.Star

@[expose] public noncomputable section

open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology
open YauGap.Geometry

namespace YauGap.Rotation

/-- Smooth cutoffs which are identically one on the closed set itself:
the convergence therefore includes every boundary point, not just Haar-a.e.
points. This is essential for the conditional fiber measures. -/
theorem exists_closed_smooth_indicator_approx {A:Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B:Set A) (hB:IsClosed B) (hBn:B.Nonempty) :
    ∃ f:ℕ→A→ℝ,(∀ i,ContDiff ℝ ∞ (f i)) ∧
      (∀ i x,f i x∈Icc 0 1) ∧
      (∀ i x,x∈B→f i x=1) ∧
      (∀ (i:ℕ) x,(1:ℝ)/((i:ℝ)+1)≤ infDist x B →f i x=0) ∧
      ∀ x,Tendsto (fun i=>f i x) atTop (𝓝 (B.indicator (fun _=>(1:ℝ)) x)) := by
  let U (i:ℕ) := {x:A|infDist x B<(1:ℝ)/((i:ℝ)+1)}
  have hU (i:ℕ) : IsOpen (U i) := isOpen_lt (continuous_infDist_pt B) continuous_const
  have hBU (i:ℕ) : B⊆U i := by
    intro x hx
    change infDist x B < _
    rw [infDist_zero_of_mem hx]
    positivity
  have hFn (i:ℕ) := exists_contDiff_support_eq_eq_one_iff (n:=(⊤:ℕ∞)) (hU i) hB (hBU i)
  choose f hf hb hs he using hFn
  have hF (i:ℕ) (x:A) (hx:x∈B) : f i x=1 := (he i x).mp hx
  have hz (i:ℕ) (x:A) (hx:(1:ℝ)/((i:ℝ)+1)≤ infDist x B) : f i x=0 := by
    apply notMem_support.mp
    rw [hs i]
    exact not_lt.mpr hx
  refine ⟨f,hf,fun i x=>hb i ⟨x,rfl⟩,hF,hz,fun x=>?_⟩
  by_cases hx:x∈B
  · rw [indicator_of_mem hx]
    simpa only [hF _ _ hx] using (tendsto_const_nhds : Tendsto (fun _:ℕ=>(1:ℝ)) atTop (𝓝 1))
  · rw [indicator_of_notMem hx]
    have hp := (hB.notMem_iff_infDist_pos hBn).mp hx
    have hsmall : ∀ᶠ i:ℕ in atTop,(1:ℝ)/((i:ℝ)+1)< infDist x B :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).eventually (gt_mem_nhds hp)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsmall] with i hi
    exact (hz i x hi.le).symm

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "A" => (V→L[ℝ]V)
local notation "G" => orthogonalStabilizer (0:V)

/-- The exact sharp density with respect to unnormalized Haar, here
on the given Haar probability. Its zero/one membership is that of the
closed short rotation ball. -/
def sharpShortHaarDensity (μ:Measure G) (t:ℝ) : G→ℝ :=
  (shortRotationBall V t).indicator (fun _=>((μ (shortRotationBall V t)).toReal)⁻¹)

/-- Actual smooth ambient densities on the real CLM space. Their
restriction to G is inverse-symmetric, probability normalized, and
converges pointwise even at the sharp ball boundary. The ambient
uniform bound is exactly reciprocal sharp mass. -/
structure SharpShortHaarApprox (μ:Measure G) (t:ℝ) where
  ball_measurable : MeasurableSet (shortRotationBall V t)
  ball_mass_pos : 0 < (μ (shortRotationBall V t)).toReal
  density : ℕ→A→ℝ
  density_smooth : ∀ i,ContDiff ℝ ∞ (density i)
  density_nonneg : ∀ i U,0≤density i U
  density_bound : ∀ i U,density i U≤((μ (shortRotationBall V t)).toReal)⁻¹
  density_symm : ∀ i (U:G),density i (stabilizerValue 0 U⁻¹)=density i (stabilizerValue 0 U)
  density_mass : ∀ i,(∫ U:G,density i (stabilizerValue 0 U) ∂μ)=1
  density_limit : ∀ U:G,Tendsto (fun i=>density i (stabilizerValue 0 U)) atTop (𝓝 (sharpShortHaarDensity μ t U))

/-- Construct the true symmetric smooth sharp approximants for every
sufficiently short positive radius, using the genuine rotation
exponential chart and actual Haar normalizing mass. -/
theorem exists_sharpShortHaarApprox (μ:Measure G)
    [IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    ∃ δ:ℝ,0<δ ∧ ∀ t:ℝ,0<t→t<δ→Nonempty (SharpShortHaarApprox μ t) := by
  let b := (EuclideanSpace.basisFun (Fin (n+2)) ℝ)
  obtain ⟨δ₁,hδ₁,hBall⟩ := exists_shortRotationBall_eq_exp_image b
  obtain ⟨δ₂,hδ₂,hInv⟩ := shortRotationBall_inv b
  obtain ⟨δ₃,c,C,hδ₃,hc,hC,hMass⟩ := shortRotationBall_haar_mass n b (μ:=μ)
  refine ⟨min δ₁ (min δ₂ δ₃),lt_min hδ₁ (lt_min hδ₂ hδ₃),fun t ht hδ=>?_⟩
  have h₁ := hδ.trans_le (min_le_left _ _)
  have h₂ := hδ.trans_le ((min_le_right _ _).trans (min_le_left δ₂ δ₃))
  have h₃ := hδ.trans_le ((min_le_right _ _).trans (min_le_right δ₂ δ₃))
  let B := shortRotationBall V t
  let T := stabilizerValue (0:V) '' B
  have hBc : IsCompact B := by
    rw [show B=shortRotationBall V t from rfl,hBall t ht.le h₁]
    exact (isCompact_closedBall _ _).image (continuous_stabilizerExp b 0)
  have hT : IsClosed T := (hBc.image (isometry_stabilizerValue (0:V)).continuous).isClosed
  have hBm : MeasurableSet B := (hMass t ht h₃).1
  have hm : 0<(μ B).toReal := (mul_pos hc (pow_pos ht _)).trans_le (hMass t ht h₃).2.1
  have hBn : B.Nonempty := by
    rw [show B=shortRotationBall V t from rfl,hBall t ht.le h₁]
    exact ⟨stabilizerExp b 0 0,0,mem_closedBall_self ht.le,rfl⟩
  obtain ⟨f,hf,hfB,hfOne,hfZero,hfLim⟩ := exists_closed_smooth_indicator_approx T hT (hBn.image _)
  let g (i:ℕ) (U:A) := (f i U+f i (star U))/2
  have hg (i:ℕ) : ContDiff ℝ ∞ (g i) := by
    have hStar : ContDiff ℝ ∞ (star:A→A) := (starL' ℝ : A ≃L[ℝ] A).contDiff
    exact ((hf i).add ((hf i).comp hStar)).div_const 2
  have hgB (i:ℕ) (U:A) : g i U∈Icc 0 1 := by
    have h := hfB i U
    have h' := hfB i (star U)
    exact ⟨by dsimp [g];linarith [h.1,h'.1],by dsimp [g];linarith [h.2,h'.2]⟩
  have hVU (U:G) : stabilizerValue (0:V) U∈T ↔ U∈B := by
    constructor
    · rintro ⟨R,hR,hRU⟩
      exact (isometry_stabilizerValue (0:V)).injective hRU ▸ hR
    · exact fun h=>⟨U,h,rfl⟩
  have hIB (U:G) : U⁻¹∈B ↔ U∈B := by
    change U∈(Inv.inv:G→G)⁻¹' shortRotationBall V t ↔ U∈shortRotationBall V t
    rw [hInv t ht.le h₂]
  have hgOne (i:ℕ) (U:G) (hU:U∈B) : g i (stabilizerValue 0 U)=1 := by
    dsimp only [g]
    change (f i (stabilizerValue 0 U)+f i (stabilizerValue 0 U⁻¹))/2=1
    rw [hfOne i _ ((hVU U).2 hU),hfOne i _ ((hVU U⁻¹).2 ((hIB U).2 hU))]
    norm_num
  have hgSym (i:ℕ) (U:G) : g i (stabilizerValue 0 U⁻¹)=g i (stabilizerValue 0 U) := by
    dsimp only [g]
    change (f i (star (stabilizerValue 0 U))+f i (star (star (stabilizerValue 0 U))))/2=_
    rw [star_star,add_comm]
  have hTarget (U:G) : T.indicator (fun _=>(1:ℝ)) (stabilizerValue 0 U)=B.indicator (fun _=>(1:ℝ)) U := by
    by_cases hU:U∈B
    · rw [indicator_of_mem ((hVU U).2 hU),indicator_of_mem hU]
    · rw [indicator_of_notMem (fun h=>hU ((hVU U).1 h)),indicator_of_notMem hU]
  have hTargetInv (U:G) : B.indicator (fun _=>(1:ℝ)) U⁻¹=B.indicator (fun _=>(1:ℝ)) U := by
    by_cases hU:U∈B
    · rw [indicator_of_mem ((hIB U).2 hU),indicator_of_mem hU]
    · rw [indicator_of_notMem (fun h=>hU ((hIB U).1 h)),indicator_of_notMem hU]
  have hgLim (U:G) : Tendsto (fun i=>g i (stabilizerValue 0 U)) atTop (𝓝 (B.indicator (fun _=>(1:ℝ)) U)) := by
    have hA := hfLim (stabilizerValue 0 U)
    have hA' := hfLim (stabilizerValue 0 U⁻¹)
    rw [hTarget U] at hA
    rw [hTarget U⁻¹,hTargetInv U] at hA'
    have h := (hA.add hA').div_const 2
    convert h using 1
    · rfl
    · ring
  let z i := ∫ U:G,g i (stabilizerValue 0 U) ∂μ
  have hgI (i:ℕ) : Integrable (fun U:G=>g i (stabilizerValue 0 U)) μ := by
    apply (integrable_const (1:ℝ)).mono' (((hg i).continuous.comp (isometry_stabilizerValue (0:V)).continuous).aestronglyMeasurable)
    exact ae_of_all _ fun U=>by change ‖g i (stabilizerValue 0 U)‖≤1; rw [Real.norm_eq_abs,abs_of_nonneg (hgB i _).1];exact (hgB i _).2
  have hIndicator : (∫ U:G,B.indicator (fun _=>(1:ℝ)) U ∂μ)=(μ B).toReal := by
    rw [integral_indicator hBm,integral_const,smul_eq_mul,measureReal_def,Measure.restrict_apply_univ,mul_one]
  have hzLower (i:ℕ) : (μ B).toReal≤z i := by
    rw [←hIndicator]
    exact integral_mono ((integrable_const (1:ℝ)).indicator hBm) (hgI i) (fun U=>by
      by_cases hU:U∈B
      · rw [indicator_of_mem hU,hgOne i U hU]
      · rw [indicator_of_notMem hU];exact (hgB i _).1)
  have hzP (i:ℕ) : 0<z i := hm.trans_le (hzLower i)
  have hzLim : Tendsto z atTop (𝓝 ((μ B).toReal)) := by
    rw [←hIndicator]
    apply tendsto_integral_of_dominated_convergence (fun _=> (1:ℝ))
    · exact fun i=>(hgI i).aestronglyMeasurable
    · exact integrable_const _
    · exact fun i=>ae_of_all _ fun U=>by change ‖g i (stabilizerValue 0 U)‖≤1; rw [Real.norm_eq_abs,abs_of_nonneg (hgB i _).1];exact (hgB i _).2
    · exact ae_of_all _ hgLim
  let ρ i U := g i U/z i
  refine ⟨⟨hBm,hm,ρ,fun i=>(hg i).div_const _,fun i U=>div_nonneg (hgB i U).1 (hzP i).le,
    fun i U=>?_,fun i U=>?_,fun i=>?_,fun U=>?_⟩⟩
  · change g i U/z i≤((μ B).toReal)⁻¹
    exact (div_le_div_of_nonneg_right (hgB i U).2 (hzP i).le).trans
      (by rw [one_div]; exact inv_anti₀ hm (hzLower i))
  · dsimp only [ρ]
    rw [hgSym i U]
  · change (∫ U:G,g i (stabilizerValue 0 U)/z i ∂μ)=1
    rw [integral_div]
    exact div_self (hzP i).ne'
  · have h := (hgLim U).div hzLim hm.ne'
    have he : sharpShortHaarDensity μ t U=B.indicator (fun _=>(1:ℝ)) U/(μ B).toReal := by
      unfold sharpShortHaarDensity
      by_cases hU:U∈B
      · rw [show shortRotationBall V t=B from rfl,indicator_of_mem hU,indicator_of_mem hU,one_div]
      · rw [show shortRotationBall V t=B from rfl,indicator_of_notMem hU,indicator_of_notMem hU,zero_div]
    rw [he]
    exact h

end YauGap.Rotation
