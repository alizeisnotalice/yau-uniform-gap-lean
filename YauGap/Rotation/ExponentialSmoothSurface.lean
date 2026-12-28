module
public import YauGap.Rotation.ExponentialSmoothReceiver
public import YauGap.Rotation.ExponentialAngularGauge

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "B" => V→L[ℝ]V

variable {E H:Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Genuine change of fiber representative under an arbitrary rotation
sending x₀ to x. The source-side gauge stays fixed. -/
theorem gaugeRotation_translate {a:S} {w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (y x₀ x:S)(R:G)(hR:rotationEvaluation x₀ R=x)
    {ν:Measure (orthogonalStabilizer (a:V))} [IsHaarMeasure ν]
    {F:G→H}(hF:StronglyMeasurable F):
    (∫ U,F (gaugeRotation a w y x U)∂ν)=
      ∫ U,F (R*gaugeRotation a w y x₀ U)∂ν:=by
  let Rx:=sphericalRotationRepresentative a w x
  let R₀:=sphericalRotationRepresentative a w x₀
  let Ry:=sphericalRotationRepresentative a w y
  let Qg:=(R*R₀)⁻¹*Rx
  have hRx:rotationEvaluation a Rx=x:=rotationEvaluation_sphericalRotationRepresentative a hw haw x
  have hR₀:rotationEvaluation a R₀=x₀:=rotationEvaluation_sphericalRotationRepresentative a hw haw x₀
  have hQ:rotationEvaluation a Qg=a:=by
    have hRR:rotationEvaluation a (R*R₀)=x:=by rw [rotationEvaluation_mul,hR₀,hR]
    dsimp only [Qg]
    rw [rotationEvaluation_mul,hRx,←hRR,rotationEvaluation_inv]
  let Q:orthogonalStabilizer (a:V):=⟨Qg.1,congrArg Subtype.val hQ⟩
  have hQincl:stabilizerInclusion (a:V) Q=Qg:=Subtype.ext rfl
  let F₀(U:orthogonalStabilizer (a:V)):H:=F (R*gaugeRotation a w y x₀ U)
  have hm:Measurable (gaugeRotation a w y x₀):= (gaugeRotation_measurable a w).comp
    (show Measurable (fun U:orthogonalStabilizer (a:V)=>((y,x₀),U)) from measurable_const.prodMk measurable_id)
  have hF₀:StronglyMeasurable F₀:=hF.comp_measurable (measurable_const.mul hm)
  have he(U:orthogonalStabilizer (a:V)):gaugeRotation a w y x U=R*gaugeRotation a w y x₀ (Q*U):=by
    unfold gaugeRotation
    rw [map_mul,hQincl]
    change Rx*stabilizerInclusion (a:V) U*Ry⁻¹=R*(R₀*(Qg*stabilizerInclusion (a:V) U)*Ry⁻¹)
    dsimp only [Qg]
    group
  simp_rw [he]
  change (∫ U,F₀ (Q*U)∂ν)=∫ U,F₀ U∂ν
  have hP:=measurePreserving_mul_left ν Q
  exact (integral_map (μ:=ν) hP.measurable.aemeasurable hF₀.aestronglyMeasurable).symm.trans (by rw [hP.map_eq])

/-- Actual smoothing of a finite measure carrying bounded field data. The
same group fiber (not an independent angle model) transports every atom. -/
def smoothSurfaceReceiver {a:S}(ν:Measure (orthogonalStabilizer (a:V))) (w:V)
    (m:Measure S)(D:B→ℝ)(Q:B→E→H)(f:S→E)(x:S):H:=
  ∫ p:S×orthogonalStabilizer (a:V),
    D (stabilizerValue 0 (gaugeRotation a w p.1 x p.2)) •
      Q (stabilizerValue 0 (gaugeRotation a w p.1 x p.2)) (f p.1) ∂m.prod ν

theorem smoothSurfaceReceiver_local {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (ν:Measure (orthogonalStabilizer (a:V))) [IsHaarMeasure ν] [IsProbabilityMeasure ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:Continuous D){Q:B→E→H}
    (hQ:Continuous (Function.uncurry Q)){f:S→E}(hf:Measurable f)
    {A:ℝ}(hfB:∀y,‖f y‖≤A)(x₀ x:S)(hne:(x:V)≠-(x₀:V)):
    smoothSurfaceReceiver ν w m D Q f x=
      localSmoothReceiver (m.prod ν) (x₀:V) D Q
        (fun p=>stabilizerValue 0 (gaugeRotation a w p.1 x₀ p.2)) (fun p=>f p.1) (x:V):=by
  let R:=smoothSection (x₀:V) (x:V)
  let Z:=S×orthogonalStabilizer (a:V)
  let K(y:S)(z:G):H:=D (stabilizerValue 0 z) • Q (stabilizerValue 0 z) (f y)
  let P(z:Z):G:=gaugeRotation a w z.1 x z.2
  let P₀(z:Z):G:=R*gaugeRotation a w z.1 x₀ z.2
  have hP:Measurable P:=(gaugeRotation_measurable a w).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hP₀:Measurable P₀:=measurable_const.mul ((gaugeRotation_measurable a w).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd))
  have hL:Continuous (fun q:B×E=>D q.1 • Q q.1 q.2):=
    (hD.comp continuous_fst).smul hQ
  have hInt (L:Z→G)(hL':Measurable L):Integrable (fun p=>K p.1 (L p)) (m.prod ν):=by
    let T(p:Z):B×E:=(stabilizerValue 0 (L p),f p.1)
    have hTm:Measurable T:=((isometry_stabilizerValue (0:V)).continuous.measurable.comp hL').prodMk
      (hf.comp measurable_fst)
    have hBds(p:Z):T p∈closedBall (0:B×E) (max 1 A):=by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def]
      exact max_le ((norm_unitary_le_one (L p).1.property).trans (le_max_left _ _)) ((hfB p.1).trans (le_max_right _ _))
    obtain ⟨C,hC⟩:=(isCompact_closedBall (0:B×E) (max 1 A)).bddAbove_image (f:=fun q=>‖D q.1 • Q q.1 q.2‖)
      hL.norm.continuousOn
    exact Integrable.of_bound (hL.stronglyMeasurable.comp_measurable hTm).aestronglyMeasurable C
      (ae_of_all _ fun p=>hC (mem_image_of_mem _ (hBds p)))
  change (∫ p,K p.1 (P p)∂m.prod ν) = ∫ p,K p.1 (P₀ p)∂m.prod ν
  rw [integral_prod _ (hInt P hP),integral_prod _ (hInt P₀ hP₀)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  exact gaugeRotation_translate hw haw y x₀ x R (smoothSection_sends x₀ x hne) (ν:=ν) (F:=K y)
    ((hL.comp ((isometry_stabilizerValue (0:V)).continuous.prodMk continuous_const)).stronglyMeasurable)

theorem smoothSurfaceReceiver_ext_local {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:ContDiff ℝ ∞ D){Q:B→E→H}
    (hQ:ContDiff ℝ ∞ (Function.uncurry Q)){f:S→E}(hf:Measurable f)
    {A:ℝ}(hfB:∀y,‖f y‖≤A)(x₀:S):
    ∃ F:V→H,ContDiffOn ℝ ∞ F ({-(x₀:V)}ᶜ) ∧
      ∀ x:S,(x:V)≠-(x₀:V)→F x=smoothSurfaceReceiver ν w m D Q f x:=by
  let P(p:S×orthogonalStabilizer (a:V)):G:=gaugeRotation a w p.1 x₀ p.2
  have hP:Measurable P:=(gaugeRotation_measurable a w).comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  refine ⟨localSmoothReceiver (m.prod ν) (x₀:V) D Q (fun p=>stabilizerValue 0 (P p)) (fun p=>f p.1),?_,?_⟩
  · exact localSmoothReceiver_contDiffOn (m.prod ν) (x₀:V) hD hQ
      ((isometry_stabilizerValue (0:V)).continuous.measurable.comp hP) (hf.comp measurable_fst)
      (A:=max 1 A) (fun p=>⟨(norm_unitary_le_one (P p).1.property).trans (le_max_left _ _),
        (hfB _).trans (le_max_right _ _)⟩)
  · exact fun x hx=>(smoothSurfaceReceiver_local hw haw ν m hD.continuous hQ.continuous hf hfB x₀ x hx).symm

end YauGap.Rotation
