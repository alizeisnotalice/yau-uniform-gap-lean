module
public import YauGap.Rotation.ExponentialGaugeDuality
public import YauGap.Rotation.ExponentialSmoothActions

@[expose] public noncomputable section
open Set Metric Filter MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

variable {E H:Type*}
  [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
  [NormedAddCommGroup H][InnerProductSpace ℝ H][CompleteSpace H][FiniteDimensional ℝ H][MeasurableSpace H][BorelSpace H]

/-- Actual smooth surface average pairing against a bounded measurable
receiver. Both source and receiver fields use the very same rotation. -/
theorem smoothSurface_inner_pair {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    {μ:Measure G}[IsProbabilityMeasure μ][IsMulRightInvariant μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsProbabilityMeasure ν][IsMulLeftInvariant ν]
    (m:Measure S)[IsFiniteMeasure m]{D:B→ℝ}(hD:Continuous D){Q:B→E→H}
    (hQ:Continuous (Function.uncurry Q)){f:S→E}{g:S→H}(hf:Measurable f)(hg:Measurable g)
    {A:ℝ}(hfB:∀y,‖f y‖≤A)(hgB:∀x,‖g x‖≤A):
    (∫ x:S,⟪g x,smoothSurfaceReceiver ν w m D Q f x⟫_ℝ∂ρ)=
      ∫ y:S,(∫ U:G,D (stabilizerValue 0 U) *
        ⟪g (rotationEvaluation y U),Q (stabilizerValue 0 U) (f y)⟫_ℝ∂μ)∂m:=by
  let K(p:B×(E×H)):ℝ:=D p.1 * ⟪p.2.2,Q p.1 p.2.1⟫_ℝ
  have hK:Continuous K:=(hD.comp continuous_fst).mul
    ((continuous_snd.comp continuous_snd).inner (hQ.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
  have hPair:=gauge_integral_duality hw haw (μ:=μ) (ν:=ν) m hf hg hfB hgB hK
  refine Eq.trans ?_ hPair
  apply integral_congr_ae
  apply ae_of_all
  intro x
  let R(p:S×orthogonalStabilizer (a:V)):G:=gaugeRotation a w p.1 x p.2
  let L(p:B×E):H:=D p.1 • Q p.1 p.2
  have hR:Measurable R:=(gaugeRotation_measurable a w).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hL:Continuous L:=(hD.comp continuous_fst).smul hQ
  let T(p:S×orthogonalStabilizer (a:V)):B×E:=(stabilizerValue 0 (R p),f p.1)
  have hT:Measurable T:=((isometry_stabilizerValue (0:V)).continuous.measurable.comp hR).prodMk (hf.comp measurable_fst)
  have hTB(p:S×orthogonalStabilizer (a:V)):‖T p‖≤max 1 A:=by
    change ‖(stabilizerValue 0 (R p),f p.1)‖≤_
    rw [Prod.norm_def]
    exact max_le ((norm_unitary_le_one (R p).1.property).trans (le_max_left _ _))
      ((hfB _).trans (le_max_right _ _))
  have hI:Integrable (fun p=>L (T p)) (m.prod ν):=integrable_continuous_comp_bounded hT hTB hL
  change ⟪g x,∫p,L (T p)∂m.prod ν⟫_ℝ=_
  rw [←integral_inner hI]
  apply integral_congr_ae
  exact ae_of_all _ fun p=>by
    change ⟪g x,D (stabilizerValue 0 (R p)) • Q (stabilizerValue 0 (R p)) (f p.1)⟫_ℝ=_
    rw [real_inner_smul_right]

theorem smoothVolume_inner_pair (μ:Measure G)[IsProbabilityMeasure μ]
    {D:B→ℝ}(hD:Continuous D){Q:B→E→H}(hQ:Continuous (Function.uncurry Q))
    {f:S→E}{g:S→H}(hf:Measurable f)(hg:Measurable g)
    {A:ℝ}(hfB:∀y,‖f y‖≤A)(hgB:∀x,‖g x‖≤A):
    (∫ x:S,⟪g x,smoothVolumeReceiver μ D Q f x⟫_ℝ∂ρ)=
      ∫ U:G,D (stabilizerValue 0 U)*(∫ x:S,⟪g x,Q (stabilizerValue 0 U) (f (rotationEvaluation x U⁻¹))⟫_ℝ∂ρ)∂μ:=by
  let T(p:G×S):B×(E×H):=(stabilizerValue 0 p.1,(f (rotationEvaluation p.2 p.1⁻¹),g p.2))
  let K(p:B×(E×H)):ℝ:=D p.1*⟪p.2.2,Q p.1 p.2.1⟫_ℝ
  let J(p:G×S):ℝ:=K (T p)
  have hK:Continuous K:=(hD.comp continuous_fst).mul
    ((continuous_snd.comp continuous_snd).inner (hQ.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))
  have hT:Measurable T:=((isometry_stabilizerValue (0:V)).continuous.measurable.comp measurable_fst).prodMk
    ((hf.comp measurable_rotation_pullback).prodMk (hg.comp measurable_snd))
  have hTB(p:G×S):‖T p‖≤max 1 A:=by
    change ‖(stabilizerValue 0 p.1,(f (rotationEvaluation p.2 p.1⁻¹),g p.2))‖≤_
    rw [Prod.norm_def,Prod.norm_def]
    exact max_le ((norm_unitary_le_one p.1.1.property).trans (le_max_left _ _))
      (max_le ((hfB _).trans (le_max_right _ _)) ((hgB _).trans (le_max_right _ _)))
  have hI:Integrable J (Measure.prod μ ρ):=integrable_continuous_comp_bounded hT hTB hK
  calc
    _=∫ x:S,∫ U:G,J (U,x)∂μ∂ρ:=by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      let L(p:B×E):H:=D p.1 • Q p.1 p.2
      let T₀(U:G):B×E:=(stabilizerValue 0 U,f (rotationEvaluation x U⁻¹))
      have hL:Continuous L:=(hD.comp continuous_fst).smul hQ
      have hT₀:Measurable T₀:=(isometry_stabilizerValue (0:V)).continuous.measurable.prodMk
        (hf.comp ((measurable_rotationEvaluation x).comp measurable_inv))
      have hTB₀(U:G):‖T₀ U‖≤max 1 A:=by
        change ‖(stabilizerValue 0 U,f (rotationEvaluation x U⁻¹))‖≤_
        rw [Prod.norm_def]
        exact max_le ((norm_unitary_le_one U.1.property).trans (le_max_left _ _))
          ((hfB _).trans (le_max_right _ _))
      have hI₀:Integrable (fun U=>L (T₀ U)) μ:=integrable_continuous_comp_bounded hT₀ hTB₀ hL
      change ⟪g x,∫ U,L (T₀ U)∂μ⟫_ℝ=∫ U,J (U,x)∂μ
      rw [←integral_inner hI₀]
      apply integral_congr_ae
      exact ae_of_all _ fun U=>by
        change ⟪g x,D (stabilizerValue 0 U) • Q (stabilizerValue 0 U) (f (rotationEvaluation x U⁻¹))⟫_ℝ=_
        rw [real_inner_smul_right]
    _=∫ U:G,∫ x:S,J (U,x)∂ρ∂μ:=(integral_integral_swap hI).symm
    _=_:=by
      apply integral_congr_ae
      exact ae_of_all _ fun U=>by
        change (∫ x,D (stabilizerValue 0 U)*⟪g x,Q (stabilizerValue 0 U) (f (rotationEvaluation x U⁻¹))⟫_ℝ∂ρ)=_
        rw [integral_const_mul]

end YauGap.Rotation
