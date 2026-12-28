module
public import YauGap.Rotation.RootWedgeFactor
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public noncomputable section
open MeasureTheory Filter
open scoped ENNReal BigOperators Topology
namespace YauGap.Rotation

/-- The geometric dyadic limit applied jointly to every radius/profile pair.
The common counting-volume product converts the actual squared sum of
energies into one integral, preserving the profile-independent budget. -/
theorem root_wedge_dyadic_family {I X F:Type*}[Fintype I][MeasurableSpace I][MeasurableSingletonClass I]
    [MeasurableSpace X][NormedAddCommGroup F][MeasurableSpace F][BorelSpace F][SecondCountableTopology F]
    (ν:Measure X)[SFinite ν] (u:ℕ→I→X→F) (hm:∀j i,Measurable (u j i))
    (g:I→X→F) (hg:∀i,Measurable (g i)) (B:ℝ≥0∞)
    (hBudget:∀j,(∑ i,∫⁻ x,ENNReal.ofReal (‖u j i x‖^2)∂ν)≤ENNReal.ofReal ((1/2:ℝ)^j)*B)
    (hlim:∀i,∀ᵐ x∂ν,Tendsto (fun N=>∑ j∈Finset.range N,u j i x) atTop (𝓝 (g i x))) :
    (∑ i,∫⁻ x,ENNReal.ofReal (‖g i x‖^2)∂ν)≤12*B := by
  let U (j:ℕ)(p:I×X):=u j p.1 p.2
  let G (p:I×X):=g p.1 p.2
  have hU (j:ℕ):Measurable (U j):=measurable_from_prod_countable_right (hm j)
  have hG:Measurable G:=measurable_from_prod_countable_right hg
  let μ:Measure (I×X):=(Measure.count:Measure I).prod ν
  have hInt (f:I→X→F) (hf:∀i,Measurable (f i)) :
      (∫⁻ p,ENNReal.ofReal (‖f p.1 p.2‖^2)∂μ)=∑ i,∫⁻ x,ENNReal.ofReal (‖f i x‖^2)∂ν := by
    have hmF:Measurable (fun p:I×X=>f p.1 p.2):=measurable_from_prod_countable_right hf
    unfold μ
    rw [lintegral_prod _ (hmF.norm.pow_const 2).ennreal_ofReal.aemeasurable,lintegral_count,tsum_fintype]
  have hAll:∀ᵐ x∂ν,∀i,Tendsto (fun N=>∑ j∈Finset.range N,u j i x) atTop (𝓝 (g i x)):=ae_all_iff.mpr hlim
  have hProd:= (Measure.quasiMeasurePreserving_snd (μ:=(Measure.count:Measure I)) (ν:=ν)).ae hAll
  have hLim:∀ᵐ p∂μ,Tendsto (fun N=>∑ j∈Finset.range N,U j p) atTop (𝓝 (G p)):=by
    filter_upwards[hProd] with p hp
    exact hp p.1
  have hB (j:ℕ):(∫⁻ p,ENNReal.ofReal (‖U j p‖^2)∂μ)≤ENNReal.ofReal ((1/2:ℝ)^j)*B:=
    (hInt (u j) (hm j)).le.trans (hBudget j)
  exact (hInt g hg).ge.trans (root_wedge_dyadic_limit μ U hU B hB G hLim)

end YauGap.Rotation
