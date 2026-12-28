module
public import YauGap.Rotation.ProjectedGradientRegularNormalize

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Limit

variable {n:ℕ}
local notation "V" => E (n+2)
local notation "S" => RoundSphere n

theorem projectedRegular_ballInner_measurable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X]
    [MeasurableSpace X][BorelSpace X] (ν:Measure X)[SFinite ν] (h:ℝ)
    (F:X→X→ℝ≥0∞) (hF:Measurable (Function.uncurry F)):
    Measurable (fun y=>∫⁻ x in ball y h,F y x∂ν) := by
  let J:=fun p:X×X=>if dist p.2 p.1<h then F p.1 p.2 else 0
  have hJ:Measurable J:=hF.ite (measurableSet_lt (measurable_snd.dist measurable_fst) measurable_const) measurable_const
  have he(y:X):(∫⁻ x in ball y h,F y x∂ν)=∫⁻ x,J (y,x)∂ν:=by
    rw [←lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro x
    by_cases hx:x∈ball y h <;> simp [J,mem_ball] at * <;> simp [hx]
  simp_rw [he]
  exact hJ.lintegral_prod_right'

/-- Genuine normalized geodesic ball averages, integrated at the actual
surface centers, reduced to the exact enlarged-patch chord ball raw integral. -/
theorem projectedRegular_average_patch :
    ∃ C>0,∀ (M:Set V) (hM:Hypersurface M) (ψ:V→ℝ)
    (τ:Measure S) [SFinite τ] (Q:Set V),MeasurableSet Q→∀ {h:ℝ},0<h→h≤1→
    (∀ᵐ y : S ∂τ,ball y.val h⊆Q)→
    (∫⁻ y,ENNReal.ofReal (projectedGradientBallEnergy M ψ y h)∂τ)≤
      ENNReal.ofReal (C/h^(n+1))*projectedRegular_ballRaw (τ.map Subtype.val)
        ((sphereVolume n).restrict Q) h (fun y x=>projectedRegular_energy M ψ y x^2) := by
  obtain ⟨C,hC,hPoint⟩:=projectedRegular_average_raw_point (n:=n)
  refine ⟨C,hC,?_⟩
  intro M hM ψ τ _ Q hQ h hh hh1 hLoc
  let E:=fun (y x:V)=>projectedRegular_energy M ψ y x^2
  let ν:= (sphereVolume n).restrict Q
  let R:=fun (y:V)=>∫⁻ x in ball y h,E y x∂ν
  let : IsFiniteMeasure (sphereVolume n):=finite_sphereVolume n
  have hE:Measurable (Function.uncurry E):=(projectedRegular_energy_measurable hM ψ).pow_const 2
  have hR:Measurable R:=projectedRegular_ballInner_measurable ν h E hE
  calc
    _≤∫⁻ y,ENNReal.ofReal (C/h^(n+1))*R (y:V)∂τ:=by
      apply lintegral_mono_ae
      filter_upwards[hLoc] with y hy
      have hP:=hPoint M hM ψ y hh hh1
      have he:ν.restrict (ball (y:V) h)=(sphereVolume n).restrict (ball (y:V) h):=by
        unfold ν
        rw [Measure.restrict_restrict measurableSet_ball,inter_eq_left.mpr hy]
      exact hP.trans_eq (by unfold R;rw [he])
    _=ENNReal.ofReal (C/h^(n+1))*(∫⁻ y,R (y:V)∂τ):=lintegral_const_mul _ (hR.comp measurable_subtypeVal)
    _=_:=by
      unfold projectedRegular_ballRaw
      rw [lintegral_map hR measurable_subtypeVal]
  
end YauGap.Rotation
