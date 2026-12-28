module
public import YauGap.Rotation.AngularGlobalNormalization
public import YauGap.Rotation.IncrementGroupedPhysicalMass

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Function Metric YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem angularGlobal_actual_mass_square (n:ℕ):
    ∃ C:ℝ,0<C∧∀(μ:Measure (LocalAmbient n))[IsFiniteMeasure μ]
      (P:Set (LocalAmbient n)),MeasurableSet P→P⊆unitSphere n→
      ∀ r κ : ℝ, 0 < r → r ≤ 1/8 → 0 ≤ κ →
      (∀q∈P,∀s,0<s→s≤6*r→μ (ball q s)≤ENNReal.ofReal (κ*s^n))→
      ∀ A:LocalAmbient n→ℝ,MemLp A 2 μ→(∀ᵐ x∂μ,x∉P→A x=0)→
      (∫x,|A x|∂μ)^2≤C*κ/r*(∫x,‖A x‖^2∂μ):=by
  obtain ⟨C,hC,hB⟩:=increment_physical_compensation n
  refine ⟨C,hC,?_⟩
  intro μ _ P hP hPS r κ hr hrS hκ hGrowth A hA hSupp
  let B:=P.indicator (fun x=>|A x|)
  have hEq:B=ᵐ[μ](fun x=>|A x|):=by
    filter_upwards [hSupp] with x hx
    by_cases h:x∈P
    · exact indicator_of_mem h _
    · change P.indicator (fun x=>|A x|) x = |A x|
      rw [indicator_of_notMem h,hx h,abs_zero]
  have hBlp:MemLp B 2 μ:=MemLp.ae_eq hEq.symm hA.abs
  have h:=hB μ P hP hPS r κ hr hrS hκ hGrowth B hBlp (fun x hx=>indicator_of_notMem hx _)
  have hEq₂:(fun x=>B x^2)=ᵐ[μ](fun x=>‖A x‖^2):=hEq.mono fun x hx=>by
    change B x^2=‖A x‖^2
    rw [hx,Real.norm_eq_abs]
  rw [integral_congr_ae hEq,integral_congr_ae hEq₂] at h
  exact h

end YauGap.Rotation
