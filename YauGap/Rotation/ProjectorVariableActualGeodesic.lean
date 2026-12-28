module

public import YauGap.Rotation.ProjectorVariableActualFinal
public import YauGap.Rotation.ProjectedGradientDistanceDensity

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization YauGap.Separation

namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The actual spherical distance used in the manuscript, on physical
ambient unit sphere points. -/
def projectorVariableAngle (x y:V) : ℝ := Real.arccos ⟪x,y⟫_ℝ

/-- A chord restriction at a sufficiently small fixed fraction of the
original radius is contained in the original strict spherical-angle
restriction, with the same real physical measure and projector. -/
theorem projectorVariable_chord_pair_le_geodesic {F:Type*} [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (P:V→F) (hP:Measurable P) (hPb:∀q,‖P q‖≤1)
    (μ:Measure V) [IsFiniteMeasure μ] (hSphere:∀ᵐ q∂μ,q∈unitSphere n)
    (S:Set V) {s t:ℝ} (hst:2*s<t):
    (∫q in S,∫y in S,({y:V|dist q y≤s}).indicator (fun y=>‖P q-P y‖^2) y∂μ∂μ) ≤
      ∫q in S,∫y in S,({y:V|projectorVariableAngle q y<t}).indicator
        (fun y=>‖P q-P y‖^2) y∂μ∂μ := by
  let K (p:V×V):ℝ:=‖P p.1-P p.2‖^2
  let D: Set (V×V):={p|dist p.1 p.2≤s}
  let A: Set (V×V):={p|projectorVariableAngle p.1 p.2<t}
  let ν:=μ.restrict S
  have hK:Measurable K:=((hP.comp measurable_fst).sub (hP.comp measurable_snd)).norm.pow_const 2
  have hD:MeasurableSet D:=measurableSet_le (continuous_fst.dist continuous_snd).measurable measurable_const
  have hA:MeasurableSet A:=measurableSet_lt (Real.continuous_arccos.comp (continuous_fst.inner continuous_snd)).measurable measurable_const
  have hKd p:K p≤4:=by
    have hh:‖P p.1-P p.2‖≤2:=(norm_sub_le _ _).trans (by linarith only [hPb p.1,hPb p.2])
    simpa only [show (2:ℝ)^2=4 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) hh 2
  have hInt (T:Set (V×V)) (hT:MeasurableSet T):Integrable (T.indicator K) (ν.prod ν):=by
    apply (integrable_const (4:ℝ)).mono' (hK.indicator hT).aestronglyMeasurable
    filter_upwards [] with p
    by_cases hp:p∈T
    · rw [indicator_of_mem hp,Real.norm_of_nonneg (sq_nonneg _)]
      exact hKd p
    · rw [indicator_of_notMem hp,norm_zero];norm_num
  have hEq (T:Set (V×V)) (hT:MeasurableSet T):
      (∫p,T.indicator K p∂ν.prod ν)=∫q,∫y,({y:V|(q,y)∈T}).indicator (fun y=>K (q,y)) y∂ν∂ν:=by
    rw [integral_prod _ (hInt T hT)]
    apply integral_congr_ae
    filter_upwards [] with q
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases h:(q,y)∈T <;> simp [h]
  change (∫q,∫y,({y:V|(q,y)∈D}).indicator (fun y=>K (q,y)) y∂ν∂ν)≤
    ∫q,∫y,({y:V|(q,y)∈A}).indicator (fun y=>K (q,y)) y∂ν∂ν
  rw [←hEq D hD,←hEq A hA]
  apply integral_mono_ae (hInt D hD) (hInt A hA)
  have hh:∀ᵐ q∂ν,q∈unitSphere n:=ae_restrict_of_ae hSphere
  have hBoth:∀ᵐ p∂ν.prod ν,p.1∈unitSphere n ∧ p.2∈unitSphere n:=
    (Measure.ae_prod_iff_ae_ae ((measurable_fst (isCompact_unitSphere n).measurableSet).inter
      (measurable_snd (isCompact_unitSphere n).measurableSet))).mpr (hh.mono fun q hq=>hh.mono fun y hy=>⟨hq,hy⟩)
  filter_upwards [hBoth] with p hp
  by_cases hd:p∈D
  · have h1:p.1∈sphere (0:V) 1:=mem_sphere_zero_iff_norm.mpr hp.1
    have h2:p.2∈sphere (0:V) 1:=mem_sphere_zero_iff_norm.mpr hp.2
    have hx:=rotationDistance_le_two_chord (n:=n) ⟨p.1,h1⟩ ⟨p.2,h2⟩
    have ht:p∈A:=(hx.trans (mul_le_mul_of_nonneg_left hd (by norm_num))).trans_lt hst
    rw [indicator_of_mem hd,indicator_of_mem ht]
  · rw [indicator_of_notMem hd]
    exact indicator_nonneg (fun p _=>sq_nonneg _) p

end YauGap.Rotation
