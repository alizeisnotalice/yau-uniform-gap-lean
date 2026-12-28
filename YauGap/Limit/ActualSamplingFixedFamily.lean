module
public import YauGap.Limit.ActualSamplingAngularSum
public import YauGap.Hodge.ActualProductTestProfileConstants

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling
namespace YauGap.Limit
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G₀" => orthogonalStabilizer (0:V)
local notation "vol" => sphereVolume n
local notation "W" => Measure.real (roundVolume n) univ

/-- All data of one fixed finite profile list and the same physical
cutoff family. These are the literal input functions and verified
small-angle kernel records, with no sampling inequality or estimate
included. The moving index contains only actual listed radii. -/
structure ActualSamplingFixedFamily (dim:ℕ) where
  Q:PhysicalNormalSequence dim
  hn:2≤dim
  μ:Measure (orthogonalStabilizer (0:LocalAmbient dim))
  a:RoundSphere dim
  ν:Measure (orthogonalStabilizer (a:LocalAmbient dim))
  w:LocalAmbient dim
  I:ℕ→Finset ℤ
  r:ℕ→ℤ→ℝ
  χ:ℕ→ℤ→LocalAmbient dim→ℝ
  J:Finset ℝ
  φ:ℝ→ℝ→ℝ
  b:ℝ
  C:ℝ
  hw:‖w‖=1
  haw:⟪(a:LocalAmbient dim),w⟫_ℝ=0
  hb:0<b
  hC:0≤C
  hr:∀i j,j∈I i→0<r i j∧b*r i j≤1/2
  kernel:∀i j,j∈I i→ActualCompactAngularKernel μ ν w (b*r i j) C
  Kχ:ℕ→ℤ→ℝ≥0
  hχ:∀i j,j∈I i→LipschitzOnWith (Kχ i j) (χ i j) (unitSphere dim)
  χ_measurable:∀i j,j∈I i→Measurable (χ i j)
  χ_range:∀i j,j∈I i→∀x,0≤χ i j x∧χ i j x≤1
  φ_smooth:∀m∈J,ContDiff ℝ ∞ (φ m)
  φ_support:∀m∈J,HasCompactSupport (φ m)
  φ_nonneg:∀m∈J,∀u,0≤φ m u
  square_list:∀u,∑m∈J,φ m u^2≤1

namespace ActualSamplingFixedFamily
abbrev Index (F:ActualSamplingFixedFamily n)(i:ℕ):Type:=↥(F.I i)×↥F.J

def charge (F:ActualSamplingFixedFamily n)(i:ℕ)(j:F.Index i):V→ℝ:=
  fun x=>F.χ i j.1.val x*F.φ j.2.val (F.Q.f i x)

def test (F:ActualSamplingFixedFamily n) (i:ℕ)(j:F.Index i)(x:V):ℝ:=F.χ i j.1 x*F.φ j.2 ((F.Q.A i).value x)

def traceFactor (F:ActualSamplingFixedFamily n) (i:ℕ)(j:F.Index i)(x:V):ℝ:=F.χ i j.1 x*deriv (F.φ j.2) (F.Q.f i x)
def volumeFactor (F:ActualSamplingFixedFamily n) (i:ℕ)(j:F.Index i)(x:V):ℝ:=F.χ i j.1 x*deriv (F.φ j.2) ((F.Q.A i).value x)

def coefficient (F:ActualSamplingFixedFamily n) (i:ℕ)(j:F.Index i):V→ℝ:=
  actualSamplingCompactCoefficient (F.Q.M i) (F.Q.κ i) (F.Q.σ i) (sphericalRadialAreaRatio V n) (F.b*F.r i j.1)
    (shortHaarKernel F.μ F.ν F.w (F.b*F.r i j.1)) (F.charge i j)

def traceDerivative (F:ActualSamplingFixedFamily n) (i:ℕ)(j:F.Index i):V→V:=
  actualSamplingCompactTrace (F.Q.M i) (F.Q.c i) (F.Q.κ i) (F.Q.σ i) (sphericalRadialAreaRatio V n) (F.b*F.r i j.1)
    (shortHaarKernel F.μ F.ν F.w (F.b*F.r i j.1)) (F.charge i j)

theorem charge_lipschitz (F:ActualSamplingFixedFamily n) (i:ℕ)(j:F.Index i):∃K:ℝ≥0,LipschitzOnWith K (F.charge i j) (unitSphere n):=
  (actualProduct_profile_cutoff_factors (hf:=F.Q.hf i) (F.Q.A i) (F.χ i j.1) (F.hχ i j.1 j.1.property)
    (F.φ_smooth _ j.2.property)).1

theorem test_lipschitz (F:ActualSamplingFixedFamily n) (i:ℕ)(j:F.Index i):∃K:ℝ≥0,LipschitzOnWith K (F.test i j) (unitSphere n):=by
  obtain ⟨K,hK⟩:=actualProduct_chamber_sphere_lip (F.Q.A i)
  obtain ⟨L,hL⟩:=actualProduct_profile_sphere_lip hK ((F.φ_smooth _ j.2.property).of_le (by simp))
  exact actualProduct_mul_sphere_lip (F.hχ i j.1 j.1.property) hL

theorem charge_measurable (F:ActualSamplingFixedFamily n) (i:ℕ)(j:F.Index i):Measurable (F.charge i j):=
  (F.χ_measurable i _ j.1.property).mul
    (((F.φ_smooth _ j.2.property).continuous.comp (F.Q.hf i).continuous).measurable)

theorem test_measurable (F:ActualSamplingFixedFamily n) (i:ℕ)(j:F.Index i):Measurable (F.test i j):=
  (F.χ_measurable i _ j.1.property).mul
    ((F.φ_smooth _ j.2.property).continuous.measurable.comp (F.Q.A i).measurable_value)

theorem profile_range (F:ActualSamplingFixedFamily n) (m:↥F.J)(u:ℝ):0≤F.φ m u∧F.φ m u≤1:=
  ⟨F.φ_nonneg _ m.property u,actual_profile_le_one F.J F.φ F.φ_nonneg F.square_list m.property u⟩

theorem charge_range (F:ActualSamplingFixedFamily n) (i:ℕ)(j:F.Index i)(x:V):0≤F.charge i j x∧F.charge i j x≤1:=by
  exact ⟨mul_nonneg (F.χ_range i _ j.1.property x).1 (F.profile_range j.2 _).1,
    (mul_le_mul (F.χ_range i _ j.1.property x).2 (F.profile_range j.2 _).2 (F.profile_range j.2 _).1
      (by norm_num)).trans_eq (one_mul _)⟩

theorem test_range (F:ActualSamplingFixedFamily n) (i:ℕ)(j:F.Index i)(x:V):0≤F.test i j x∧F.test i j x≤1:=by
  exact ⟨mul_nonneg (F.χ_range i _ j.1.property x).1 (F.profile_range j.2 _).1,
    (mul_le_mul (F.χ_range i _ j.1.property x).2 (F.profile_range j.2 _).2 (F.profile_range j.2 _).1
      (by norm_num)).trans_eq (one_mul _)⟩

theorem trace_data (F:ActualSamplingFixedFamily n) (i:ℕ)(j:F.Index i):
    Nonempty (ActualProductTraceData (F.Q.M i) (F.coefficient i j) (F.traceDerivative i j))∧
      (∀ᵐ x∂vol,DifferentiableAt ℝ (radialExtension (F.coefficient i j)) x):=by
  obtain ⟨K,hK⟩:=F.charge_lipschitz i j
  exact actualSamplingCompact_data (F.Q.hM i) (F.Q.hc i) F.hn hK (F.kernel i _ j.1.property)
    (mul_pos F.hb (F.hr i _ j.1.property).1) F.hC

noncomputable def data (F:ActualSamplingFixedFamily n) (i:ℕ)(j:F.Index i):ActualProductTraceData (F.Q.M i) (F.coefficient i j) (F.traceDerivative i j):=
  Classical.choice (F.trace_data i j).1

theorem shortLaw (F:ActualSamplingFixedFamily n) [IsProbabilityMeasure F.μ] (i:ℕ)(j:F.Index i):
    IsProbabilityMeasure (shortHaarProbability F.μ (F.b*F.r i j.1)):=by
  have hK:=(F.kernel i _ j.1.property).sharp
  apply shortHaarProbability_isProbability F.μ hK.ball_measurable
  intro he
  have h:=hK.ball_mass_pos
  rw [he,ENNReal.toReal_zero] at h
  exact (lt_irrefl _ h)

def tensor (F:ActualSamplingFixedFamily n) (i:ℕ)(j:F.Index i):Lp (CovariantTensor n) 2 (sphericalProbability V):=
  actualPoissonH1TN (F.Q.hM i) (F.Q.hc i) (by have h:=F.hn; omega :0<n)
    (actualLipschitzGraph (F.Q.hM i) (F.Q.hc i) (F.charge i j) (Classical.choose_spec (F.charge_lipschitz i j)))

def increment (F:ActualSamplingFixedFamily n) [IsProbabilityMeasure F.μ] (i:ℕ)(j:F.Index i):ℝ:=
  letI:=F.shortLaw i j
  F.Q.κ i^2*W/F.Q.σ i*incrementTensorEnergy (shortHaarProbability F.μ (F.b*F.r i j.1)) (F.tensor i j)

def traceMain (F:ActualSamplingFixedFamily n) (i:ℕ):ℝ:=
  ∫x,⟪surfaceGradient (F.Q.M i) (F.Q.f i) x,actualProductTraceOther (F.coefficient i) (F.traceDerivative i) (F.traceFactor i) x⟫_ℝ∂F.Q.area i

def volumeMain (F:ActualSamplingFixedFamily n) (i:ℕ):ℝ:=
  F.Q.σ i*(∫x,⟪glueSphereRegions (F.Q.M i) (F.Q.c i) (roundGradient∘(F.Q.A i).chambers) x,
    actualProductFormOther (F.coefficient i) (F.volumeFactor i) x⟫_ℝ∂vol)

def traceCut (F:ActualSamplingFixedFamily n) (i:ℕ):ℝ:=
  ∑j:F.Index i,∫x,F.φ j.2 (F.Q.f i x)*⟪intrinsicTraceGradient (F.Q.M i) (F.χ i j.1) x,
    F.traceDerivative i j x⟫_ℝ∂F.Q.area i

def volumeCut (F:ActualSamplingFixedFamily n) (i:ℕ):ℝ:=
  F.Q.σ i*(∑j:F.Index i,∫x,F.φ j.2 ((F.Q.A i).value x)*⟪gradient (radialExtension (F.χ i j.1)) x,
    gradient (radialExtension (F.coefficient i j)) x⟫_ℝ∂vol)

def scalarPair (F:ActualSamplingFixedFamily n) (i:ℕ):ℝ:=
  ∑j:F.Index i,∫x,F.charge i j x*F.coefficient i j x∂F.Q.area i

def meanBound (F:ActualSamplingFixedFamily n) (i:ℕ):ℝ:=
  ∑j:F.Index i,(n:ℝ)*F.C/(W*F.Q.σ i)*(F.b*F.r i j.1)^2*(∫x,|F.charge i j x|∂F.Q.area i)^2



end ActualSamplingFixedFamily
end YauGap.Limit
