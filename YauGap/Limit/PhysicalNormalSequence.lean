module

public import YauGap.Limit.PhysicalHessianBudget
public import YauGap.Sampling.WeightedSelection

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators ContDiff Classical NNReal
open Filter MeasureTheory Metric Set Finset Function
namespace YauGap.Limit
open Harmonic Sampling Geometry Separation

/-- All quantities come from one sequence of actual smooth
normal-related traces and their physical chamber representatives.
No independently chosen rescaling sequence is built into this record. -/
structure PhysicalNormalSequence (n:ℕ) where
  M:ℕ→Set (E (n+2))
  hM:∀i,Hypersurface (M i)
  c:∀i:ℕ,Round n→Bool
  hc:∀i,GlobalSides (wall (M i)) (c i)
  a:ℕ→E (n+2)→ℝ
  f:ℕ→E (n+2)→ℝ
  ha:∀i,ContDiff ℝ ∞ (a i)
  hf:∀i,ContDiff ℝ ∞ (f i)
  A:∀i,ActualChamberExtension (hM i) (hc i) (a i) (ha i)
  B:∀i,ActualChamberExtension (hM i) (hc i) (f i) (hf i)
  κ:ℕ→ℝ
  σ:ℕ→ℝ
  hκ:∀i,0≤κ i
  hσ:∀i,0<σ i
  pair:∀i,Normal.IsNormalPair (hM i) (surfaceL2 (hM i) (a i) (ha i).continuous)
      ((κ i/σ i) • surfaceL2 (hM i) (f i) (hf i).continuous)

namespace PhysicalNormalSequence
variable {n:ℕ}(P:PhysicalNormalSequence n)

def area (i:ℕ):Measure (E (n+2)):=ENNReal.ofReal (P.κ i) • surfaceMeasure (P.M i)

def radius (δ:ℝ)(i:ℕ):E (n+2)→ℝ:=physicalDensityRadius (P.M i) (P.κ i) (P.σ i) δ

def weight (δ:ℝ)(i:ℕ)(x:E (n+2)):ℝ:=P.σ i*(P.radius δ i x)^(n-1)

def localEnergy (δ θ:ℝ)(i:ℕ)(x:E (n+2)):ℝ:=
  (P.radius δ i x)^((3:ℤ)-n)*
    ∫ q in ball x (15*θ*P.radius δ i x),(P.A i).hessianEnergyDensity q∂sphereVolume n

theorem area_finite (i:ℕ):IsFiniteMeasure (P.area i):=by
  letI:IsFiniteMeasure (surfaceMeasure (P.M i)):=surfaceMeasure_finite (P.hM i).1 (P.hM i).2.2.2.1
  exact ⟨by unfold area;rw[Measure.smul_apply,smul_eq_mul];exact
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

theorem area_ae_sphere (i:ℕ):∀ᵐ q∂P.area i,q∈unitSphere n:=by
  have h:∀ᵐ q∂surfaceMeasure (P.M i),q∈P.M i:=
    ae_restrict_mem (P.hM i).1.measurableSet
  exact Measure.ae_smul_measure (h.mono fun q hq=>(P.hM i).2.2.1 q hq) _

/-- Actual profile cost on both chambers, with the exact common scalar
trace on the interface. -/
def profileCost (ζ:ℝ→ℝ)(i:ℕ):ℝ:=
  let Z:=fun s=>ζ∘(P.B i).chambers s
  P.σ i*(∫ y,‖glueSphereRegions (P.M i) (P.c i) (roundGradient∘Z) y.val‖^2
        ∂samplingSphereVolume (F:=E (n+2)) (n+1))+
      (∫ y,(glueSphereRegions (P.M i) (P.c i) Z y.val)^2
        ∂volumeSphereTraceMeasure (P.M i) (ENNReal.ofReal (P.κ i)))+
      (∫ y,‖surfaceGradient (P.M i) (Z true) y‖^2∂P.area i)

theorem profile_glue (ζ:ℝ→ℝ)(i:ℕ)(q:E (n+2)):
    glueSphereRegions (P.M i) (P.c i) (fun s=>ζ∘(P.B i).chambers s) q=ζ ((P.B i).value q):=by
  unfold ActualChamberExtension.value glueSphereRegions
  by_cases h:q∈region (P.M i) (P.c i) false <;> simp[h]

theorem localEnergy_nonneg (δ θ:ℝ)(i:ℕ)(x:E (n+2))(hx:0<P.radius δ i x):
    0≤P.localEnergy δ θ i x:=
  mul_nonneg (zpow_nonneg hx.le _) (integral_nonneg_of_ae
    (ae_mono Measure.restrict_le_self (P.A i).ae_hessianEnergyDensity_nonneg))

end PhysicalNormalSequence

/-- The retained centers and the precise *upstream* local estimates
needed by §6.4–6.5. These do not assert any chosen centers, a positive
relative local mass, a small normalized local energy, or any limit. -/
structure RetainedPhysicalData {n:ℕ}(P:PhysicalNormalSequence n)(δ θ:ℝ) where
  U:ℕ→Set (E (n+2))
  subsetSphere:∀i,U i⊆unitSphere n
  q:ℝ
  qpos:0<q
  retainedMass:∀ᶠ i in atTop,q≤(P.area i).real (U i)
  rMax:ℕ→ℝ
  rMax_zero:Tendsto rMax atTop (𝓝 0)
  radiusSmall:∀i x,x∈U i→P.radius δ i x≤rMax i
  ζ:ℝ→ℝ
  smoothζ:ContDiff ℝ ∞ ζ
  ζ_one:∀v∈Icc (1/2:ℝ) 3,ζ v=1
  profileBound:ℝ
  profileBound_nonneg:0≤profileBound
  profileBudget:∀ᶠ i in atTop,P.profileCost ζ i≤profileBound
  band:∀i x,x∈U i→∀y∈ball x (20*θ*P.radius δ i x)∩unitSphere n,
    P.radius δ i y<δ/4 ∧ (P.B i).value y∈Icc (1/2:ℝ) 3
  L:ℝ≥0
  gradA:∀ᶠ i in atTop,∀x∈U i,∀s q,q∈region (P.M i) (P.c i) s→
    q∈ball x (15*θ*P.radius δ i x)→‖roundGradient ((P.A i).chambers s) q‖≤
      (L/(P.radius δ i x).toNNReal:ℝ≥0)
  gradB:∀ᶠ i in atTop,∀x∈U i,∀s q,q∈region (P.M i) (P.c i) s→
    q∈ball x (15*θ*P.radius δ i x)→‖roundGradient ((P.B i).chambers s) q‖≤
      (L/(P.radius δ i x).toNNReal:ℝ≥0)
  R:ℝ
  values:∀ᶠ i in atTop,∀x∈U i,∀q∈ball x (15*θ*P.radius δ i x)∩unitSphere n,
    ‖(P.A i).value q‖≤R∧‖(P.B i).value q‖≤R∧1/2≤(P.B i).value q
  reilly_zero:Tendsto (fun i=>P.κ i*thresholdForm (P.M i) (P.a i) (P.f i)) atTop (𝓝 0)
  b:ℕ→ℝ
  ε:ℕ→ℝ
  hb:∀k,0<b k
  hε:∀k,0<ε k
  b_zero:Tendsto b atTop (𝓝 0)
  ε_zero:Tendsto ε atTop (𝓝 0)
  c₁:ℝ
  c₁pos:0<c₁
  Ebad:ℕ→ℕ→Set (E (n+2))
  Ebad_meas:∀i k,MeasurableSet (Ebad i k)
  physical:∀k,∀ᶠ i in atTop,∀x∈U i,∀ᵐ q∂surfaceMeasure (P.M i),
      q∈ball x (15*θ*P.radius δ i x) →
      (∃y∈unitSphere n,∃z∈unitSphere n,
        y∈ball q (c₁*b k*P.radius δ i q)∧z∈ball q (c₁*b k*P.radius δ i q)∧
        ε k*b k<(P.A i).value y-(P.A i).value z)→q∈Ebad i k
  majorant:ℕ→ℝ
  majorant_nonneg:∀k,0≤majorant k
  majorant_sum:Summable majorant
  globalException:∀k,∀ᶠ i in atTop,(P.area i).real (Ebad i k)≤majorant k

end YauGap.Limit
