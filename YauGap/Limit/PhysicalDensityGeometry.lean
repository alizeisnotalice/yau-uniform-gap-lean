module

public import YauGap.Limit.FinitePhysicalCover
public import YauGap.Sampling.VolumeMinimalGrowth
public import YauGap.Spectral.NormalChainSphereBallChart

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators Classical
open Filter MeasureTheory Metric Set
namespace YauGap.Limit
open Harmonic Sampling

variable {n:ℕ}

/-- The actual capped radius of the scaled induced surface area,
in ambient chord distance (equal to the sphere-subtype radius). -/
def physicalDensityRadius (M:Set (E (n+2)))(κ σ δ:ℝ) : E (n+2)→ℝ :=
  densityRadius (ENNReal.ofReal κ • surfaceMeasure M) n σ δ

theorem physicalDensityRadius_eq_subtype {M:Set (E (n+2))}(hM:Hypersurface M)
    (κ σ δ:ℝ)(x:sphere (0:E (n+2)) 1):
    physicalDensityRadius M κ σ δ x.val =
      densityRadius (volumeSphereTraceMeasure M (ENNReal.ofReal κ)) n σ δ x:=by
  let μ:=volumeSphereTraceMeasure M (ENNReal.ofReal κ)
  have hMap:=map_volumeSphereTraceMeasure hM (ENNReal.ofReal κ)
  have hMass (r:ℝ):μ (closedBall x r) =
      (ENNReal.ofReal κ • surfaceMeasure M) (closedBall x.val r):=by
    rw[←hMap,Measure.map_apply measurable_subtypeVal measurableSet_closedBall]
    rfl
  unfold physicalDensityRadius densityRadius
  congr 1
  congr 1
  ext r
  unfold criticalRadii
  change _ ∧ _ ≤ _ ↔ _ ∧ _ ≤ μ (closedBall x r)
  rw[hMass]

/-- Constants for true minimal surface growth and nearby critical radii,
chosen once per dimension. -/
def physicalGrowthConstant (n:ℕ):ℝ:=Real.exp ((n:ℝ)/4)*2^n

def physicalRadiusConstant (n:ℕ):ℝ:=4+2*physicalGrowthConstant n*2^n

theorem physicalGrowthConstant_ge_one (n:ℕ):1≤physicalGrowthConstant n:=by
  unfold physicalGrowthConstant
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp_iff.mpr (by positivity))
    (one_le_pow₀ (by norm_num))

theorem physicalRadiusConstant_ge_one (n:ℕ):1≤physicalRadiusConstant n:=by
  unfold physicalRadiusConstant
  have h:=physicalGrowthConstant_ge_one n
  linarith [mul_nonneg (show 0≤physicalGrowthConstant n by linarith) (pow_nonneg (by norm_num : (0:ℝ)≤2) n)]

/-- Uniform radius positivity on the physical sphere at each fixed
surface, and literal upper cap. No uniform lower radius in the sequence. -/
theorem physicalDensityRadius_positive {M:Set (E (n+2))}(hM:Hypersurface M)
    (hn:0<n)(κ:ℝ){σ δ:ℝ}(hσ:0<σ)(hδ:0<δ)(hδ₁:δ≤1):
    ∃ a>0,∀q∈unitSphere n,a≤physicalDensityRadius M κ σ δ q ∧
      physicalDensityRadius M κ σ δ q≤δ:=by
  let μ:=volumeSphereTraceMeasure M (ENNReal.ofReal κ)
  letI:IsFiniteMeasure μ:=volumeSphereTraceMeasure_isFinite hM ENNReal.ofReal_ne_top
  have hMon:RadialMassGrowth μ n δ (physicalGrowthConstant n):=
    radialMassGrowth_volumeSphereTraceMeasure hM _ ENNReal.ofReal_ne_top hδ₁
  obtain ⟨a,ha,hLower⟩:=densityRadius_uniform_pos_of_radial_growth μ hn hσ hδ
    ((zero_le_one: (0:ℝ)≤1).trans (physicalGrowthConstant_ge_one n)) hMon
  refine ⟨a,ha,fun q hq=>⟨?_,densityRadius_le_cap _ _ _ _ _ hδ.le⟩⟩
  let x:sphere (0:E (n+2)) 1:=⟨q,mem_sphere_zero_iff_norm.mpr hq⟩
  exact (physicalDensityRadius_eq_subtype hM κ σ δ x).symm ▸ hLower x

/-- Exact comparison of the genuine density radius on nearby physical
points. The same estimate includes capped radii. -/
theorem physicalDensityRadius_near {M:Set (E (n+2))}(hM:Hypersurface M)
    (hn:0<n)(κ:ℝ){σ δ:ℝ}(hσ:0<σ)(hδ:0<δ)(hδ₁:δ≤1)
    {x y:E (n+2)}(hx:x∈unitSphere n)(hy:y∈unitSphere n)
    (hxy:dist y x≤physicalDensityRadius M κ σ δ x/4):
    physicalDensityRadius M κ σ δ x/physicalRadiusConstant n≤physicalDensityRadius M κ σ δ y ∧
    physicalDensityRadius M κ σ δ y≤physicalRadiusConstant n*physicalDensityRadius M κ σ δ x:=by
  let μ:=volumeSphereTraceMeasure M (ENNReal.ofReal κ)
  letI:IsFiniteMeasure μ:=volumeSphereTraceMeasure_isFinite hM ENNReal.ofReal_ne_top
  let X:sphere (0:E (n+2)) 1:=⟨x,mem_sphere_zero_iff_norm.mpr hx⟩
  let Y:sphere (0:E (n+2)) 1:=⟨y,mem_sphere_zero_iff_norm.mpr hy⟩
  have hX:=physicalDensityRadius_eq_subtype hM κ σ δ X
  have hY:=physicalDensityRadius_eq_subtype hM κ σ δ Y
  change physicalDensityRadius M κ σ δ x=densityRadius μ n σ δ X at hX
  change physicalDensityRadius M κ σ δ y=densityRadius μ n σ δ Y at hY
  rw[hX,hY]
  rw[hX] at hxy
  have hXY:dist Y X≤densityRadius μ n σ δ X/4:=hxy
  have hA:=physicalGrowthConstant_ge_one n
  have hMon:RadialMassGrowth μ n δ (physicalGrowthConstant n):=
    radialMassGrowth_volumeSphereTraceMeasure hM _ ENNReal.ofReal_ne_top hδ₁
  obtain ⟨a,ha,hLow⟩:=densityRadius_uniform_pos_of_radial_growth μ hn hσ hδ
    ((zero_le_one: (0:ℝ)≤1).trans hA) hMon
  have hPos:=ha.trans_le (hLow X)
  refine ⟨densityRadius_near_lower μ hn hσ hδ.le (zero_le_one.trans hA) hMon hPos hXY,?_⟩
  apply (densityRadius_near_upper μ hn hσ hδ.le hA hMon hPos hXY).trans
  unfold physicalRadiusConstant
  apply mul_le_mul_of_nonneg_right _ hPos.le
  have hNon:0≤physicalGrowthConstant n*2^n:=mul_nonneg (zero_le_one.trans hA) (by positivity)
  linarith

/-- Smaller balls are genuinely below the threshold defining the
radius; no doubling assumption beyond the actual density definition. -/
theorem physicalDensity_small_mass {M:Set (E (n+2))}(hM:Hypersurface M)
    (κ:ℝ){σ δ t:ℝ}(hσ:0<σ)(hδ:0<δ)
    {x:E (n+2)}(ht:0<t)(htd:t<physicalDensityRadius M κ σ δ x):
    (ENNReal.ofReal κ • surfaceMeasure M) (closedBall x t) ≤
      ENNReal.ofReal (σ*(physicalDensityRadius M κ σ δ x)^(n-1)):=by
  unfold physicalDensityRadius at *
  refine (closedBall_measure_lt_threshold_of_lt_densityRadius hδ.le ht htd).le.trans ?_
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.le htd.le _) hσ.le)

end YauGap.Limit
