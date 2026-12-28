module

public import YauGap.Rotation.ProjectedGradientDistanceTransport
public import YauGap.Sampling.VolumeSphereGrowth
public import YauGap.Rotation.ExponentialGreenHaarAverage
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public noncomputable section
open Filter Function MeasureTheory MeasureTheory.Measure Set Metric YauGap Geometry Sampling Hodge Harmonic
open scoped ContDiff Topology ENNReal NNReal InnerProductSpace
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => E (n+2)
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

def projectedGradientBall (y:S) (h:ℝ) : Set S :=
  {x|sphericalRotationDistance y x<h}

theorem projectedGradientBall_measurable (y:S) (h:ℝ) : MeasurableSet (projectedGradientBall y h) :=
  measurableSet_lt ((Real.continuous_arccos.comp (continuous_const.inner continuous_subtypeVal)).measurable)
    measurable_const

theorem rotationDistance_le_two_chord (y x:S) :
    sphericalRotationDistance y x≤2*dist (y:V) (x:V) := by
  let l:=sphericalRotationDistance y x
  have hl:0≤l:=Real.arccos_nonneg _
  have hlπ:l≤Real.pi:=Real.arccos_le_pi _
  have hy:‖(y:V)‖=1:=mem_sphere_zero_iff_norm.mp y.property
  have hx:‖(x:V)‖=1:=mem_sphere_zero_iff_norm.mp x.property
  have hi:|⟪(y:V),(x:V)⟫_ℝ|≤1:=(abs_real_inner_le_norm _ _).trans_eq (by rw [hy,hx,mul_one])
  have hcos:Real.cos l=⟪(y:V),(x:V)⟫_ℝ:=Real.cos_arccos (abs_le.mp hi).1 (abs_le.mp hi).2
  have hsin:0≤Real.sin (l/2):=Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
  have hdist:dist (y:V) (x:V)=2*Real.sin (l/2):=by
    have hh:dist (y:V) (x:V)^2=(2*Real.sin (l/2))^2:=by
      rw [dist_eq_norm,norm_sub_sq_real,hy,hx,←hcos]
      have h := Real.cos_two_mul (l/2)
      rw [show 2*(l/2)=l by ring] at h
      nlinarith [Real.sin_sq_add_cos_sq (l/2)]
    nlinarith [dist_nonneg (x:=(y:V)) (y:=(x:V)), mul_nonneg (by norm_num : 0≤(2:ℝ)) hsin]
  have hs := Real.mul_le_sin (show 0≤l/2 by positivity) (show l/2≤Real.pi/2 by linarith)
  have hp := (mul_le_mul_of_nonneg_left hs Real.pi_pos.le)
  have he:Real.pi*(2/Real.pi*(l/2))=l:=by field_simp [Real.pi_pos.ne']
  rw [he] at hp
  rw [hdist]
  exact hp.trans ((mul_le_mul_of_nonneg_right Real.pi_le_four hsin).trans_eq (by ring))

/-- Nonzero, dimensional lower mass of the actual geodesic ball in the
normalized Euclidean Hausdorff sphere, rather than a surrogate coordinate
volume. The chord-ball bound transfers by the exact arccos comparison. -/
theorem projectedGradientBall_probability_lower :
    ∃ a:ℝ,0<a ∧ ∀ (y:S) (h:ℝ),0<h→h≤1→
      ENNReal.ofReal (a*h^(n+1))≤ρ (projectedGradientBall y h) := by
  let α := volumeChartUnitBall (n+1)
  let m := roundVolume n univ
  have hα0:α≠0:=ne_of_gt (volumeChartUnitBall_pos (n+1))
  have hαf:α≠⊤:=(volumeChartUnitBall_lt_top (n+1)).ne
  have hm0:m≠0:=by
    have h:=roundVolume_mass_pos n
    intro he
    change 0<m.toReal at h
    rw [he,ENNReal.toReal_zero] at h
    exact (lt_irrefl _ h)
  have hmf:m≠⊤:=measure_ne_top _ _
  let a := α.toReal/(m.toReal*(4:ℝ)^(n+1))
  have ha:0<a:=div_pos (ENNReal.toReal_pos hα0 hαf) (mul_pos (ENNReal.toReal_pos hm0 hmf) (by positivity))
  refine ⟨a,ha,fun y h hh hh₁=>?_⟩
  let C : Set S := Subtype.val ⁻¹' ball (y:V) (h/2)
  have hsub : C⊆projectedGradientBall y h:=by
    intro x hx
    have hx':dist (x:V) (y:V)<h/2:=hx
    have H:=rotationDistance_le_two_chord y x
    rw [dist_comm] at H
    exact lt_of_le_of_lt H (by linarith)
  have hCvol : roundVolume n C=(μHE[n+1]:Measure V) (sphere (0:V) 1∩ball (y:V) (h/2)):=by
    unfold roundVolume
    rw [comap_subtypeVal_apply isClosed_sphere.measurableSet]
    congr 1
    ext z; simp [C,and_comm]
  have hGrowth := (euclideanHausdorff_sphere_cap_growth (y:V)
    (mem_sphere_zero_iff_norm.mp y.property) (n+1) (by simp : Module.finrank ℝ V=n+1+1)
    (r:=h/2) (by positivity) (by linarith)).1
  rw [←hCvol] at hGrowth
  rw [sphericalProbability_eq_roundProbability_all, roundProbability,smul_apply,smul_eq_mul]
  change ENNReal.ofReal (a*h^(n+1))≤m⁻¹*roundVolume n (projectedGradientBall y h)
  calc
    _=m⁻¹*(α*ENNReal.ofReal ((h/2/2)^(n+1))) := by
      rw [←ENNReal.ofReal_toReal hαf,←ENNReal.ofReal_toReal hmf,←ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hm0 hmf),
        ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [a]
      rw [div_div,show (2:ℝ)*2=4 by norm_num,div_pow]
      field_simp
    _≤m⁻¹*roundVolume n C := mul_le_mul' le_rfl hGrowth
    _≤_ := mul_le_mul' le_rfl (measure_mono hsub)

/-- Normalized geodesic-volume averaging is dominated by the actual
short Haar pushforward at twice the radius. This is a measure inequality,
so it applies to all nonnegative measurable integrands. -/
def projectedGradientBallProbability (y:S) (h:ℝ) : Measure S :=
  (ρ (projectedGradientBall y h))⁻¹ • (ρ).restrict (projectedGradientBall y h)

theorem projectedGradientBall_haar_domination (hn:2≤n) :
    ∃ δ C:ℝ,0<δ ∧ 0<C ∧ ∀ (y:S) {v:V},‖v‖=1→⟪(y:V),v⟫_ℝ=0→
      ∀ {μ:Measure G} [IsHaarMeasure μ] [IsProbabilityMeasure μ] [IsMulRightInvariant μ]
        {ν:Measure (orthogonalStabilizer (y:V))} [IsHaarMeasure ν] [IsProbabilityMeasure ν]
        {h:ℝ},0<h→h<δ→
        MeasurableSet (shortRotationBall V (2*h))→μ (shortRotationBall V (2*h))≠0→
        projectedGradientBallProbability y h≤
          ENNReal.ofReal C • (shortHaarProbability μ (2*h)).map (rotationEvaluation y) := by
  obtain ⟨a,ha,hLower⟩:=projectedGradientBall_probability_lower (n:=n)
  obtain ⟨δ,cK,CK,cA,CA,hδ,hcK,hCK,hcA,hCA,hcomp⟩:=sphericalShortHaarKernel_comparison n hn
  let k := cK*(1/4:ℝ)^((n:ℝ)*(n+1)/4)/(2:ℝ)^(n+1)
  have hk:0<k:=by dsimp [k];positivity
  let C:=1/(a*k)
  have hC:0<C:=by dsimp [C];positivity
  refine ⟨min (δ/2) 1,C,lt_min (by positivity) zero_lt_one,hC,?_⟩
  -- Existential order: δ, C, positive δ, positive C.
  intro y v hv hyv μ _ _ _ ν _ _ h hh hδ' hB hBt
  let B:=projectedGradientBall y h
  let K:=sphericalShortHaarKernel μ ν v (2*h)
  have hδh:2*h<δ:=by linarith [hδ'.trans_le (min_le_left (δ/2) 1)]
  have hh₁:h≤1:=hδ'.le.trans (min_le_right _ _)
  have hKm:Measurable K:=sphericalShortHaarKernel_measurable y hv hyv (μ:=μ) (ν:=ν) hB
  rw [shortHaarProbability_map y hv hyv (μ:=μ) (ν:=ν) hB hBt]
  unfold projectedGradientBallProbability
  rw [←withDensity_smul _ hKm.ennreal_ofReal,←withDensity_const,←withDensity_indicator (projectedGradientBall_measurable y h)]
  apply withDensity_mono
  apply ae_of_all
  intro x
  by_cases hx:x∈B
  · rw [indicator_of_mem hx]
    have hK: k/h^(n+1)≤K x := by
      have hlt:sphericalRotationDistance y x<h:=hx
      have hEdge:=edgeWeight_inner_lower n (t:=2*h) (l:=sphericalRotationDistance y x) (by positivity) (by linarith)
      have H: cK*(edgeWeight n (sphericalRotationDistance y x/(2*h))/(2*h)^(n+1))≤K x:=
        (hcomp (EuclideanSpace.basisFun (Fin (n+2)) ℝ) y x hv hyv (μ:=μ) (ν:=ν)
          (by positivity) hδh).1
      apply le_trans _ H
      dsimp [k]
      rw [mul_pow,mul_div_assoc]
      have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hEdge (by positivity : 0≤(2*h)^(n+1))) hcK.le
      convert h using 1 <;> simp only [mul_pow] <;> field_simp <;> ring
    have hL : ENNReal.ofReal (a*h^(n+1))≤ρ B:=hLower y h hh hh₁
    apply (ENNReal.inv_le_inv.mpr hL).trans
    rw [←ENNReal.ofReal_inv_of_pos (by positivity : 0<a*h^(n+1))]
    apply le_trans _ (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hK))
    rw [←ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    field_simp <;> norm_num
  · rw [indicator_of_notMem hx]
    exact bot_le

end YauGap.Rotation
