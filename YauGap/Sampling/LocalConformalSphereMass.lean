module

public import YauGap.Sampling.LocalConformalPotentialLimit
public import YauGap.Sampling.LocalSphereAnnulusPositive

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ}

theorem localConformal_sphere_growth (n : ℕ) :
    ∃ C>0,∀ (z : E (n+2)) (s : ℝ),0<s→s≤1/4→
      sphereVolume n (ball z s)≤ENNReal.ofReal (C*s^(n+1)) := by
  let W:=((2:ℝ≥0∞)^(n+1)*volumeChartUnitBall (n+1))
  let C:=W.toReal*2^(n+1)
  have hWfin : W≠⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (volumeChartUnitBall_lt_top _).ne
  have hWpos : 0<W := ENNReal.mul_pos (by positivity) (volumeChartUnitBall_pos _).ne'
  have hC : 0<C := mul_pos (ENNReal.toReal_pos hWpos.ne' hWfin) (by positivity)
  refine ⟨C,hC,?_⟩
  intro z s hs hs1
  have hSphere : ∀ᵐ y ∂sphereVolume n,y∈unitSphere n :=
    ae_restrict_mem (isCompact_unitSphere n).measurableSet
  by_cases h : (ball z s∩unitSphere n).Nonempty
  · obtain ⟨p,hp,hpS⟩:=h
    have hSub : ball z s⊆ball p (2*s) := by
      intro y hy
      rw [mem_ball] at *
      have hTri := dist_triangle y z p
      rw [dist_comm z p] at hTri
      linarith
    have heq : sphereVolume n (ball p (2*s))=(μHE[n+1] : Measure (E (n+2)))
        (sphere 0 1∩ball p (2*s)) := by
      rw [sphereVolume_eq_hausdorff_restrict,Measure.restrict_apply measurableSet_ball,inter_comm]
    refine (measure_mono hSub).trans ?_
    rw [heq]
    have hB := (euclideanHausdorff_sphere_cap_growth p hpS (n+1) (by simp)
      (by positivity : 0<2*s) (by linarith : 2*s≤1/2)).2
    refine hB.trans_eq ?_
    change W*ENNReal.ofReal ((2*s)^(n+1))=ENNReal.ofReal (C*s^(n+1))
    rw [←ENNReal.ofReal_toReal hWfin,←ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1
    dsimp [C];rw [mul_pow];ring
  · have h0 : sphereVolume n (ball z s)=0 := by
      apply measure_mono_null (t:=(unitSphere n)ᶜ)
      · exact fun y hy hS=>h ⟨y,hy,hS⟩
      · exact hSphere
    rw [h0]
    exact bot_le

theorem localConformal_sphere_integrable (n : ℕ) (hn : 2≤n) (p : E (n+2)) :
    Integrable (localConformalGreen n p) (sphereVolume n) := by
  let : IsFiniteMeasure (sphereVolume n) := finite_sphereVolume n
  obtain ⟨C,hC,h⟩:=localConformal_sphere_growth n
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  exact localConformalGreen_integrable n (n+1) hn (by push_cast;linarith)
    (sphereVolume n) p (by norm_num : 0<(1/8:ℝ)) hC.le (by simpa only [show 2*(1/8:ℝ)=1/4 by norm_num] using h)

noncomputable def localConformalNormalizer (n : ℕ) (p : E (n+2)) : ℝ :=
  localConformalMass n*(∫ y,localConformalGreen n p y ∂sphereVolume n)

/-- A strictly positive actual source normalization, bounded below
independently of its pole. -/
theorem localConformalNormalizer_lower (n : ℕ) (hn : 2≤n) :
    ∃ b>0,∀ p : E (n+2),‖p‖=1→b≤localConformalNormalizer n p := by
  let : IsFiniteMeasure (sphereVolume n):=finite_sphereVolume n
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hMass : 0<localConformalMass n := by
    unfold localConformalMass localConformalExponent
    exact mul_pos (by linarith) (by linarith)
  have hν : 0<(sphereVolume n).real univ := by
    have hPos : 0<sphereVolume n univ := by
      let p:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ) 0
      have hp : ‖p‖=1 := (EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one 0
      let r:ℝ:=1/4
      have h := (euclideanHausdorff_sphere_cap_growth p hp (n+1) (by simp) (by dsimp [r];norm_num : 0<r)
        (by dsimp [r];norm_num : r≤1/2)).1
      rw [←inter_comm,←Measure.restrict_apply measurableSet_ball,←sphereVolume_eq_hausdorff_restrict] at h
      exact (ENNReal.mul_pos (volumeChartUnitBall_pos _).ne' (ENNReal.ofReal_pos.mpr (by dsimp [r];positivity)).ne').trans_le
        (h.trans (measure_mono (subset_univ _)))
    exact ENNReal.toReal_pos hPos.ne' (measure_ne_top _ _)
  let b:=localConformalMass n*2^(-((n:ℝ)-1))*(sphereVolume n).real univ
  refine ⟨b,by dsimp [b];positivity,?_⟩
  intro p hp
  have hOn : ∀ᵐ y ∂sphereVolume n,y∈unitSphere n := ae_restrict_mem (isCompact_unitSphere n).measurableSet
  have hNo : ∀ᵐ y ∂sphereVolume n,y≠p := by
    rw [ae_iff]
    simpa [sphereVolume] using Absorption.sphereMeasure_singleton p
  have hInt := localConformal_sphere_integrable n hn p
  have hLe : (∫ y,(2:ℝ)^(-((n:ℝ)-1)) ∂sphereVolume n)≤
      ∫ y,localConformalGreen n p y ∂sphereVolume n := by
    apply integral_mono_ae (integrable_const _) hInt
    filter_upwards [hOn,hNo] with y hy hne
    have hDist : dist y p≤2 := by rw [dist_eq_norm];exact (norm_sub_le _ _).trans_eq (by rw [hp,show ‖y‖=1 from hy];norm_num)
    exact Real.rpow_le_rpow_of_nonpos (dist_pos.mpr hne) hDist (by linarith)
  rw [integral_const,smul_eq_mul] at hLe
  unfold localConformalNormalizer
  exact (show b=localConformalMass n*((sphereVolume n).real univ*2^(-((n:ℝ)-1))) by dsimp [b];ring).le.trans
    (mul_le_mul_of_nonneg_left hLe hMass.le)

end YauGap.Sampling
