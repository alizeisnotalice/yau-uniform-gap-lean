module

public import YauGap.Sampling.LocalSphereCapKernel
public import YauGap.Sampling.LocalConformalSphereMass
public import YauGap.Sampling.LocalRadialCancellationFirstOrder

@[expose] public section
namespace YauGap.Sampling

open YauGap.Geometry YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ENNReal InnerProductSpace

variable {n : ℕ}

/-- Pointwise order-two to order-one estimate on the actual near
sphere-volume row, including the zero-valued diagonal convention. -/
theorem localConformalGreen_order_two_bound (n : ℕ) (hn : 2≤n)
    (w y : E (n+2)) {R : ℝ} (hR : 0<R) (hDist : dist y w<2*R) :
    ENNReal.ofReal (localConformalGreen n w y)≤
      ENNReal.ofReal (2*R)*localInversePower (n:ℝ) R w y := by
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  by_cases he : y=w
  · subst y
    rw [localConformalGreen,dist_self,Real.zero_rpow (show -((n:ℝ)-1)≠0 by linarith),ENNReal.ofReal_zero]
    exact bot_le
  · have hs : 0<dist y w:=dist_pos.mpr he
    unfold localConformalGreen localInversePower
    rw [indicator_of_mem (show (w,y)∈{q:E (n+2)×E (n+2)|0<dist q.2 q.1∧dist q.2 q.1<2*R}
      from ⟨hs,hDist⟩),←ENNReal.ofReal_mul (by positivity : 0≤2*R)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _=(dist y w)^(-(n:ℝ))*dist y w := by
        rw [show -((n:ℝ)-1)=-(n:ℝ)+1 by ring,Real.rpow_add hs,Real.rpow_one]
      _≤(dist y w)^(-(n:ℝ))*(2*R) :=
        mul_le_mul_of_nonneg_left hDist.le (Real.rpow_nonneg hs.le _)
      _=_ := by ring

/-- The true spherical cap kernel has integrated order-two volume row
on every near pole. The constant depends only on the dimension. -/
theorem localSphereCapKernel_volume_row (n : ℕ) (hn : 2≤n) :
    ∃ C>0,∀ (p w : E (n+2)) (hp : ‖p‖=1) (hw : ‖w‖=1)
      {R : ℝ},0<R→R≤1/8→w∈ball p (R/2)→
      (∫⁻ y in localSphereCapSet p (R/4),localSphereCapKernel n R p y w ∂sphereVolume n)≤
        ENNReal.ofReal (C*R^2) := by
  obtain ⟨K,hK,hGrowth⟩:=localConformal_sphere_growth n
  let C:=K*2^(n+1)*4
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro p w hp hw R hR hR1 hwB
  let ν:=sphereVolume n
  let η:=ν.restrict (localSphereCapSet p (R/4))
  have hη : ∀ᵐ y ∂η,y∈localSphereCapSet p (R/4) :=
    ae_restrict_mem (measurableSet_localSphereCapSet p (R/4))
  have hwB' : w∈localSphereCapSet p R :=
    ⟨ball_subset_ball (by linarith) hwB,hw⟩
  have hBound : ∀ᵐ y ∂η,localSphereCapKernel n R p y w≤
      ENNReal.ofReal (2*R)*localInversePower (n:ℝ) R w y := by
    filter_upwards [hη] with y hy
    have hyB : y∈localSphereCapSet p R:=⟨ball_subset_ball (by linarith) hy.1,hy.2⟩
    have hDist : dist y w<2*R := by
      have ht:=dist_triangle y p w
      rw [dist_comm p w] at ht
      linarith [mem_ball.mp hy.1,mem_ball.mp hwB]
    have hG : localSphereCapGreen n R p y w≤localConformalGreen n w y := by
      unfold localSphereCapGreen
      have h0 : 0≤localConformalGreen n (localSphereReflection p y (localSphereCapLevel R)) w :=
        Real.rpow_nonneg dist_nonneg _
      have hα : 0<localSphereReflectionFactor p y (localSphereCapLevel R) :=
        zero_lt_one.trans (localSphereReflectionFactor_gt_one p y hp hy.2
          (localSphereCapLevel_range hR (by linarith)).1 (localSphereCapLevel_range hR (by linarith)).2
          ((localSphereCapLevel_mem p y hp hy.2 hR).1 hyB.1))
      have he : localConformalGreen n y w=localConformalGreen n w y := by
        unfold localConformalGreen;rw [dist_comm]
      rw [he]
      exact sub_le_self _ (mul_nonneg (Real.rpow_nonneg hα.le _) h0)
    rw [localSphereCapKernel_eq n R p y w hyB hwB']
    exact (ENNReal.ofReal_le_ofReal hG).trans (localConformalGreen_order_two_bound n hn w y hR hDist)
  have hRow := localInversePower_firstOrder_bound ν (n+1) (by omega) w hK.le hR
    (fun s hs hsr=>hGrowth w s hs (by linarith))
  rw [Nat.cast_add_one,show (n:ℝ)+1-1=n by ring] at hRow
  calc
    _≤∫⁻ y,ENNReal.ofReal (2*R)*localInversePower (n:ℝ) R w y ∂η := lintegral_mono_ae hBound
    _≤∫⁻ y,ENNReal.ofReal (2*R)*localInversePower (n:ℝ) R w y ∂ν :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _=ENNReal.ofReal (2*R)*(∫⁻ y,localInversePower (n:ℝ) R w y ∂ν) := by
      have hm : Measurable (fun y=>localInversePower (n:ℝ) R w y) :=
        (measurable_localInversePower _ _).comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hm]
    _≤ENNReal.ofReal (2*R)*ENNReal.ofReal (K*2^(n+1)*2*R) :=
      mul_le_mul_right hRow _
    _=ENNReal.ofReal (C*R^2) := by
      rw [←ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [C];ring

end YauGap.Sampling
