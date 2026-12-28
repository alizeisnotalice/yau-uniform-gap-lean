module

public import YauGap.Sampling.LocalGreenLocalValueVolume
public import YauGap.Sampling.LocalGreenLocalValueCap
public import YauGap.Sampling.VolumeSphereLocal

/-! # Actual surface and volume primary cap moduli -/

@[expose] public noncomputable section
open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology MeasureTheory
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
variable {n : ℕ}

theorem localChord_sphereVolume_growth (n:ℕ) :
    ∃ K:ℝ,0<K ∧ ∀ (x:E (n+2)),‖x‖=1→∀s:ℝ,0<s→s≤1→
      sphereVolume n (closedBall x s)≤ENNReal.ofReal (K*s^(n+1)) := by
  let η:=sphereVolume n
  letI : IsFiniteMeasure η:=finite_sphereVolume n
  let A:ℝ:=(4:ℝ)^(n+1)*(volumeChartUnitBall (n+1)).toReal
  let K:=1+A+4^(n+1)*(η univ).toReal
  have hA:0≤A:=by dsimp [A]; positivity
  have hK:0<K:=by dsimp [K]; positivity
  refine ⟨K,hK,?_⟩
  intro x hx s hs hs1
  by_cases hsmall:s≤1/4
  · let x':sphere (0:E (n+2)) 1:=⟨x,by simpa only [mem_sphere,dist_zero_right] using hx⟩
    have hdim : Module.finrank ℝ (E (n+2))=(n+1)+1:=finrank_euclideanSpace_fin
    have h:=samplingSphereVolume_closedBall_growth (n+1) hdim x' hs (by linarith)
    have hmap : (samplingSphereVolume (F:=E (n+2)) (n+1)).map Subtype.val=η:=by
      rw [map_samplingSphereVolume]
      congr 1
      ext y
      simp only [mem_sphere,dist_zero_right,η,sphereVolume,Absorption.sphereMeasure,mem_setOf_eq]
    have hpre : Subtype.val ⁻¹' closedBall x s=closedBall x' s:=rfl
    rw [←hpre,←Measure.map_apply measurable_subtype_coe isClosed_closedBall.measurableSet,hmap] at h
    exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by dsimp [K];linarith [show 0≤(4:ℝ)^(n+1)*(η univ).toReal by positivity]) (pow_nonneg hs.le _)))
  · have h4:1≤4*s:=by linarith
    have hp:1≤(4*s)^(n+1):=one_le_pow₀ h4
    have hmass : (η univ).toReal≤K*s^(n+1):=by
      calc
        _≤(η univ).toReal*(4*s)^(n+1):=le_mul_of_one_le_right ENNReal.toReal_nonneg hp
        _=(4^(n+1)*(η univ).toReal)*s^(n+1):=by rw [mul_pow];ring
        _≤_:=mul_le_mul_of_nonneg_right (by dsimp [K];linarith) (pow_nonneg hs.le _)
    refine (measure_mono (subset_univ _)).trans ?_
    rw [←ENNReal.ofReal_toReal (measure_lt_top η univ).ne]
    exact ENNReal.ofReal_le_ofReal hmass

/-- True primary spherical-volume cap integral. -/
theorem localChordVolume_cap_lipschitz (hn:2≤n) :
    ∃ C:ℝ,0<C ∧ ∀ (p x z:E (n+2)) (hx:‖x‖=1) (hz:‖z‖=1)
      {R B:ℝ},0<R→R≤1/2→x∈ball p (R/4)→z∈ball p (R/4)→0≤B→
      ∀ charge:E (n+2)→ℝ,Measurable charge→(∀y∈localSphereCapSet p R,|charge y|≤B)→
      |localChordPotential n (sphereVolume n) (localSphereCapSet p R) charge x-
        localChordPotential n (sphereVolume n) (localSphereCapSet p R) charge z|≤C*B*R*dist x z := by
  obtain ⟨K,hK,hGrowth⟩:=localChord_sphereVolume_growth n
  obtain ⟨C,hC,H⟩:=localChordPotential_volume_lipschitz hn
  refine ⟨2*C*K,by positivity,?_⟩
  intro p x z hx hz R B hR hR1 hxP hzP hB charge hm hCharge
  by_cases he:x=z
  · subst z
    simp
  have hd : 0<dist x z:=dist_pos.mpr he
  have hdR : 3*dist x z≤2*R:=by
    linarith [dist_triangle x p z,mem_ball.mp hxP,mem_ball.mp hzP,dist_comm p z]
  have hSp : ∀y∈localSphereCapSet p R,‖y‖=1∧dist y x<2*R∧dist y z<2*R:=by
    intro y hy
    refine ⟨hy.2,?_,?_⟩
    · linarith [dist_triangle y p x,mem_ball.mp hy.1,mem_ball.mp hxP,dist_comm p x]
    · linarith [dist_triangle y p z,mem_ball.mp hy.1,mem_ball.mp hzP,dist_comm p z]
  have h:=H (sphereVolume n) (localSphereCapSet p R) (measurableSet_localSphereCapSet p R)
    x z hx hz (by positivity :0<2*R) (by linarith :2*R≤1) hK.le hB hd hdR hSp
    (fun w hw s hs hsR=>hGrowth w (by
      rcases (mem_insert_iff.mp hw) with h|h
      · subst w;exact hx
      · have h' := mem_singleton_iff.mp h
        subst w;exact hz) s hs (by linarith))
    charge hm hCharge
  exact h.trans_eq (by ring)

/-- True primary surface cap integral, with uniform growth at each target. -/
theorem localChordSurface_cap_log_modulus (hn:2≤n) :
    ∃ C:ℝ,0<C ∧ ∀ {M:Set (E (n+2))} (hM:Hypersurface M) (c:ℝ≥0∞) (hc:c≠⊤)
      (p x z:E (n+2)) (hx:‖x‖=1) (hz:‖z‖=1)
      {R K B:ℝ},0<R→R≤1/2→x∈ball p (R/4)→z∈ball p (R/4)→0≤K→0≤B→
      (∀w∈({x,z}:Set (E (n+2))),∀s:ℝ,0<s→s≤2*R→(c•surfaceMeasure M).real (closedBall w s)≤K*s^n)→
      ∀charge:E (n+2)→ℝ,Measurable charge→(∀y∈localSphereCapSet p R∩M,|charge y|≤B)→
      0<dist x z→
      |localChordPotential n (c•surfaceMeasure M) (localSphereCapSet p R) charge x-
        localChordPotential n (c•surfaceMeasure M) (localSphereCapSet p R) charge z|≤
        C*K*B*dist x z*(1+Real.log (2*R/dist x z)) := by
  obtain ⟨C,hC,H⟩:=localChordPotential_log_modulus hn
  refine ⟨C,hC,?_⟩
  intro M hM c hc p x z hx hz R K B hR hR1 hxP hzP hK hB hGrowth charge hm hCharge hd
  let η:=c•surfaceMeasure M
  letI : IsFiniteMeasure η:=localCancellation_finite_measure hM hc
  let S:=localSphereCapSet p R∩M
  have hS:= (measurableSet_localSphereCapSet p R).inter hM.1.measurableSet
  have hM_ae : ∀ᵐ y∂η,y∈M:=Measure.ae_smul_measure (ae_restrict_mem hM.1.measurableSet) c
  have hSS : η.restrict (localSphereCapSet p R)=η.restrict S := by
    apply Measure.restrict_congr_set
    filter_upwards [hM_ae] with y hy
    change (y∈localSphereCapSet p R)↔(y∈localSphereCapSet p R∧y∈M)
    simp [hy]
  have hPot : localChordPotential n η (localSphereCapSet p R) charge=localChordPotential n η S charge := by
    funext w
    unfold localChordPotential
    rw [hSS]
  have hdR : 3*dist x z≤2*R:=by
    linarith [dist_triangle x p z,mem_ball.mp hxP,mem_ball.mp hzP,dist_comm p z]
  have hSp : ∀y∈S,‖y‖=1∧dist y x<2*R∧dist y z<2*R:=by
    intro y hy
    refine ⟨hy.1.2,?_,?_⟩
    · linarith [dist_triangle y p x,mem_ball.mp hy.1.1,mem_ball.mp hxP,dist_comm p x]
    · linarith [dist_triangle y p z,mem_ball.mp hy.1.1,mem_ball.mp hzP,dist_comm p z]
  have hG : ∀w∈({x,z}:Set (E (n+2))),∀s:ℝ,0<s→s≤2*R→η (closedBall w s)≤ENNReal.ofReal (K*s^n):=by
    intro w hw s hs hsR
    rw [←ENNReal.ofReal_toReal (measure_lt_top η _).ne]
    exact ENNReal.ofReal_le_ofReal (hGrowth w hw s hs hsR)
  rw [hPot]
  exact H η S hS x z hx hz (by positivity :0<2*R) (by linarith :2*R≤1) hK hB hd hdR hSp hG charge hm hCharge

end YauGap.Sampling
