module

public import YauGap.Sampling.LocalSphereAnnulusMass

@[expose] public section

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

variable {n : ℕ}

/-- Every nonpolar squared chord occurs on the actual round sphere. -/
theorem localChordCoordinate_exists (p : E (n+2)) (hp : ‖p‖=1) {q : ℝ}
    (hq : q∈Ioo 0 4) : ∃ y∈unitSphere n,localChordCoordinate p y=q := by
  let T:=((ℝ∙p)ᗮ : Submodule ℝ (E (n+2)))
  have hp0 : p≠0 := by intro h; simp [h] at hp
  letI : Fact (Module.finrank ℝ (E (n+2))=n+1+1) := ⟨by simp⟩
  have hDim : Module.finrank ℝ T=n+1 := Submodule.finrank_orthogonal_span_singleton hp0
  have hT : 0<Module.finrank ℝ T := by rw [hDim];omega
  letI : Nontrivial T := Module.finrank_pos_iff.mp hT
  obtain ⟨v,hv⟩ := exists_ne (0:T)
  let w : T := ‖v‖⁻¹ • v
  have hw : ‖(w:E (n+2))‖=1 := by
    change ‖w‖=1
    rw [show w=‖v‖⁻¹ • v by rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hpw : ⟪p,(w:E (n+2))⟫_ℝ=0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  let A:=1-q/2
  have hA : |A|≤1 := abs_le.mpr ⟨by dsimp [A];linarith [hq.2],by dsimp [A];linarith [hq.1]⟩
  let B:=Real.sqrt (1-A^2)
  have hB : B^2=1-A^2 := Real.sq_sqrt (by nlinarith [sq_abs A,hA,abs_nonneg A])
  let y := A • p+B • (w:E (n+2))
  have hy : ‖y‖^2=1 := by
    unfold y
    rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hp,hw,
      mul_one,mul_one,real_inner_smul_left,real_inner_smul_right,hpw,mul_zero,mul_zero,
      sq_abs,sq_abs,hB]
    ring
  refine ⟨y,by change ‖y‖=1; nlinarith [norm_nonneg y],?_⟩
  unfold localChordCoordinate y
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hp,one_pow,mul_one,hpw,mul_zero,add_zero]
  dsimp [A]
  ring

theorem localChordCoordinate_lipschitz_bound (p x y : E (n+2)) (hp : ‖p‖=1) :
    |localChordCoordinate p x-localChordCoordinate p y|≤2*dist x y := by
  unfold localChordCoordinate
  rw [show 2-2*⟪p,x⟫_ℝ-(2-2*⟪p,y⟫_ℝ)= -2*⟪p,x-y⟫_ℝ by
    rw [inner_sub_right];ring,abs_mul,show |(-2:ℝ)|=2 by norm_num,dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (by simpa [hp] using abs_real_inner_le_norm p (x-y)) (by norm_num)

/-- For each n the actual annular averaging mass is bounded below by a
positive dimensional constant, uniformly in every center and all annuli
0<a<b<4. This uses a fixed annulus and actual volume cap growth; no
arbitrary representative is involved. -/
theorem localSphereAnnulus_mass_uniform_positive (n : ℕ) :
    ∃ m>0,∀ (p : E (n+2)),‖p‖=1→∀ {a b : ℝ},0<a→a<b→b<4→
      m≤∫ y,localSphereAnnulusTest n p a b y ∂sphereVolume n := by
  let f:=localRadialAnnulusDensity n 1 2
  have hF := contDiff_localSmoothRamp 1 2
  obtain ⟨t,ht,hD⟩:=exists_deriv_eq_slope (localSmoothRamp 1 2)
    (by norm_num : (1:ℝ)<2) hF.continuous.continuousOn (hF.differentiable (by simp)).differentiableOn
  rw [localSmoothRamp_one (by norm_num : (1:ℝ)<2) le_rfl,
    localSmoothRamp_zero (by norm_num : (1:ℝ)<2) le_rfl] at hD
  norm_num at hD
  have ht04 : t∈Ioo 0 4 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hft : 0<f t := by
    unfold f localRadialAnnulusDensity
    rw [ite_eq_left ht04,hD]
    exact div_pos one_pos (localChordWeight_pos n ht04)
  have hCont := (contDiff_localRadialAnnulusDensity n (by norm_num : 0<(1:ℝ))
    (by norm_num : (1:ℝ)<2) (by norm_num : (2:ℝ)<4)).continuous
  have hN : {q:ℝ|f t/2<f q}∈𝓝 t :=
    (hCont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith)))
  obtain ⟨δ,hδ,hsub⟩:=Metric.mem_nhds_iff.mp hN
  let r:=min (δ/4) (1/2)
  have hr : 0<r := lt_min (by positivity) (by norm_num)
  have hr2 : r≤1/2 := min_le_right _ _
  let m := (f t/2)*(volumeChartUnitBall (n+1)).toReal*(r/2)^(n+1)
  have hm : 0<m := mul_pos (mul_pos (by positivity)
    (ENNReal.toReal_pos (volumeChartUnitBall_pos _).ne' (volumeChartUnitBall_lt_top _).ne))
    (pow_pos (by positivity) _)
  refine ⟨m,hm,?_⟩
  intro p hp a b ha hab hb
  obtain ⟨y,hy,hyq⟩:=localChordCoordinate_exists p hp ht04
  have hyNorm : ‖y‖=1 := hy
  let ν := sphereVolume n
  let : IsFiniteMeasure ν := finite_sphereVolume n
  let k := localSphereAnnulusTest n p 1 2
  have hBound (x : E (n+2)) (hx : x∈ball y r) : f t/2≤k x := by
    have hdist := localChordCoordinate_lipschitz_bound p x y hp
    rw [hyq] at hdist
    have hd : localChordCoordinate p x∈ball t δ := by
      rw [mem_ball,Real.dist_eq]
      linarith [mem_ball.mp hx,min_le_left (δ/4) (1/2)]
    exact (hsub hd).le
  have hInt : Integrable k ν := integrable_localSphereAnnulusTest p (by norm_num) (by norm_num) (by norm_num)
  have hI : (f t/2)*ν.real (ball y r)≤∫ x,k x ∂ν := by
    rw [mul_comm (f t/2),←smul_eq_mul,←setIntegral_const]
    exact (setIntegral_mono_on (integrable_const _) hInt.integrableOn measurableSet_ball
      (fun x hx=>hBound x hx)).trans
      (setIntegral_le_integral hInt (ae_of_all _ (localSphereAnnulusTest_nonneg p (by norm_num))))
  have hMass : (volumeChartUnitBall (n+1)).toReal*(r/2)^(n+1)≤ν.real (ball y r) := by
    have h := (euclideanHausdorff_sphere_cap_growth y hyNorm (n+1)
      (by simp) hr hr2).1
    have hEq : ν (ball y r)=(μHE[n+1] : Measure (E (n+2))) (sphere 0 1∩ball y r) := by
      unfold ν sphereVolume Absorption.sphereMeasure
      rw [Measure.restrict_apply measurableSet_ball,inter_comm]
      congr 1
      exact congrArg (fun s : Set (E (n+2))=>s∩ball y r) (by ext x; simp only [mem_setOf_eq,mem_sphere,dist_zero_right])
    rw [←hEq] at h
    have ht := ENNReal.toReal_mono (measure_ne_top ν _) h
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at ht
    exact ht
  rw [localSphereAnnulus_mass_eq p hp ha hab hb (by norm_num : (0:ℝ)<1)
    (by norm_num : (1:ℝ)<2) (by norm_num : (2:ℝ)<4)]
  calc
    m≤(f t/2)*ν.real (ball y r) := by unfold m; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hMass (by positivity)
    _≤_ := hI

end YauGap.Sampling
