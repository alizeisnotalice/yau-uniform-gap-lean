module

public import YauGap.Sampling.LocalAbsorptionMeanDefect
public import YauGap.Sampling.LocalAbsorptionBulkDeficit

@[expose] public section

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open Filter Set MeasureTheory Metric
open scoped ContDiff InnerProductSpace Topology MeasureTheory ENNReal

theorem localCompactPlateau_scale (n : ℕ) (hn : 1≤n) {e f r : ℝ}
    (he : 0<e) (hef : e<f) (hr : 0<r) :
    localCompactPlateau n (e*r^2) (f*r^2)=localCompactPlateau n e f/r^(n-1) := by
  have hf : 0<f := he.trans hef
  have heq : (4*(f*r^2))^(((n:ℝ)+1)/2)=(4*f)^(((n:ℝ)+1)/2)*r^(n+1) := by
    rw [show 4*(f*r^2)=4*f*r^2 by ring,Real.mul_rpow (by positivity) (sq_nonneg r),
      ←Real.rpow_natCast r 2,←Real.rpow_mul hr.le,
      show (↑(2:ℕ):ℝ)*(((n:ℝ)+1)/2)=((n+1:ℕ):ℝ) by push_cast;ring,
      Real.rpow_natCast]
  unfold localCompactPlateau
  rw [heq,show n+1=(n-1)+2 by omega,pow_add]
  field_simp [hr.ne',(Real.rpow_pos_of_pos (show 0<4*f by positivity) (((n:ℝ)+1)/2)).ne']

/-- True source mass controlled by near-maximality on a larger ball,
with the explicit physical factor γ and r^(n−1). -/
theorem localAbsorption_source_mass (n : ℕ) (hn : 2≤n) {C : ℝ} (hC : 0<C) :
    ∃ L E' : ℝ,C≤L ∧ 0<L ∧ 0<E' ∧
      ∀ (μ : Measure (E (n+2))) [IsFiniteMeasure μ]
      (hμ : ∀ᵐ y ∂μ,y∈unitSphere n) {γ : ℝ} (hγ : 0<γ)
      (U : Set (E (n+2))) (Z : E (n+2)→ℝ) (hZ : ContinuousOn Z (unitSphere n))
      (hBounds : ∀ y∈unitSphere n,0≤Z y ∧ Z y≤1)
      (hD : localAbsorptionDistribution μ γ U Z)
      (p : E (n+2)) (hp : ‖p‖=1) {r : ℝ} (hr : 0<r) (hrL : L*r≤1/2)
      (hU : closedBall p (L*r)∩unitSphere n⊆U),
      γ*(∫ y in closedBall p (C*r),Z y ∂μ)≤
        E'*r^(n-1)*(1-Z p) := by
  let e:=C^2
  let f:=2*C^2
  let L:=Real.sqrt f
  have he : 0<e := by dsimp [e];positivity
  have hef : e<f := by dsimp [e,f];nlinarith
  have hf : 0<f := he.trans hef
  have hL : 0<L := Real.sqrt_pos.2 hf
  have hCL : C≤L := Real.le_sqrt_of_sq_le (by dsimp [f];nlinarith)
  obtain ⟨A,hA,hMass⟩:=localSphereAnnulus_mass_uniform_upper n (by omega)
  let D:=localCompactPlateau n e f
  have hD0 : 0<D:=localCompactPlateau_pos n he hef
  refine ⟨L,A/D,hCL,hL,div_pos hA hD0,?_⟩
  intro μ _ hμ γ hγ U Z hZ hBounds hD p hp r hr hrL hU
  let c:=e*r^2
  let d:=f*r^2
  have hc : 0<c := mul_pos he (sq_pos_of_pos hr)
  have hcd : c<d := mul_lt_mul_of_pos_right hef (sq_pos_of_pos hr)
  have hd : d≤1 := by
    have hLsq : L^2=f := Real.sq_sqrt hf.le
    have h := pow_le_pow_left₀ (mul_nonneg hL.le hr.le) hrL 2
    rw [mul_pow,hLsq] at h
    dsimp [d];linarith
  have hcRoot : Real.sqrt c=C*r := by
    dsimp [c,e]
    rw [Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC.le,Real.sqrt_sq hr.le]
  have hdRoot : Real.sqrt d=L*r := by
    dsimp [d,L]
    rw [Real.sqrt_mul hf.le,Real.sqrt_sq hr.le]
  have hDef := localAbsorption_mean_defect μ hμ hγ.le U Z hZ hBounds hD p hp
    hc hcd (by linarith) (by rw [hdRoot];exact hU)
  let k:=localSphereAnnulusTest n p c d
  have hKnonneg : 0≤∫ y,(1-Z y)*k y ∂sphereVolume n := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n+1] : Measure (E (n+2))))
      (isCompact_unitSphere n).measurableSet] with y hy
    exact mul_nonneg (sub_nonneg.mpr (hBounds y hy).2) (localSphereAnnulusTest_nonneg p hcd y)
  have hh : γ*localCompactPlateau n c d*(∫ y in closedBall p (Real.sqrt c),Z y ∂μ)≤A*(1-Z p) := by
    refine (show _≤(1-Z p)*∫ y,k y ∂sphereVolume n from by linarith [hDef]).trans ?_
    rw [mul_comm (1-Z p)]
    exact mul_le_mul_of_nonneg_right (hMass p hp hc hcd (by linarith)) (sub_nonneg.mpr (hBounds p hp).2)
  rw [hcRoot,localCompactPlateau_scale n (by omega) he hef hr] at hh
  change γ*(D/r^(n-1))*(∫ y in closedBall p (C*r),Z y ∂μ)≤_ at hh
  have heq : γ*(∫ y in closedBall p (C*r),Z y ∂μ)=
      (γ*(D/r^(n-1))*(∫ y in closedBall p (C*r),Z y ∂μ))*(r^(n-1)/D) := by
    field_simp [hr.ne',hD0.ne']
  rw [heq]
  exact (mul_le_mul_of_nonneg_right hh (div_nonneg (pow_nonneg hr.le _) hD0.le)).trans_eq (by ring)

end YauGap.Sampling
