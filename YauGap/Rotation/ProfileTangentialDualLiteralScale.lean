module
public import YauGap.Rotation.ProfileTangentialDualLipTraceSequence

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure Real
open scoped ContDiff ENNReal Topology InnerProductSpace NNReal Classical
namespace YauGap.Rotation
open Geometry Hodge YauGap.Limit YauGap.Sampling YauGap.Harmonic
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Literal signed normalized compact coefficient used in the actual
Hodge test. The W factor is the sphere volume, not a selected area. -/
theorem profilePotentialList_literal_bound {M U:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c weight r b D R σ A:ℝ}{k:ℝ→ℝ}(hc:0<c)(hw:0<weight)(hr:0<r)(hb:0<b)(htπ:b*r≤π/2)
    (hD:0≤D)(hR:0≤R)(hσ:0<σ)(hA:0≤A)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 (b*r)))
    (hK:∀ l∈Ioo 0 (b*r),|radialCompactGreen n weight (b*r) k l|≤D*l^(1-(n:ℝ)))
    (χ f:V→ℝ){L:ℝ≥0}(hχ:LipschitzOnWith L χ (unitSphere n))(hf:Continuous f)
    {ι:Type*}(J:Finset ι)(Φ:ι→ℝ→ℝ)(hΦ:∀m,Continuous (Φ m))
    (hList:∀s,(∑m∈J,(Φ m s)^2)≤1)
    (hχA:∀y∈M,|χ y|≤A)(hSupp:∀y∈M,y∉U→χ y=0)
    (hRow:∀x s,0<s→s≤b*r→((ENNReal.ofReal c•surfaceMeasure M).restrict U) (ball x s)≤
      ENNReal.ofReal (((R*σ)/r)*s^n)):
    ∀x:V,‖x‖=1→
      Real.sqrt (∑m∈J,((-c/(σ*(roundVolume n).real univ))*wedgeActualPotential M weight (b*r) k (fun y=>χ y*Φ m (f y)) x)^2)≤
        (A*D*2*(2:ℝ)^(n-1)*R)/((roundVolume n).real univ)*b:=by
  intro x hx
  obtain ⟨g,hg,hEq⟩:=hχ.extend_real
  have hχEq:EqOn χ g M:=fun y hy=>hEq (hM.2.2.1 y hy)
  have h:=profilePotentialList_physical_bound hM hn hc hw hr hb htπ hD hR hσ hA hI hK
    g f hg.continuous hf J Φ hΦ hList (fun y hy=>by rw [←hχEq hy];exact hχA y hy)
    (fun y hy hU=>by rw [←hχEq hy];exact hSupp y hy hU) hRow x hx
  have hP(m:ι):wedgeActualPotential M weight (b*r) k (fun y=>χ y*Φ m (f y)) x=
      wedgeActualPotential M weight (b*r) k (fun y=>g y*Φ m (f y)) x:=by
    unfold wedgeActualPotential
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
    rw [hχEq hy]
  simp_rw [←hP] at h
  let W:ℝ:=(roundVolume n).real univ
  have hW:0<W:=roundVolume_mass_pos n
  let T(m:ι):ℝ:=wedgeActualPotential M weight (b*r) k (fun y=>χ y*Φ m (f y)) x
  have he:∀m,((-c/(σ*W))*T m)^2=(σ*W)⁻¹^2*(c*T m)^2:=fun m=>by ring
  change Real.sqrt (∑m∈J,((-c/(σ*W))*T m)^2)≤_
  simp_rw [he,←Finset.mul_sum,Real.sqrt_mul (sq_nonneg ((σ*W)⁻¹)),Real.sqrt_sq (inv_nonneg.mpr (mul_nonneg hσ.le hW.le))]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (mul_nonneg hσ.le hW.le))).trans_eq ?_
  change (σ*W)⁻¹*((A*D*2*(2:ℝ)^(n-1)*R)*b*σ)=(A*D*2*(2:ℝ)^(n-1)*R)/W*b
  field_simp [hσ.ne',hW.ne'] <;> ring

/-- Exact normalization of the *full* physical trace gradient list
in the literal signed test slots from §6.2. -/
theorem profileTraceGradient_literal_scale
    (μ:Measure V)(d σ:ℝ)(hd:0<d)(hσ:0<σ)
    {ι jι:Type*}(I:Finset ι)(J:Finset jι)(H:ι→jι→V→V):
    Real.sqrt (∑r∈I,∑m∈J,∫x,‖(-d/(σ*(roundVolume n).real univ))•H r m x‖^2∂μ)=
      (σ*(roundVolume n).real univ)⁻¹*
      Real.sqrt (∑r∈I,∑m∈J,∫x,‖d•H r m x‖^2∂μ):=by
  let W:ℝ:=(roundVolume n).real univ
  have hW:0<W:=roundVolume_mass_pos n
  let a:ℝ:=(σ*W)⁻¹
  have ha:0≤a:=inv_nonneg.mpr (mul_nonneg hσ.le hW.le)
  have he(r:ι)(m:jι)(x:V):‖(-d/(σ*W))•H r m x‖^2=a^2*‖d•H r m x‖^2:=by
    rw [show -d/(σ*W)=-a*d by dsimp[a];ring, mul_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ha,mul_pow]
  change Real.sqrt (∑r∈I,∑m∈J,∫x,‖(-d/(σ*W))•H r m x‖^2∂μ)=_
  simp_rw [he,integral_const_mul,←Finset.mul_sum,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]
  rfl
end YauGap.Rotation
