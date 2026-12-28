module
public import YauGap.Rotation.IncrementScalarBochner
public import YauGap.Harmonic.SpherePoincare

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
set_option maxHeartbeats 1500000

/-- Exact scalar inverse on the dense space of actual spherical coordinate
power sums. Centering is a literal subtraction of its physical volume mean. -/
theorem increment_scalar_inverse_centered (L:C(S,ℝ))
    (hL:L∈powerSpan (zonalLinear n).range)(hL0:roundAverage n L=0):
    ∃ b:SmoothSphereTests n, roundLaplaceLinear n b=L ∧
      (∫x,b.val x∂sphereVolume n)=0:=by
  have hEq:centerRoundMap n L=L:=by
    apply ContinuousMap.ext
    intro x
    rw [centerRoundMap_apply,hL0,sub_zero]
  obtain ⟨f,hf⟩:=centerRoundMap_mem_laplaceRange hL
  rw [hEq] at hf
  let c:=roundAverage n (roundRestrict f.val (SmoothSphereTests.smooth f).continuous)
  let b:SmoothSphereTests n:=⟨fun x=>f.val x-c,(SmoothSphereTests.smooth f).sub contDiff_const⟩
  refine ⟨b,?_,?_⟩
  · have hB:roundLaplaceLinear n b=roundLaplaceLinear n f:=by
      apply ContinuousMap.ext
      intro x
      change roundLaplacian (fun y=>f.val y-c) x=roundLaplacian f.val x
      unfold roundLaplacian
      have he:roundGradient (fun y=>f.val y-c)=roundGradient f.val:=funext (roundGradient_sub_const ((SmoothSphereTests.smooth f).differentiable (by simp)) c)
      rw [he]
    rwa [hB]
  · have h' : roundRestrict b.val (SmoothSphereTests.smooth b).continuous =
        centerRoundMap n (roundRestrict f.val (SmoothSphereTests.smooth f).continuous) := by
      apply ContinuousMap.ext
      intro x
      rw [centerRoundMap_apply]
      rfl
    have hC:=roundAverage_centerRoundMap (roundRestrict f.val (SmoothSphereTests.smooth f).continuous)
    rw [←h',roundAverage_apply,integral_roundRestrict,div_eq_zero_iff] at hC
    exact hC.resolve_right (roundVolume_mass_pos n).ne'

/-- Quantitative inverse on genuine smooth coordinate-polynomial loads:
if the actual mean-zero load has dual gradient norm ≤A, the inverse
has H¹ energy ≤C A², while the true covariant gradient's H¹ energy
is bounded by the physical squared L² load. This avoids an assumed
tensor elliptic regularity theorem. -/
theorem increment_scalar_inverse_estimate (hn:0<n):
    ∃ C:ℝ,0<C∧∀ (L:V→ℝ)(hL:ContDiff ℝ ∞ L),
      roundRestrict L hL.continuous∈powerSpan (zonalLinear n).range→
      roundAverage n (roundRestrict L hL.continuous)=0→
      ∀ A:ℝ,0≤A→
      (∀ b:V→ℝ,ContDiff ℝ ∞ b→(∫x,b x∂sphereVolume n)=0→
        |∫x,L x*b x∂sphereVolume n|≤A*Real.sqrt (∫x,‖roundGradient b x‖^2∂sphereVolume n))→
      ∃ b:SmoothSphereTests n,
        roundLaplaceLinear n b=roundRestrict L hL.continuous∧
        (∫x,b.val x∂sphereVolume n)=0∧
        (∫x,‖roundGradient b.val x‖^2∂sphereVolume n)≤A^2∧
        (∫x,(b.val x)^2∂sphereVolume n)≤C*A^2∧
        ‖oneFormJetL2 (gradient b.val) (smooth_gradient_contDiff (SmoothSphereTests.smooth b))‖^2≤
          (∫x,(L x)^2∂sphereVolume n):=by
  obtain ⟨C,hC,hP⟩:=sphere_poincare n
  refine ⟨C,hC,?_⟩
  intro L hL hPoly hMean A hA hDual
  obtain ⟨b,hB,hB0⟩:=increment_scalar_inverse_centered _ hPoly hMean
  have he(x:V)(hx:‖x‖=1):roundLaplacian b.val x=L x:=by
    have h:=congrArg (fun f:C(S,ℝ)=>f ⟨x,mem_sphere_zero_iff_norm.mpr hx⟩) hB
    exact h
  have hae:∀ᵐ x∂sphereVolume n,‖x‖=1:=by
    rw [sphereVolume_eq_hausdorff_restrict]
    exact (ae_restrict_mem isClosed_sphere.measurableSet).mono fun x hx=>mem_sphere_zero_iff_norm.mp hx
  have hG:=increment_round_green (SmoothSphereTests.smooth b) (SmoothSphereTests.smooth b)
  let E:=∫x,‖roundGradient b.val x‖^2∂sphereVolume n
  have hEG:E= -(∫x,L x*b.val x∂sphereVolume n):=by
    calc
      _=(∫x,⟪roundGradient b.val x,roundGradient b.val x⟫_ℝ∂sphereVolume n):=by
        simp only [E,real_inner_self_eq_norm_sq]
      _=(∫x,b.val x*(-roundLaplacian b.val x)∂sphereVolume n):=hG.symm
      _=(∫x,-(L x*b.val x)∂sphereVolume n):=integral_congr_ae (hae.mono fun x hx=>by change b.val x*(-roundLaplacian b.val x)= -(L x*b.val x);rw [he x hx];ring)
      _=_:=integral_neg _
  have hE0:0≤E:=integral_nonneg fun _=>sq_nonneg _
  have hD:=hDual b.val (SmoothSphereTests.smooth b) hB0
  have hD':E≤A*Real.sqrt E:=by
    rw [←abs_neg,←hEG,abs_of_nonneg hE0] at hD
    exact hD
  have hS:Real.sqrt E≤A:=by
    by_cases hS:Real.sqrt E=0
    · rw [hS];exact hA
    · have hp:0<Real.sqrt E:=lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hS)
      by_contra hnot
      have hgt:A<Real.sqrt E:=lt_of_not_ge hnot
      have hp':0<Real.sqrt E*(Real.sqrt E-A):=mul_pos hp (sub_pos.mpr hgt)
      nlinarith only [hD',Real.sq_sqrt hE0,hp']
  have hEA:E≤A^2:=by
    rw [←Real.sq_sqrt hE0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hS 2
  refine ⟨b,hB,hB0,hEA, (hP b.val (SmoothSphereTests.smooth b) hB0).trans (mul_le_mul_of_nonneg_left hEA hC.le),?_⟩
  refine (increment_gradientJet_L2 hn b).trans_eq ?_
  exact integral_congr_ae (hae.mono fun x hx=>by change (roundLaplacian b.val x)^2=(L x)^2;rw [he x hx])

end YauGap.Rotation
