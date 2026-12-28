module
public import YauGap.Rotation.AngularScaleGeometryProjection
public import YauGap.Rotation.AngularScaleGeometryPhysicalPair
public import YauGap.Rotation.SurfaceDivergenceAngular

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace
namespace YauGap.Rotation
open Geometry Hodge

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

/-- Pointwise true surface derivative error bound by the same positive
kernel that occurs in the verified angular shell estimate. The angular
defect is the transported unit normal, not an ambient normal surrogate. -/
theorem angularScale_normal_kernel_point {M:Set V}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    {weight t C:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)(hC:0≤C)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hDer:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤C*edgeWeight n (l/t)/l^n)
    (y x:S)(hy:(y:V)∈M)(hx:(x:V)∈M):
    ENNReal.ofReal ‖surfaceKernelNormalLimit M c weight t k y x‖≤
      ENNReal.ofReal C*angularScaleGeoKernel n t y x*
        ENNReal.ofReal (edgeWeight n (sphericalRotationDistance y x/t))*
        (angularScaleSineSq (physicalSurfaceNormal M c) y x)^(1/2:ℝ):=by
  let l:=sphericalRotationDistance y x
  let θ:=projectedRegular_angle M c y.val x.val
  have hθ:0≤θ:=projectedRegular_angle_nonneg _ _
  have hθEq:(angularScaleSineSq (physicalSurfaceNormal M c) y x)^(1/2:ℝ)=ENNReal.ofReal θ:=by
    rw [←angularScale_physical_angle_eq hM hc y x hy hx,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,
      show ((2:ℕ):ℝ)*(1/2:ℝ)=1 by norm_num,ENNReal.rpow_one]
  have hNorm:=surfaceKernelNormalLimit_angle_bound hM hc hw ht htπ hI hy hx
  change ‖surfaceKernelNormalLimit M c weight t k y x‖≤|deriv (radialCompactGreen n weight t k) l| * θ at hNorm
  rw [hθEq,angularScaleGeoKernel_eq]
  change _≤ENNReal.ofReal C*(if 0<l∧l<t then ENNReal.ofReal (1/l^n) else 0)*ENNReal.ofReal (edgeWeight n (l/t))*ENNReal.ofReal θ
  by_cases hlt:0<l∧l<t
  · rw [if_pos hlt]
    have hE:=edgeWeight_nonneg n (l/t)
    have hB:=hNorm.trans (mul_le_mul_of_nonneg_right (hDer l hlt) hθ)
    have hEq:C*edgeWeight n (l/t)/l^n*θ=C*(1/l^n)*edgeWeight n (l/t)*θ:=by ring
    rw [hEq] at hB
    have hPow:0≤1/l^n:=div_nonneg zero_le_one (pow_nonneg hlt.1.le _)
    exact (ENNReal.ofReal_le_ofReal hB).trans_eq (by
      rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC hPow) hE),
        ENNReal.ofReal_mul (mul_nonneg hC hPow),ENNReal.ofReal_mul hC])
  · rw [if_neg hlt, mul_zero,zero_mul,zero_mul]
    have h0:0≤l:=Real.arccos_nonneg _
    by_cases hl:l=0
    · have hDist:=projectedRegular_chord_le_rotationDistance y x
      have he:(y:V)=(x:V):=dist_le_zero.mp (hDist.trans (le_of_eq hl))
      have he' : y=x:=Subtype.ext he
      subst x
      have hν:=outwardSphereNormal_spec hM hc hy
      have hT:⟪y.val,outwardSphereNormal M c y⟫_ℝ=0:=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp hν.2.2.1
      have hAngle:θ=0:=by
        dsimp [θ]
        unfold projectedRegular_angle rootWedgeTangential directSphereTransport
        rw [hT,zero_div,zero_smul,sub_zero,real_inner_self_eq_norm_sq,hν.1,one_pow,one_smul,sub_self,norm_zero]
      rw [hAngle,mul_zero] at hNorm
      simpa using ENNReal.ofReal_le_ofReal hNorm
    · have htL:t≤l:=by
        by_contra! h
        exact hlt ⟨lt_of_le_of_ne h0 (Ne.symm hl),h⟩
      rw [wedge_radialGreen_derivative_outer n hw ht htπ hI htL,abs_zero,zero_mul] at hNorm
      simpa using ENNReal.ofReal_le_ofReal hNorm

end YauGap.Rotation
