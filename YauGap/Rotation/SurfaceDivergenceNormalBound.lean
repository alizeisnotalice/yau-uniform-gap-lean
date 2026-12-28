module
public import YauGap.Rotation.SurfaceDivergenceNormalError

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Uniform integrable normal-error domination: the derivative of the
diagonal cutoff is compensated by two chord factors, and the true Green
derivative by the projected normal's single chord factor. -/
theorem surfaceKernelNormalError_bound {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
    {C:NNReal}(hC:LipschitzOnWith C (outwardSphereNormal M c) M)
    {weight t D E B:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hE:0≤E)(hB:0≤B)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀ l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀ l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E/l^n)
    (hDer:∀ s,|deriv Real.smoothTransition s|≤B)
    {x y:V}(hx:x∈M)(hy:y∈M)(hne:x≠y)(j:ℕ):
    ‖surfaceKernelNormalError M c weight t k j x y‖≤
      ((C:ℝ)+2)*(4*B*D+E)*(rootWedgeMetricTruncated (n-1) t x y).toReal:=by
  let s:=⟪x,y⟫_ℝ
  let l:=Real.arccos s
  let N:=outwardSphereNormal M c y
  let T:=surfaceTangent M x (directSphereTransport y x N)
  let J:=surfaceKernelCutoff j
  let K:=wedgeAngleScalar n weight t k
  have hs:s<1:=wedge_inner_lt_one_of_off (hM.2.2.1 x hx) (hM.2.2.1 y hy) hne
  have hl:0<l:=Real.arccos_pos.mpr hs
  have hd:0<dist x y:=dist_pos.mpr hne
  have hT:‖T‖≤((C:ℝ)+2)*dist x y:=surfaceDivergence_projected_normal_global hM hc hC hx hy
  have hN:|⟪N,x⟫_ℝ|≤dist x y:=surfaceDivergence_normal_chord_inner hM hc hy
  have hDerK:=((wedgeAngleScalar_C1 (n:=n) hw ht htπ hI).contDiffAt (Iio_mem_nhds hs)).differentiableAt_one
  have hDerJ: DifferentiableAt ℝ J s:=(surfaceKernelCutoff_smooth j).differentiable (by simp) s
  have he:deriv (surfaceRegularizedAngle n weight t k j) s=deriv J s*K s+J s*deriv K s:=by
    unfold surfaceRegularizedAngle
    rw [deriv_fun_mul hDerJ hDerK]
  have hKcoeff:deriv K s * ⟪N,x⟫_ℝ= -wedgeNormalCoefficient weight t k x y N:=
    surfaceDivergence_angle_normal_coeff hM hc hw ht htπ hI hx hy hne
  have hCoeff:|deriv K s*⟪N,x⟫_ℝ|≤|deriv (radialCompactGreen n weight t k) l|:=by
    rw [hKcoeff,abs_neg]
    exact wedgeNormalCoefficient_abs_bound (hM.2.2.1 x hx) (hM.2.2.1 y hy)
      (outwardSphereNormal_spec hM hc hy).1
  have hJabs:|J s|≤1:=by rw [abs_of_nonneg (surfaceKernelCutoff_bounds _ _).1];exact (surfaceKernelCutoff_bounds _ _).2
  have hA:|deriv J s| * dist x y^2≤4*B:=
    surfaceKernelCutoff_chord_bound (hM.2.2.1 x hx) (hM.2.2.1 y hy) B hB hDer j
  have hbase:‖surfaceKernelNormalError M c weight t k j x y‖≤
      ((C:ℝ)+2)*(4*B* |K s|+ |deriv (radialCompactGreen n weight t k) l| * dist x y):=by
    unfold surfaceKernelNormalError
    change ‖-(deriv (surfaceRegularizedAngle n weight t k j) s*⟪N,x⟫_ℝ)•T‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_neg,he]
    have hsum:|(deriv J s*K s+J s*deriv K s)*⟪N,x⟫_ℝ|≤
        |deriv J s| * |K s| * dist x y+ |deriv (radialCompactGreen n weight t k) l|:=by
      rw [add_mul]
      refine (abs_add_le _ _).trans ?_
      apply add_le_add
      · rw [abs_mul,abs_mul]
        exact mul_le_mul_of_nonneg_left hN (by positivity)
      · rw [mul_assoc,abs_mul]
        exact (mul_le_mul_of_nonneg_right hJabs (abs_nonneg _)).trans (by rw [one_mul]; exact hCoeff)
    calc
      _≤(|deriv J s| * |K s| * dist x y+ |deriv (radialCompactGreen n weight t k) l|)*
        (((C:ℝ)+2)*dist x y):=mul_le_mul hsum hT (norm_nonneg _) (by positivity)
      _=((C:ℝ)+2)*((|deriv J s| * dist x y^2)* |K s|+ |deriv (radialCompactGreen n weight t k) l| * dist x y):=by ring
      _≤_:=mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_right hA (abs_nonneg _)) _) (by positivity)
  by_cases hlt:l<t
  · have hdist:dist x y≤l:=by
      let X:sphere (0:V) 1:=⟨x,mem_sphere_zero_iff_norm.mpr (hM.2.2.1 x hx)⟩
      let Y:sphere (0:V) 1:=⟨y,mem_sphere_zero_iff_norm.mpr (hM.2.2.1 y hy)⟩
      have hh:=root_wedge_chord_le_angle Y X
      change dist y x≤l at hh
      rwa [dist_comm] at hh
    have hKle:|K s|≤D/(dist x y)^(n-1):=by
      refine (hK l ⟨hl,hlt⟩).trans ?_
      rw [root_wedge_value_rpow_to_nat (n:=n) (by omega) hl]
      rw [←mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left hD (pow_pos hd _) (pow_le_pow_left₀ hd.le hdist _)
    have hKder:|deriv (radialCompactGreen n weight t k) l| * dist x y≤E/(dist x y)^(n-1):=by
      refine (mul_le_mul_of_nonneg_right (hKd l ⟨hl,hlt⟩) hd.le).trans ?_
      calc
        _≤(E/(dist x y)^n)*dist x y:=mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hE (pow_pos hd _) (pow_le_pow_left₀ hd.le hdist _)) hd.le
        _=_:=by rw [show (dist x y)^n=(dist x y)^(n-1)*dist x y by rw [←pow_succ,Nat.sub_add_cancel (by omega:1≤n)]];field_simp [hd.ne']
    refine hbase.trans ?_
    rw [rootWedgeMetricTruncated,if_pos ⟨hd,hdist.trans_lt hlt⟩,ENNReal.toReal_ofReal (by positivity)]
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hKle (by positivity)) hKder) (by positivity)).trans_eq ?_
    ring
  · have hK0:K s=0:=radialCompactGreen_outer n weight t k (le_of_not_gt hlt)
    have hD0:=wedge_radialGreen_derivative_outer n hw ht htπ hI (le_of_not_gt hlt)
    refine hbase.trans ?_
    simp only [hK0,hD0,abs_zero,mul_zero,zero_mul,zero_add]
    positivity

end YauGap.Rotation
