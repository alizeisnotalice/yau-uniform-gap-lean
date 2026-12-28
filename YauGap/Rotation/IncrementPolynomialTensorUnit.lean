module
public import YauGap.Rotation.IncrementPolynomialTensorL2

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory
open scoped Topology ContDiff InnerProductSpace BigOperators ENNReal
open YauGap.Geometry YauGap.Hodge YauGap.Limit
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "T" => CovariantTensor n
local notation "ρ" => sphericalProbability V

/-- The polynomial ambient test tensors are dense even in the literal
closed unit ball of the actual normalized round L² space. -/
theorem increment_polynomial_tensor_L2_unit_approx (v:Lp T 2 ρ)(hv:‖v‖≤1):
    ∃ (A:ℕ→V→T)(hA:∀j,ContDiff ℝ ∞ (A j)),
      (∀j,IncrementPolynomialTensor (A j) (hA j)) ∧
      (∀j,‖incrementPolynomialTensorLp (A j) (hA j)‖≤1) ∧
      Tendsto (fun j=>incrementPolynomialTensorLp (A j) (hA j)) atTop (𝓝 v):=by
  obtain ⟨A,hA,hP,hlim⟩:=increment_polynomial_tensor_L2_approx v
  let w(j:ℕ):Lp T 2 ρ:=incrementPolynomialTensorLp (A j) (hA j)
  let c(j:ℕ):ℝ:=(max 1 ‖w j‖)⁻¹
  let B(j:ℕ)(q:V):T:=c j • A j q
  have hB(j:ℕ):ContDiff ℝ ∞ (B j):=(contDiff_const (c:=c j)).smul (hA j)
  have hc(j:ℕ):0<c j:=inv_pos.mpr ((zero_lt_one' ℝ).trans_le (le_max_left _ _))
  refine ⟨B,hB,fun j=>increment_polynomial_tensor_smul (hA j) (hP j) (c j),?_,?_⟩
  · intro j
    change ‖incrementPolynomialTensorLp (fun q=>c j • A j q) ( (contDiff_const (c:=c j)).smul (hA j))‖≤1
    rw [incrementPolynomialTensorLp_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (hc j)]
    change (max 1 ‖w j‖)⁻¹*‖w j‖≤1
    rw [←div_eq_inv_mul]
    exact (div_le_one ((zero_lt_one' ℝ).trans_le (le_max_left _ _))).mpr (le_max_right _ _)
  · have hC:Tendsto c atTop (𝓝 1):=by
      have hM:Tendsto (fun j=>max 1 ‖w j‖) atTop (𝓝 (max 1 ‖v‖)):=
        (tendsto_const_nhds (x:=(1:ℝ))).max hlim.norm
      rw [max_eq_left hv] at hM
      simpa only [inv_one] using hM.inv₀ one_ne_zero
    have h:=hC.smul hlim
    rw [one_smul] at h
    refine h.congr fun j=>?_
    exact (incrementPolynomialTensorLp_smul (hA j) (c j)).symm

theorem incrementPolynomialTensorLp_norm_sq (A:V→T)(hA:ContDiff ℝ ∞ A):
    ‖incrementPolynomialTensorLp A hA‖^2=∫x:S,‖A x‖^2∂ρ:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [incrementPolynomialTensorLp_ae A hA] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

/-- Recover the full Hilbert norm from the actual normalized smooth
polynomial unit tests. All components have literal powerSpan membership
and no tangency restriction is imposed on the test. -/
theorem increment_polynomial_tensor_unit_dual (u:Lp T 2 ρ){C:ℝ}(hC:0≤C)
    (h:∀(A:V→T)(hA:ContDiff ℝ ∞ A),IncrementPolynomialTensor A hA→
      ‖incrementPolynomialTensorLp A hA‖≤1→
      |∫x:S,⟪u x,A x⟫_ℝ∂ρ|≤C):
    ‖u‖≤C:=by
  by_cases hu:u=0
  · simpa only [hu,norm_zero] using hC
  have hn:0<‖u‖:=norm_pos_iff.mpr hu
  let v: Lp T 2 ρ:=‖u‖⁻¹ • u
  have hv:‖v‖=1:=by dsimp [v];rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  obtain ⟨A,hA,hP,hBd,hLim⟩:=increment_polynomial_tensor_L2_unit_approx v hv.le
  have hTest(j:ℕ):|⟪u,incrementPolynomialTensorLp (A j) (hA j)⟫_ℝ|≤C:=by
    rw [L2.inner_def]
    have he:(∫x:S,⟪u x,incrementPolynomialTensorLp (A j) (hA j) x⟫_ℝ∂ρ)=
      ∫x:S,⟪u x,A j x⟫_ℝ∂ρ:=by
      apply integral_congr_ae
      filter_upwards [incrementPolynomialTensorLp_ae (A j) (hA j)] with x hx
      rw [hx]
    rw [he]
    exact h (A j) (hA j) (hP j) (hBd j)
  have hLim' := ((tendsto_const_nhds (x:=u)).inner (𝕜:=ℝ) hLim).abs
  have hBd' := le_of_tendsto hLim' (Eventually.of_forall hTest)
  have he:⟪u,v⟫_ℝ=‖u‖:=by
    dsimp [v]
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two]
    rw [←mul_assoc,inv_mul_cancel₀ hn.ne',one_mul]
  rwa [he,abs_of_nonneg (norm_nonneg _)] at hBd'

/-- Equivalent integration-based dual test criterion for the same
literal polynomial unit ball. -/
theorem increment_polynomial_tensor_unit_dual_integral (u:Lp T 2 ρ){C:ℝ}(hC:0≤C)
    (h:∀(A:V→T)(hA:ContDiff ℝ ∞ A),IncrementPolynomialTensor A hA→
      (∫x:S,‖A x‖^2∂ρ)≤1→
      |∫x:S,⟪u x,A x⟫_ℝ∂ρ|≤C):
    ‖u‖≤C:=by
  apply increment_polynomial_tensor_unit_dual u hC
  intro A hA hp hb
  apply h A hA hp
  rw [←incrementPolynomialTensorLp_norm_sq A hA]
  nlinarith [norm_nonneg (incrementPolynomialTensorLp A hA)]

end YauGap.Rotation
