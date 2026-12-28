module
public import YauGap.Rotation.RootWedgeProfile

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped InnerProductSpace ENNReal BigOperators
namespace YauGap.Rotation
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
local notation "S" => sphere (0:F) 1

/-- The actual projected-gradient energy at scale h, in the h^(n+1)
normalization (comparable to the sphere ball average). -/
def rootWedgeProjectedEnergy (n:ℕ) (μ ν:Measure S) (h:ℝ) (N v:S→F) : ℝ≥0∞ :=
  ENNReal.ofReal (1/h^(n+1)) *
    (∫⁻ y,∫⁻ x in ball y h,(ENNReal.ofReal (rootWedgeProjected N v x y))^2∂ν∂μ)

/-- Actual normal wedge annulus, with the true radial derivative and the
same shared finite profile list. The improved growth δκ is preserved as a
single factor, before any summation across scales. -/
theorem root_wedge_normal_annulus_profile_scale {ι:Type*} (s:Finset ι)
    (μ ν:Measure S) [IsFiniteMeasure μ] [SFinite ν] (K:ℝ→ℝ) (n:ℕ)
    {t h C A δ κ:ℝ} (ht:0<t) (hh:0<h) (hC:0≤C) (hA:0≤A) (hδ:0≤δ) (hκ:0≤κ)
    (hDeriv:∀l∈Ioo 0 t, |deriv K l|≤C*edgeWeight n (l/t)/l^n)
    (G:ι→S→ℝ) (hG:∀j∈s,Measurable (G j)) (hGbd:∀ᵐ y∂μ,∑ j∈s,(G j y)^2≤A^2)
    (N v:S→F) (hNm:Measurable N) (hvm:Measurable v)
    (hN:∀ᵐ y∂μ,‖N y‖=1 ∧ ⟪(y:F),N y⟫_ℝ=0) (hv:∀x:S,⟪(x:F),v x⟫_ℝ=0)
    (hμ:∀x:S,μ (ball x h)≤ENNReal.ofReal (δ*κ*h^n)) :
    (∑ j∈s,∫⁻ x,ENNReal.ofReal (rootWedgeSquared
      (∫ y,(rootWedgeRadialDerivative K t h x y*G j y) • directSphereTransport (y:F) (x:F) (N y)∂μ) (v x))∂ν) ≤
      ENNReal.ofReal ((C*2^n)^2*A^2*δ*κ*h)*rootWedgeProjectedEnergy n μ ν h N v := by
  let D:=ENNReal.ofReal (C*2^n/h^n)
  let B:=ENNReal.ofReal (δ*κ*h^n)
  have hSingle (j:ι) (hj:j∈s) : ∀ᵐ y∂μ,|G j y|≤A := by
    filter_upwards[hGbd] with y hy
    have hs:(G j y)^2≤∑ k∈s,(G k y)^2:=Finset.single_le_sum (fun k _=>sq_nonneg (G k y)) hj
    exact le_of_pow_le_pow_left₀ two_ne_zero hA (by rw [sq_abs]; exact hs.trans hy)
  have hEach (j:ι) (hj:j∈s) := root_wedge_actual_normal_annulus μ ν h
    (rootWedgeRadialDerivative K t h) (G j) N v (root_wedge_radial_measurable (F:=F) K t h) (hG j hj)
    hNm hvm hN hv (fun x=>root_wedge_radial_normal_integrable μ K ht hh hC hA hDeriv (G j) (hG j hj) (hSingle j hj) N hNm hN x)
    B D hμ (fun x y=>ENNReal.ofReal_le_ofReal (root_wedge_radial_size K ht hh hC hDeriv x y))
    (root_wedge_radial_support K t h)
  calc
    _ ≤ ∑ j∈s,(D*D*B)*(∫⁻ y,∫⁻ x in ball y h,
      (ENNReal.ofReal (|G j y| *rootWedgeProjected N v x y))^2∂ν∂μ) := by
      apply Finset.sum_le_sum; exact hEach
    _ = (D*D*B)*(∑ j∈s,∫⁻ y,∫⁻ x in ball y h,
      (ENNReal.ofReal (|G j y| *rootWedgeProjected N v x y))^2∂ν∂μ) := by rw [Finset.mul_sum]
    _ ≤ (D*D*B)*(ENNReal.ofReal (A^2)*(∫⁻ y,∫⁻ x in ball y h,
      (ENNReal.ofReal (rootWedgeProjected N v x y))^2∂ν∂μ)) :=
      mul_le_mul_right (root_wedge_profile_joint_sum s μ ν h N v hNm hvm G hG A hA hGbd) _
    _ = _ := by
      unfold rootWedgeProjectedEnergy
      rw [←mul_assoc,←mul_assoc]
      congr 1
      dsimp [D,B]
      rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
        ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [pow_succ]
      field_simp
      ring

end YauGap.Rotation
