module

public import YauGap.Hodge.GradientEnergy

@[expose] public section

open scoped BigOperators ContDiff InnerProductSpace
open Filter Function
open YauGap.Geometry

namespace YauGap.Hodge

noncomputable section

variable {n : ℕ}

theorem radialTangentField_smul (f : LocalAmbient n → ℝ) (V : LocalAmbient n → LocalAmbient n) :
    radialTangentField (fun q => f q • V q) =
      fun q => radialExtension f q • radialTangentField V q := by
  funext q
  dsimp [radialTangentField,radialExtension]
  simp only [roundProjection,real_inner_smul_left,smul_sub,smul_smul]

/-- Product rule for the actual spherical covariant derivative. At a unit point
the coefficient is the trace value and the differential is the spherical gradient. -/
theorem covariantDerivative_smul {f : LocalAmbient n → ℝ} {V : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hq : ‖q‖=1) (hf : DifferentiableAt ℝ f q)
    (hV : ContDiffAt ℝ 1 V q) :
    covariantDerivative (fun y => f y • V y) q =
      f q • covariantDerivative V q + (innerSL ℝ (roundGradient f q)).smulRight (radialTangentField V q) := by
  let R : LocalAmbient n → LocalAmbient n := radialRetraction
  let W := radialTangentField V
  let P := sphereTangentProjection q
  have hq₀ : q ≠ 0 := by intro h; simp [h] at hq
  have hR := (contDiffAt_radialRetraction (k := 1) hq₀).differentiableAt_one
  have hr := radialRetraction_eq_self_of_norm_eq_one hq
  have hf' : DifferentiableAt ℝ f (R q) := by rwa [show R q=q from hr]
  have hW : DifferentiableAt ℝ W q := (contDiffAt_radialTangentField hq₀
    (by rw [hr]; exact hV)).differentiableAt_one
  have hD := (hf'.hasFDerivAt.comp q hR.hasFDerivAt).smul hW.hasFDerivAt
  have hD' : fderiv ℝ (radialTangentField (fun y => f y • V y)) q =
      f q • fderiv ℝ W q + ((fderiv ℝ f q).comp (fderiv ℝ R q)).smulRight (W q) := by
    rw [radialTangentField_smul]
    convert hD.fderiv using 1 <;> simp [radialExtension,R,hr] <;> rfl
  have hP : P (W q)=W q := by
    rw [sphereTangentProjection_apply,inner_radialTangentField_position V,zero_smul,sub_zero]
  apply ContinuousLinearMap.ext
  intro y
  rw [covariantDerivative,hD']
  change P (f q • fderiv ℝ W q y + fderiv ℝ f q (fderiv ℝ R q y) • W q) =
      f q • covariantDerivative V q y + ⟪roundGradient f q,y⟫_ℝ • W q
  rw [map_add,map_smul,map_smul,hP]
  have hinner : fderiv ℝ f q (fderiv ℝ R q y)=⟪roundGradient f q,y⟫_ℝ := by
    rw [fderiv_radialRetraction_eq_roundProjection hq,← inner_gradient_left,roundGradient,
      roundProjection,roundProjection]
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_right,real_inner_smul_left]
    rw [real_inner_comm y q]
    ring
  rw [hinner]
  rfl

/-- The genuine covariant energy of a scalar-times-vector test is bounded by
the two physical derivative terms. The spherical gradient is sufficient. -/
theorem covariantEnergy_smul_le_roundGradient {f : LocalAmbient n → ℝ}
    {V : LocalAmbient n → LocalAmbient n} {q : LocalAmbient n}
    (hq : ‖q‖=1) (hf : DifferentiableAt ℝ f q) (hV : ContDiffAt ℝ 1 V q) :
    covariantEnergy (fun y => f y • V y) q ≤
      2*(f q^2*covariantEnergy V q+‖roundGradient f q‖^2*‖radialTangentField V q‖^2) := by
  let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let W := radialTangentField V q
  let G := roundGradient f q
  let D := covariantDerivative V q
  unfold covariantEnergy tensorNormSquared
  rw [covariantDerivative_smul hq hf hV]
  change (∑ i,∑ j,⟪b i,f q • D (b j)+⟪G,b j⟫_ℝ • W⟫_ℝ^2) ≤ _
  simp only [inner_add_right,real_inner_smul_right]
  calc
    _ ≤ ∑ i : Fin (n+2), ∑ j : Fin (n+2),
        (2*(f q*⟪b i,D (b j)⟫_ℝ)^2+2*(⟪G,b j⟫_ℝ*⟪b i,W⟫_ℝ)^2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      change (f q*⟪b i,D (b j)⟫_ℝ+⟪G,b j⟫_ℝ*⟪b i,W⟫_ℝ)^2 ≤ _
      nlinarith only [sq_nonneg (f q*⟪b i,D (b j)⟫_ℝ-⟪G,b j⟫_ℝ*⟪b i,W⟫_ℝ)]
    _ = _ := by
      simp only [Finset.sum_add_distrib,mul_pow,← Finset.mul_sum]
      have hW := b.sum_sq_inner_right W
      have hG := b.sum_sq_inner_left G
      have hRank : (∑ i, ∑ j, ⟪G,b j⟫_ℝ^2*⟪b i,W⟫_ℝ^2) = ‖G‖^2*‖W‖^2 := by
        simp only [← Finset.sum_mul,hG,← Finset.mul_sum,hW]
      -- Pull all numerical factors out before using the two coordinate identities.
      calc
        2*(f q^2*(∑ i,∑ j,⟪coordinateVector i,covariantDerivative V q (coordinateVector j)⟫_ℝ^2))+
            2*(∑ i,∑ j,⟪G,b j⟫_ℝ^2*⟪b i,W⟫_ℝ^2) = _ := by rw [hRank]; ring

/-- Radial scalar harmonic representatives have the ordinary gradient equal
to the spherical one, giving the precise product-test budget of the chain. -/
theorem covariantEnergy_smul_le {f : LocalAmbient n → ℝ} {V : LocalAmbient n → LocalAmbient n}
    {q : LocalAmbient n} (hq : ‖q‖=1) (hf : DifferentiableAt ℝ f q)
    (hE : fderiv ℝ f q q=0) (hV : ContDiffAt ℝ 1 V q) :
    covariantEnergy (fun y => f y • V y) q ≤
      2*(f q^2*covariantEnergy V q+‖gradient f q‖^2*‖radialTangentField V q‖^2) := by
  have h := covariantEnergy_smul_le_roundGradient hq hf hV
  rw [roundGradient,roundProjection,inner_gradient_left,hE,zero_smul,sub_zero] at h
  exact h

end

end YauGap.Hodge
