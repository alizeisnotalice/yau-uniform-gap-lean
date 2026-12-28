module
public import YauGap.Rotation.IncrementTensorFixedDual
public import YauGap.Rotation.IncrementTestTrace

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "T" => CovariantTensor n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V
local notation "I" => Fin (n+2)×Fin (n+2)
local notation "W" => Measure.real (roundVolume n) univ
local notation "e" => EuclideanSpace.basisFun (Fin (n+2)) ℝ
set_option maxHeartbeats 1800000

/-- True scalar test budget appearing in every component of the fixed
rotation receiver, in original unnormalized sphere-volume units. -/
structure IncrementComponentTest (t C:ℝ)(b:SmoothSphereTests n)(c:ℝ) : Prop where
  mean_zero:(∫q,b.val q∂sphereVolume n)=0
  value:(∫q,(b.val q)^2∂sphereVolume n)≤C*t^2
  grad:(∫q,‖roundGradient b.val q‖^2∂sphereVolume n)≤C*t^2
  jet:‖oneFormJetL2 (gradient b.val) (smooth_gradient_contDiff b.property)‖^2≤4*W
  mean_bound:|c|≤C*t

theorem increment_component_test_from_unit (hn:0<n):
    ∃ C:ℝ,0<C∧∀ (basis:OrthonormalBasis (Fin (n+2)) ℝ V)(u:stabilizerCoordinates basis (0:V))
      {t:ℝ},0<t→t≤1/8→‖u‖≤t→
      ∀ {A:V→T}(hA:ContDiff ℝ ∞ A),IncrementPolynomialTensor A hA→
      (∫x:S,‖A x‖^2∂ρ)≤1→∀ij:I,
      let U:=stabilizerExp basis (0:V) u
      ∃ (b:SmoothSphereTests n)(c:ℝ),IncrementComponentTest t C b c ∧
        ∀ x:S,roundLaplacian b.val x=A x ij-
          (incrementTensorAction U⁻¹ (A (stabilizerValue 0 U x))) ij-c:=by
  obtain ⟨D,hD,hInv⟩:=increment_tensor_component_load (n:=n) hn
  let C:=D*(W+Real.sqrt W)+1
  have hC:0<C:=by dsimp[C];positivity
  refine ⟨C,hC,?_⟩
  intro basis u t ht hts hu A hA hPoly hAn ij
  dsimp only
  have hpi:‖u‖≤Real.pi:=hu.trans (hts.trans (by linarith [Real.pi_gt_three]))
  have hE: (∫q:V,‖A q‖^2∂sphereVolume n)≤W:=by
    have h:=hAn
    rw [integral_roundProbability_ambient (fun q:V=>‖A q‖^2) (hA.continuous.norm.pow 2).measurable] at h
    exact (le_of_mul_le_mul_left (show W⁻¹*(∫q:V,‖A q‖^2∂sphereVolume n)≤W⁻¹*W by
      rw [inv_mul_cancel₀ (roundVolume_mass_pos n).ne'];exact h) (inv_pos.mpr (roundVolume_mass_pos n)))
  obtain ⟨b,c,hLap,hmean,hgrad,hval,hjet,hc⟩:=hInv basis u hpi hA
    (fun L=>increment_polynomial_tensor_scalar_map hA hPoly L) ij
  let E:=∫q:V,‖A q‖^2∂sphereVolume n
  have hE0:0≤E:=integral_nonneg fun _=>sq_nonneg _
  have hN:‖u‖^2≤t^2:=pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hB:D*‖u‖^2*E≤C*t^2:=by
    change D*‖u‖^2*E≤C*t^2
    calc
      _≤D*t^2*W:=mul_le_mul (mul_le_mul_of_nonneg_left hN hD.le) hE hE0 (by positivity)
      _=(D*W)*t^2:=by ring
      _≤C*t^2:=by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        dsimp[C]
        have h0:0≤D*Real.sqrt W:=by positivity
        nlinarith only [h0]
  have hM:D*‖u‖*Real.sqrt E≤C*t:=by
    calc
      _≤D*t*Real.sqrt W:=mul_le_mul (mul_le_mul_of_nonneg_left hu hD.le) (Real.sqrt_le_sqrt hE)
        (Real.sqrt_nonneg _) (by positivity)
      _=(D*Real.sqrt W)*t:=by ring
      _≤C*t:=by
        apply mul_le_mul_of_nonneg_right _ ht.le
        dsimp[C]
        have h0:0≤D*W:=by positivity
        nlinarith only [h0]
  exact ⟨b,c,⟨hmean,hval.trans hB,hgrad.trans hB,hjet.trans (mul_le_mul_of_nonneg_left hE (by norm_num)),hc.trans hM⟩,hLap⟩

/-- Actual uniform component bound implies a true Hilbert fixed-rotation
increment. The component hypothesis is precisely the physical inverse
test, not the desired whole rotation bound. -/
theorem increment_fixed_component_dual (hn:0<n):
    ∃ C:ℝ,0<C∧∀ (basis:OrthonormalBasis (Fin (n+2)) ℝ V)(u:stabilizerCoordinates basis (0:V))
      {t:ℝ},0<t→t≤1/8→‖u‖≤t→∀ (X:Lp T 2 ρ){B:ℝ},0≤B→
      (∀(ij:I)(b:SmoothSphereTests n)(c:ℝ),IncrementComponentTest t C b c→
        |∫x:S,(roundLaplacian b.val x+c)*X x ij∂ρ|≤B)→
      ‖X-incrementTensorFixedLp (stabilizerExp basis (0:V) u) X‖≤((n+2:ℕ):ℝ)^2*B:=by
  obtain ⟨C,hC,hComp⟩:=increment_component_test_from_unit (n:=n) hn
  refine ⟨C,hC,?_⟩
  intro basis u t ht hts hu X B hB hTest
  let U:=stabilizerExp basis (0:V) u
  change ‖X-incrementTensorFixedLp U X‖≤((n+2:ℕ):ℝ)^2*B
  apply increment_polynomial_tensor_unit_dual_integral _ (by positivity)
  intro A hA hPoly hAn
  rw [incrementTensorFixed_difference_components U X hA]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he(ij:I):|∫x:S,X x ij*(A x ij-(incrementTensorAction U⁻¹ (A (stabilizerValue 0 U x))) ij)∂ρ|≤B:=by
    obtain ⟨b,c,hb,hLap⟩:=hComp basis u ht hts hu hA hPoly hAn ij
    refine le_of_eq ?_ |>.trans (hTest ij b c hb)
    congr 1
    apply integral_congr_ae (ae_of_all _ fun x=>?_)
    change X x ij*(A x ij-(incrementTensorAction U⁻¹ (A (stabilizerValue 0 U x))) ij)=(roundLaplacian b.val x+c)*X x ij
    rw [hLap x];ring
  refine (Finset.sum_le_sum (fun ij _=>he ij)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  ring

end YauGap.Rotation
