module
public import YauGap.Rotation.ProjectorVariableActualInverseTests

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

structure ProjectorVariableTestBudget (r K:ℝ) (Y:V→V):Prop where
  smooth:ContDiff ℝ ∞ Y
  value:(∫q,‖radialTangentField Y q‖^2∂sphereVolume n)≤K*r^2
  jet:(∫q,‖oneFormJetRep Y q‖^2∂sphereVolume n)≤K

/-- One uniform dimensional constant simultaneously bounds every actual
inverse scalar component test, its projected basis-vector multiples,
and the true scalar divergence test multiplied by a basis vector.
This is precisely the arbitrary chosen-test scope needed for the
geometric projector-removal application. -/
theorem projectorVariable_inverse_test_budgets (n:ℕ) {C:ℝ} (hC:0≤C):
    ∃ K:ℝ, 0≤K ∧ ∀ r:ℝ, 0<r → r≤1 → ∀ (b:SmoothSphereTests n) (c:ℝ),
      IncrementComponentTest r C b c→
      ProjectorVariableTestBudget r K (gradient b.val) ∧
      (∀k l:Fin (n+2), ProjectorVariableTestBudget r K
        (fun q=>projectorVariableGradientComponent b.val k q • coordinateVector l)) ∧
      (∀k l:Fin (n+2), ProjectorVariableTestBudget r K
        (fun q=>incrementScalarDivTest b.val (coordinateVector k) q • coordinateVector l)):=by
  obtain ⟨D,hD,hProduct⟩:=projectorVariable_scalar_coordinate_vector_budget n
  let W:ℝ:=(roundVolume n).real univ
  have hW:0≤W:=measureReal_nonneg
  let A:=2*(1+((n:ℝ)-1)^2)*C
  let J:=3*(4*W+(n:ℝ)^2*C+4*((n:ℝ)-1)^2*C)
  let E:=2*(4*W+C)
  have hA:0≤A:=by dsimp[A];positivity
  have hJ:0≤J:=by dsimp[J];positivity
  have hE:0≤E:=by dsimp[E];positivity
  let K:= C+4*W+D*(C+E)+D*(A+J)
  have hK:0≤K:=by dsimp[K];positivity
  have hKc:C≤K:=by dsimp[K];nlinarith only [hW,mul_nonneg hD.le (add_nonneg hC hE),mul_nonneg hD.le (add_nonneg hA hJ)]
  have hKw:4*W≤K:=by dsimp[K];nlinarith only [hC,mul_nonneg hD.le (add_nonneg hC hE),mul_nonneg hD.le (add_nonneg hA hJ)]
  have hKComp:D*(C+E)≤K:=by dsimp[K];nlinarith only [hC,hW,mul_nonneg hD.le (add_nonneg hA hJ)]
  have hKPhi:D*(A+J)≤K:=by dsimp[K];nlinarith only [hC,hW,mul_nonneg hD.le (add_nonneg hC hE)]
  refine ⟨K,hK,?_⟩
  intro r hr hr1 b c htest
  have hR:r^2≤1:=by simpa only [one_pow] using pow_le_pow_left₀ hr.le hr1 2
  have hGbound: (∫q,‖roundGradient b.val q‖^2∂sphereVolume n)≤C:=
    htest.grad.trans ((mul_le_mul_of_nonneg_left hR hC).trans_eq (mul_one _))
  have hBbound:(∫q,(b.val q)^2∂sphereVolume n)≤C:=
    htest.value.trans ((mul_le_mul_of_nonneg_left hR hC).trans_eq (mul_one _))
  constructor
  · refine ⟨smooth_gradient_contDiff b.property,?_,?_⟩
    · have hEq:(∫q,‖radialTangentField (gradient b.val) q‖^2∂sphereVolume n)
          =∫q,‖roundGradient b.val q‖^2∂sphereVolume n:=by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=(μHE[n+1]:Measure (LocalAmbient n))) (isCompact_unitSphere n).measurableSet] with q hq
        rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq];rfl
      rw [hEq]
      exact htest.grad.trans (mul_le_mul_of_nonneg_right hKc (sq_nonneg _))
    · rw [←projectorVariable_jet_norm_sq (gradient b.val) (smooth_gradient_contDiff b.property)]
      exact htest.jet.trans hKw
  constructor
  · intro k l
    let f:=projectorVariableGradientComponent b.val k
    have hf:=projectorVariable_gradientComponent_smooth b.property k
    obtain ⟨hA₁,hJ₁⟩:=projectorVariable_gradientComponent_budget b.property k
    have hF:(∫q,f q^2∂sphereVolume n)≤C*r^2:=hA₁.trans htest.grad
    have hJF:(∫q,‖roundGradient f q‖^2∂sphereVolume n)≤E:=
      hJ₁.trans (mul_le_mul_of_nonneg_left (add_le_add htest.jet hGbound) (by norm_num))
    obtain ⟨hV,hT⟩:=hProduct l f hf
    refine ⟨hf.smul contDiff_const,?_,?_⟩
    · refine hV.trans ((mul_le_mul_of_nonneg_left hF hD.le).trans ?_)
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE) hD.le).trans hKComp) (sq_nonneg _)
    · exact hT.trans ((mul_le_mul_of_nonneg_left (add_le_add (hF.trans ((mul_le_mul_of_nonneg_left hR hC).trans_eq (mul_one _))) hJF) hD.le).trans hKComp)
  · intro k l
    let v:LocalAmbient n:=coordinateVector k
    have hv:‖v‖=1:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one k
    let f:=incrementScalarDivTest b.val v
    have hf:=increment_scalarDivTest_smooth b.property v
    obtain ⟨hF,hJF⟩:=increment_scalarDivTest_integrated b.property v hv.le
    have hB':(∫q,‖b.val q‖^2∂sphereVolume n)≤C*r^2:=by simpa only [Real.norm_eq_abs,sq_abs] using htest.value
    have hB'':(∫q,‖b.val q‖^2∂sphereVolume n)≤C:=by simpa only [Real.norm_eq_abs,sq_abs] using hBbound
    have hF':(∫q,f q^2∂sphereVolume n)≤A*r^2:=by
      rw [show (∫q,f q^2∂sphereVolume n)=∫q,‖f q‖^2∂sphereVolume n from by simp only [Real.norm_eq_abs,sq_abs]]
      refine hF.trans ((mul_le_mul_of_nonneg_left (add_le_add htest.grad
        (mul_le_mul_of_nonneg_left hB' (sq_nonneg _))) (by norm_num)).trans_eq ?_)
      dsimp[A];ring
    have hCol:‖actualTensorColumnCLM v‖^2≤1:=by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) ((incrementTensorColumn_opNorm_le v).trans_eq hv) 2
    have hJF':(∫q,‖roundGradient f q‖^2∂sphereVolume n)≤J:=by
      refine hJF.trans ?_
      dsimp[J]
      have hJ₀:0≤‖oneFormJetL2 (gradient b.val) (smooth_gradient_contDiff b.property)‖^2:=sq_nonneg _
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        ((mul_le_mul_of_nonneg_right hCol hJ₀).trans (by rw [one_mul];exact htest.jet))
        (mul_le_mul_of_nonneg_left hGbound (sq_nonneg _)))
        (mul_le_mul_of_nonneg_left hB'' (by positivity))) (by norm_num)
    obtain ⟨hV,hT⟩:=hProduct l f hf
    refine ⟨hf.smul contDiff_const,?_,?_⟩
    · refine hV.trans ((mul_le_mul_of_nonneg_left hF' hD.le).trans ?_)
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hJ) hD.le).trans hKPhi) (sq_nonneg _)
    · exact hT.trans ((mul_le_mul_of_nonneg_left (add_le_add (hF'.trans ((mul_le_mul_of_nonneg_left hR hA).trans_eq (mul_one _))) hJF') hD.le).trans hKPhi)

end YauGap.Rotation
