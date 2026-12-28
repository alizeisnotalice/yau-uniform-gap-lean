module
public import YauGap.Rotation.IncrementTensorCoordinates
public import YauGap.Rotation.IncrementScalarMixedLoad

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure NormedSpace YauGap.Geometry YauGap.Hodge YauGap.Harmonic
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "H" => CovariantTensor n
local notation "G" => orthogonalStabilizer (0:V)
set_option maxHeartbeats 1500000

theorem increment_exp_operator_deviation
    (e:OrthonormalBasis (Fin (n+2)) ℝ V)(u:stabilizerCoordinates e (0:V))(hu:‖u‖≤Real.pi):
    ‖stabilizerValue 0 (stabilizerExp e 0 u)-1‖≤‖u‖:=by
  let A:=stabilizerOperator e (0:V) u
  have hA:=stabilizerOperator_skew e (0:V) u
  have hnorm:‖A‖≤Real.pi:=(norm_stabilizerOperator_le e 0 u).trans hu
  change ‖exp A-1‖≤‖u‖
  have hpath:∃ p:SmoothRotationPath V,p.value 0=1∧p.value 1=exp A:=by
    refine ⟨skewExpPath A hA,?_,?_⟩
    · change exp ((0:ℝ)•A)=1;rw [zero_smul,exp_zero]
    · change exp ((1:ℝ)•A)=exp A;rw [one_smul]
  calc
    _≤rotationOperatorDistance (exp A):=norm_sub_one_le_rotationOperatorDistance hpath
    _=‖u‖:=by rw [rotationOperatorDistance_exp hA hnorm,stabilizerOperator_rotationSpeedSq,Real.sqrt_sq (norm_nonneg _)]

theorem increment_stabilizerValue_norm (U:G):‖stabilizerValue 0 U‖=1:=by
  have h:=CStarRing.norm_coe_unitary_mul (U.1:unitary B) (1:B)
  simpa [stabilizerValue] using h

theorem incrementTensorAction_deviation:
    ∃C:ℝ,0≤C∧∀ (e:OrthonormalBasis (Fin (n+2)) ℝ V)
      (u:stabilizerCoordinates e (0:V)),‖u‖≤Real.pi→∀A:H,
      ‖incrementTensorAction (stabilizerExp e 0 u) A-A‖≤C*‖u‖*‖A‖:=by
  let C:=2*‖covariantCoordinatesCLM (n:=n)‖*‖incrementTensorInverse (n:=n)‖
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro e u hu A
  let U:=stabilizerExp e (0:V) u
  let R:=stabilizerValue (0:V) U
  let I:=stabilizerValue (0:V) U⁻¹
  let T:=incrementTensorInverse A
  have hR:‖R-1‖≤‖u‖:=increment_exp_operator_deviation e u hu
  have hI:‖I-1‖≤‖u‖:=by
    have h:=increment_exp_operator_deviation e (-u) (by simpa only [norm_neg] using hu)
    rw [stabilizerExp_neg,norm_neg] at h
    exact h
  have hnI:‖I‖=1:=increment_stabilizerValue_norm U⁻¹
  have hTI:‖T*I‖≤‖T‖:=(norm_mul_le _ _).trans_eq (by rw [hnI,mul_one])
  have hEq:R*(T*I)-T=(R-1)*(T*I)+T*(I-1):=by
    simp only [sub_mul,mul_sub,one_mul,mul_one]
    abel
  have hOp:‖R*(T*I)-T‖≤2*‖u‖*‖T‖:=by
    rw [hEq]
    calc
      _≤‖(R-1)*(T*I)‖+‖T*(I-1)‖:=norm_add_le _ _
      _≤‖R-1‖*‖T*I‖+‖T‖*‖I-1‖:=add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _≤‖u‖*‖T‖+‖T‖*‖u‖:=add_le_add
        (mul_le_mul hR hTI (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hI (norm_nonneg _))
      _=_:=by ring
  have hA:covariantCoordinates T=A:=incrementTensorInverse_coords A
  calc
    _=‖covariantCoordinatesCLM (R*(T*I)-T)‖:=by
      rw [incrementTensorAction_apply]
      change ‖covariantCoordinatesCLM (R*(T*I))-A‖=_
      rw [map_sub,covariantCoordinatesCLM_apply T,hA]
    _≤‖covariantCoordinatesCLM (n:=n)‖*‖R*(T*I)-T‖:=(covariantCoordinatesCLM (n:=n)).le_opNorm _
    _≤‖covariantCoordinatesCLM (n:=n)‖*(2*‖u‖*‖T‖):=mul_le_mul_of_nonneg_left hOp (norm_nonneg (covariantCoordinatesCLM (n:=n)))
    _≤‖covariantCoordinatesCLM (n:=n)‖*(2*‖u‖*(‖incrementTensorInverse (n:=n)‖*‖A‖)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((incrementTensorInverse (n:=n)).le_opNorm A) (by positivity)) (norm_nonneg (covariantCoordinatesCLM (n:=n)))
    _=_:=by dsimp [C];ring

end YauGap.Rotation
