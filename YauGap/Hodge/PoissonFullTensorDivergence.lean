module

public import YauGap.Hodge.BulkPairBound
public import YauGap.Hodge.GlobalTangentialApproxBlend
public import YauGap.Hodge.ProductTest
public import YauGap.Rotation.ExponentialTensorAction

@[expose] public noncomputable section
open scoped BigOperators ContDiff InnerProductSpace MeasureTheory Topology
open Set Metric Filter Function MeasureTheory
open YauGap.Geometry YauGap.Rotation

namespace YauGap.Hodge

variable {n : ℕ}
local notation "V" => LocalAmbient n
local notation "e" => EuclideanSpace.basisFun (Fin (n+2)) ℝ

theorem poissonTensor_constant_tangent (q u : V) (hq : ‖q‖=1) :
    radialTangentField (fun _ : V => u) q=sphereTangentProjection q u := by
  rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one hq,roundProjection,
      sphereTangentProjection_apply,real_inner_comm q u]

/-- The two terms of the covariant divergence of a projected tensor column. -/
def poissonTensorDivRow (H : V→V→L[ℝ]V) (q u v : V) : V :=
  covariantDerivative (fun y=>H y v) q (sphereTangentProjection q u) +
    traceCLM n (covariantDerivative (fun _ : V=>u) q) • radialTangentField (fun y=>H y v) q

/-- The intrinsic divergence, with both tensor slots projected tangent to
the sphere, expressed in any ambient orthonormal frame. -/
def poissonTensorDivBasis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (H : V→V→L[ℝ]V) (q : V) : V :=
  ∑ i, poissonTensorDivRow H q (b i) (b i)

def poissonFullTensorDiv (H : V→V→L[ℝ]V) (q : V) : V :=
  poissonTensorDivBasis e H q

theorem poissonTensor_covariant_const_smul (q : V) (hq : ‖q‖=1) (k : ℝ)
    {W : V→V} (hW : ContDiff ℝ ∞ W) :
    covariantDerivative (fun y=>k • W y) q=k • covariantDerivative W q := by
  rw [covariantDerivative_smul hq (differentiableAt_const k) (hW.contDiffAt.of_le (by simp))]
  have hG : roundGradient (fun _ : V=>(k:ℝ)) q=0 := by
    simp [roundGradient,roundProjection,gradient_const]
  rw [hG,map_zero,ContinuousLinearMap.zero_smulRight,add_zero]

theorem poissonTensor_radial_const_smul (k : ℝ) (W : V→V) :
    radialTangentField (fun y=>k • W y)=fun y=>k • radialTangentField W y := by
  rw [radialTangentField_smul]
  rfl

theorem poissonTensorDivRow_add_left (H : V→V→L[ℝ]V) (q : V) (hq : ‖q‖=1)
    (u w v : V) :
    poissonTensorDivRow H q (u+w) v=poissonTensorDivRow H q u v+poissonTensorDivRow H q w v := by
  have hq0 : q≠0 := by intro h; simp [h] at hq
  unfold poissonTensorDivRow
  rw [map_add,map_add,show (fun _ : V=>u+w)=(fun y : V=>(fun _ : V=>u) y+(fun _ : V=>w) y) from rfl,
    covariantDerivative_add_smooth hq0 contDiff_const contDiff_const,map_add,add_smul]
  abel

theorem poissonTensorDivRow_smul_left (H : V→V→L[ℝ]V) (q : V) (hq : ‖q‖=1)
    (k : ℝ) (u v : V) :
    poissonTensorDivRow H q (k•u) v=k•poissonTensorDivRow H q u v := by
  unfold poissonTensorDivRow
  rw [map_smul,map_smul,show (fun _ : V=>k•u)=(fun y : V=>k•(fun _ : V=>u) y) from rfl,
    poissonTensor_covariant_const_smul q hq _ contDiff_const,map_smul,smul_add,smul_smul]
  rfl

theorem poissonTensorDivRow_add_right (H : V→V→L[ℝ]V) (hH : ContDiff ℝ ∞ H)
    (q : V) (hq : ‖q‖=1) (u v w : V) :
    poissonTensorDivRow H q u (v+w)=poissonTensorDivRow H q u v+poissonTensorDivRow H q u w := by
  have hq0 : q≠0 := by intro h; simp [h] at hq
  unfold poissonTensorDivRow
  rw [show (fun y=>H y (v+w))=(fun y=>H y v+H y w) from funext fun y=>map_add (H y) _ _,
    covariantDerivative_add_smooth hq0 (hH.clm_apply contDiff_const) (hH.clm_apply contDiff_const),
    radialTangentField_add]
  simp only [smul_add]
  change (covariantDerivative (fun y=>H y v) q (sphereTangentProjection q u)+
      covariantDerivative (fun y=>H y w) q (sphereTangentProjection q u))+
    (_ • radialTangentField (fun y=>H y v) q+_ • radialTangentField (fun y=>H y w) q)=_
  abel

theorem poissonTensorDivRow_smul_right (H : V→V→L[ℝ]V) (hH : ContDiff ℝ ∞ H)
    (q : V) (hq : ‖q‖=1) (k : ℝ) (u v : V) :
    poissonTensorDivRow H q u (k•v)=k•poissonTensorDivRow H q u v := by
  unfold poissonTensorDivRow
  rw [show (fun y=>H y (k•v))=(fun y=>k•H y v) from funext fun y=>map_smul (H y) _ _,
    poissonTensor_covariant_const_smul q hq k (hH.clm_apply contDiff_const),
    poissonTensor_radial_const_smul]
  simp only [smul_add,smul_smul]
  change k•covariantDerivative (fun y=>H y v) q (sphereTangentProjection q u)+_=_
  rw [mul_comm (traceCLM n (covariantDerivative (fun _ : V=>u) q)) k]

def poissonTensorDivBilinear (H : V→V→L[ℝ]V) (hH : ContDiff ℝ ∞ H)
    (q : V) (hq : ‖q‖=1) : V→ₗ[ℝ]V→ₗ[ℝ]V :=
  LinearMap.mk₂ ℝ (poissonTensorDivRow H q)
    (poissonTensorDivRow_add_left H q hq)
    (poissonTensorDivRow_smul_left H q hq)
    (poissonTensorDivRow_add_right H hH q hq)
    (poissonTensorDivRow_smul_right H hH q hq)

/-- Contraction of any bilinear map over an orthonormal frame is invariant
under changing that frame. -/
theorem poissonTensor_bilinear_contraction {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : OrthonormalBasis ι ℝ V) (c : OrthonormalBasis κ ℝ V) (B : V→ₗ[ℝ]V→ₗ[ℝ]V) :
    (∑ i, B (b i) (b i))=∑ j, B (c j) (c j) := by
  calc
    _ = ∑ i,∑ j,⟪c j,b i⟫_ℝ • B (c j) (b i) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        B (b i) (b i) = B (∑ j,⟪c j,b i⟫_ℝ • c j) (b i) :=
          congrArg (fun v=>B v (b i)) (c.sum_repr' (b i)).symm
        _ = _ := by simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
    _ = ∑ j,∑ i,⟪c j,b i⟫_ℝ • B (c j) (b i) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      calc
        (∑ i,⟪c j,b i⟫_ℝ • B (c j) (b i)) =
            B (c j) (∑ i, ⟪b i,c j⟫_ℝ • b i) := by
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul,real_inner_comm (c j) (b i)]
        _ = _ := by rw [b.sum_repr']

theorem poissonTensorDivBasis_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {H : V→V→L[ℝ]V} (hH : ContDiff ℝ ∞ H)
    {q : V} (hq : ‖q‖=1) :
    poissonTensorDivBasis b H q=poissonFullTensorDiv H q :=
  poissonTensor_bilinear_contraction b e (poissonTensorDivBilinear H hH q hq)

theorem poissonTensor_covariant_pair (A B : V→L[ℝ]V) :
    ⟪covariantCoordinates A,covariantCoordinates B⟫_ℝ=∑ j,⟪A (e j),B (e j)⟫_ℝ := by
  rw [PiLp.inner_apply]
  simp only [covariantCoordinates,Real.inner_apply,WithLp.ofLp_toLp]
  change (∑ i : Fin (n+2) × Fin (n+2),
    ⟪e i.1,A (e i.2)⟫_ℝ*⟪e i.1,B (e i.2)⟫_ℝ)=_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = ∑ i, ⟪A (e j),e i⟫_ℝ*⟪e i,B (e j)⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm (e i) (A (e j))]
    _ = _ := (EuclideanSpace.basisFun (Fin (n+2)) ℝ).sum_inner_mul_inner _ _

end YauGap.Hodge
