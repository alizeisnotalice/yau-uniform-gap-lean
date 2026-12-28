module
public import YauGap.Rotation.IncrementTensorFixedDual

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "T" => CovariantTensor n
local notation "G" => orthogonalStabilizer (0:V)
local notation "ρ" => sphericalProbability V

def incrementCompensatingProduct (ξ:S→ℝ)(hξ:MemLp ξ ∞ ρ)(P:Lp T 2 ρ):Lp T 2 ρ:=
  (hξ.smul (Lp.memLp P)).toLp (fun x:S=>ξ x • P x)

theorem incrementCompensatingProduct_ae (ξ:S→ℝ)(hξ:MemLp ξ ∞ ρ)(P:Lp T 2 ρ):
    (incrementCompensatingProduct ξ hξ P:S→T)=ᵐ[ρ]fun x=>ξ x • P x:=
  (hξ.smul (Lp.memLp P)).coeFn_toLp

theorem incrementTensorFixedLp_sub (U:G)(A B:Lp T 2 ρ):
    incrementTensorFixedLp U (A-B)=incrementTensorFixedLp U A-incrementTensorFixedLp U B:=by
  apply Lp.ext
  have hS:∀ᵐ x:S ∂ρ,(A-B) (rotationEvaluation x U⁻¹)=
      A (rotationEvaluation x U⁻¹)-B (rotationEvaluation x U⁻¹):=by
    have h:=Lp.coeFn_sub A B
    exact (measurePreserving_rotationProbability U⁻¹).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [incrementTensorFixedLp_ae U (A-B),incrementTensorFixedLp_ae U A,incrementTensorFixedLp_ae U B,
    Lp.coeFn_sub (incrementTensorFixedLp U A) (incrementTensorFixedLp U B),hS] with x hx ha hb hd hs
  rw [hx,hd,Pi.sub_apply,ha,hb]
  change incrementTensorAction U ((A-B) (rotationEvaluation x U⁻¹))=
    incrementTensorAction U (A (rotationEvaluation x U⁻¹))-incrementTensorAction U (B (rotationEvaluation x U⁻¹))
  rw [hs,map_sub]

theorem incrementTensorFixed_decomp_bound (U:G)(A B:Lp T 2 ρ):
    ‖A-incrementTensorFixedLp U A‖≤
      ‖(A-B)-incrementTensorFixedLp U (A-B)‖+2*‖B‖:=by
  calc
    ‖A-incrementTensorFixedLp U A‖=
        ‖((A-B)-incrementTensorFixedLp U (A-B))+(B-incrementTensorFixedLp U B)‖:=by
      congr 1
      rw [incrementTensorFixedLp_sub]
      abel
    _≤‖(A-B)-incrementTensorFixedLp U (A-B)‖+‖B-incrementTensorFixedLp U B‖:=norm_add_le _ _
    _≤_:=by
      refine add_le_add_right ?_ _
      exact (norm_sub_le _ _).trans_eq (by rw [incrementTensorFixedLp_norm];ring)

end YauGap.Rotation
