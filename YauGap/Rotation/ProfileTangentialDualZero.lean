module
public import YauGap.Rotation.ProfileTangentialDualFullSequence

@[expose] public noncomputable section
open MeasureTheory Set Filter Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem profileTangentialZero_size {M:Set V}(hM:Hypersurface M){x y:V}
    (hx:‖x‖=1)(hy:y∈M)(hs:⟪x,y⟫_ℝ∈Icc 0 1):
    ‖profileTangentialZero M x y‖≤(3*(n:ℝ)+3):=by
  let s:=⟪x,y⟫_ℝ
  let z:=surfaceTangent M y x
  have hz:‖z‖≤1:=(wedge_surfaceTangent_norm_le hM hy x).trans_eq hx
  have hy1:=hM.2.2.1 y hy
  have hd:1≤1+s:=by linarith[hs.1]
  have hds:0<1+s:=by linarith
  have hB:s∈closedBall (1/2:ℝ) (3/4:ℝ):=by
    rw [mem_closedBall,Real.dist_eq,abs_le]
    exact ⟨by linarith[hs.1],by linarith[hs.2]⟩
  have hSum:‖x+y‖≤2:=by simpa [hx,hy1,one_add_one_eq_two] using norm_add_le x y
  have h1:‖(n:ℝ)•y‖=(n:ℝ):=by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),hy1,mul_one]
  have h2:‖((n:ℝ)*s/(1+s))•(x+y)‖≤2*(n:ℝ):=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hs.1) hds.le)]
    have hCoef:(n:ℝ)*s/(1+s)≤(n:ℝ):=(div_le_self (mul_nonneg (Nat.cast_nonneg _) hs.1) hd).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hs.2)
    exact (mul_le_mul hCoef hSum (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)
  have h3:‖(1/(1+s))•z‖≤1:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (mul_le_mul ((div_le_self zero_le_one hd)) hz (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h4:‖(⟪x,z⟫_ℝ/(1+s)^2)•(x+y)‖≤2:=by
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (1+s))]
    have hCoef:|⟪x,z⟫_ℝ|/(1+s)^2≤1:=
      (div_le_self (abs_nonneg _) (by nlinarith [sq_nonneg s,hs.1])).trans
      ((abs_real_inner_le_norm x z).trans (by simpa [hx] using hz))
    exact (mul_le_mul hCoef hSum (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  change ‖(n:ℝ)•y-((n:ℝ)*s/wedgeTransportDenom s)•(x+y)+(1/wedgeTransportDenom s)•z-
    (⟪x,z⟫_ℝ/wedgeTransportDenom s^2)•(x+y)‖≤_
  rw [show wedgeTransportDenom s=1+s by simp [wedgeTransportDenom,wedgeTransportBump.one_of_mem_closedBall hB]]
  refine (norm_sub_le _ _).trans ?_
  have hh:=norm_add_le ((n:ℝ)•y-((n:ℝ)*s/(1+s))•(x+y)) ((1/(1+s))•z)
  have hh':=norm_sub_le ((n:ℝ)•y) (((n:ℝ)*s/(1+s))•(x+y))
  linarith

end YauGap.Rotation
