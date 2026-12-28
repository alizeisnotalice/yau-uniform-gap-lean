module

public import YauGap.Sampling.ActualSpatialCutoffValues
public import YauGap.Normalization.Dyadic

@[expose] public noncomputable section
open Filter Function Finset Set
open scoped BigOperators ContDiff Topology
namespace YauGap.Sampling

def actualSpatialLog (d:ℝ) : ℝ:=Real.log d/Real.log 2

theorem actualSpatialLog_mono {d e:ℝ} (hd:0<d) (h:d≤e) :
    actualSpatialLog d≤actualSpatialLog e :=
  div_le_div_of_nonneg_right (Real.log_le_log hd h) (Real.log_pos (by norm_num)).le

theorem actualSpatialLog_pow (j:ℤ) : actualSpatialLog ((2:ℝ)^j)=(j:ℝ) := by
  unfold actualSpatialLog
  rw [Real.log_zpow]
  field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

theorem actualSpatialLog_mul_two {d:ℝ} (hd:0<d) :
    actualSpatialLog (2*d)=actualSpatialLog d+1 := by
  unfold actualSpatialLog
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) hd.ne']
  field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  ring

theorem actualSpatialLog_div_two {d:ℝ} (hd:0<d) :
    actualSpatialLog (d/2)=actualSpatialLog d-1 := by
  unfold actualSpatialLog
  rw [Real.log_div hd.ne' (by norm_num : (2:ℝ)≠0)]
  field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

theorem actualSpatialRho_radius {d:ℝ} (hd:0<d) {j:ℤ}
    (h:actualDyadicRho j (actualSpatialLog d)≠0):
    (2:ℝ)^j/2<d∧d<2*(2:ℝ)^j := by
  constructor
  · by_contra! he
    have hL:=actualSpatialLog_mono hd he
    rw [actualSpatialLog_div_two (zpow_pos (by norm_num) _),actualSpatialLog_pow] at hL
    exact h (actualDyadicRho_zero (Or.inl hL))
  · by_contra! he
    have hL:=actualSpatialLog_mono (mul_pos (by norm_num) (zpow_pos (by norm_num) _)) he
    rw [actualSpatialLog_mul_two (zpow_pos (by norm_num) _),actualSpatialLog_pow] at hL
    exact h (actualDyadicRho_zero (Or.inr hL))

theorem actualSpatialWide_radius {d:ℝ} (hd:0<d) {j:ℤ}
    (h:actualDyadicWide j (actualSpatialLog d)≠0):
    (2:ℝ)^j/4<d∧d<4*(2:ℝ)^j := by
  constructor
  · by_contra! he
    have hL:=actualSpatialLog_mono hd he
    rw [show (2:ℝ)^j/4=((2:ℝ)^j/2)/2 by ring,
      actualSpatialLog_div_two (by positivity),actualSpatialLog_div_two (by positivity),actualSpatialLog_pow] at hL
    exact h (actualDyadicWide_zero (Or.inl (by linarith)))
  · by_contra! he
    have hL:=actualSpatialLog_mono (mul_pos (by norm_num) (zpow_pos (by norm_num) _)) he
    rw [show 4*(2:ℝ)^j=2*(2*(2:ℝ)^j) by ring,
      actualSpatialLog_mul_two (by positivity),actualSpatialLog_mul_two (by positivity),actualSpatialLog_pow] at hL
    exact h (actualDyadicWide_zero (Or.inr (by linarith)))

theorem actualSpatialWide_comparable {d:ℝ} (hd:0<d) {i j:ℤ}
    (hi:actualDyadicWide i (actualSpatialLog d)≠0)
    (hj:actualDyadicWide j (actualSpatialLog d)≠0):
    (2:ℝ)^i<16*(2:ℝ)^j ∧ (2:ℝ)^j<16*(2:ℝ)^i := by
  have h₁:=actualSpatialWide_radius hd hi
  have h₂:=actualSpatialWide_radius hd hj
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

def actualSpatialScaleList (lower upper:ℝ):Finset ℤ :=
  Finset.Icc ⌊actualSpatialLog lower⌋ ⌊actualSpatialLog upper⌋

theorem actualSpatialScaleList_upper {lower upper:ℝ} (hU:0<upper) {j:ℤ}
    (hj:j∈actualSpatialScaleList lower upper) : (2:ℝ)^j≤upper := by
  have hj':j≤⌊actualSpatialLog upper⌋:=(Finset.mem_Icc.mp hj).2
  have hJ : (j:ℝ)≤(⌊actualSpatialLog upper⌋:ℝ):=by exact_mod_cast hj'
  have hL:(j:ℝ)≤actualSpatialLog upper:=hJ.trans (Int.floor_le _)
  by_contra! he
  have hD:=Real.log_lt_log hU he
  have hL':actualSpatialLog upper<actualSpatialLog ((2:ℝ)^j):=
    div_lt_div_of_pos_right hD (Real.log_pos (by norm_num))
  rw [actualSpatialLog_pow] at hL'
  linarith

theorem actualSpatialScaleList_coverage {lower upper d:ℝ}
    (hL:0<lower) (hd:lower≤d) (hu:d≤upper/4) :
    ⌊actualSpatialLog d⌋∈actualSpatialScaleList lower upper ∧
      ⌊actualSpatialLog d⌋+1∈actualSpatialScaleList lower upper := by
  have hd0:=hL.trans_le hd
  have hU:0<upper:=by linarith
  have hm:=Int.floor_mono (actualSpatialLog_mono hL hd)
  have hL':actualSpatialLog d≤actualSpatialLog upper-2:=by
    have hh:=actualSpatialLog_mono hd0 hu
    rw [show upper/4=upper/2/2 by ring,actualSpatialLog_div_two (half_pos hU),
      actualSpatialLog_div_two hU] at hh
    linarith
  have hF:⌊actualSpatialLog d⌋+1≤⌊actualSpatialLog upper⌋:=by
    have h:=Int.floor_le (actualSpatialLog d)
    have h':((⌊actualSpatialLog d⌋+1:ℤ):ℝ)≤actualSpatialLog upper:=by push_cast;linarith
    exact Int.le_floor.mpr h'
  exact ⟨Finset.mem_Icc.mpr ⟨hm,by omega⟩,Finset.mem_Icc.mpr ⟨by omega,hF⟩⟩

/-- Uniform finite list coverage at retained points, with upper radii
actually at most the chosen small maximal scale. -/
theorem actualSpatialChi_physical_partition {K δ V H Z lower upper d:ℝ}
    (hL:0<lower) (hd:lower≤d) (hU:d≤upper/4)
    (hScore:∀j,actualSpatialScores K δ V H Z j≤1/8) :
    ∑j∈actualSpatialScaleList lower upper,(actualSpatialChi K δ V H Z (actualSpatialLog d) j)^2=1 :=
  actualSpatialChi_square_sum_eq _ (actualSpatialScaleList_coverage hL hd hU).1
    (actualSpatialScaleList_coverage hL hd hU).2 hScore

theorem actualSpatialLog_small_change {d e:ℝ} (hd:0<d) (h:|e-d|≤d/4):
    0<e∧|actualSpatialLog e-actualSpatialLog d|≤1/2 := by
  have hE:=abs_le.mp h
  have he:0<e:=by linarith
  have hL:1/2≤(e/d)^2:=by
    have h₁ : 3/4≤e/d:=(le_div_iff₀ hd).mpr (by linarith)
    nlinarith [sq_nonneg (e/d-3/4)]
  have hU:(e/d)^2≤2:=by
    have h₁:e/d≤5/4:=(div_le_iff₀ hd).mpr (by linarith)
    nlinarith [mul_nonneg (div_nonneg he.le hd.le) (by linarith : 0≤5/4-e/d)]
  have hP:0<e/d:=div_pos he hd
  have hhL:=Real.log_le_log (by norm_num : 0<(1/2:ℝ)) hL
  have hhU:=Real.log_le_log (sq_pos_of_pos hP) hU
  rw [show (1/2:ℝ)=(2:ℝ)⁻¹ by norm_num,Real.log_inv,Real.log_pow,Real.log_div he.ne' hd.ne'] at hhL
  rw [Real.log_pow,Real.log_div he.ne' hd.ne'] at hhU
  push_cast at hhL hhU
  refine ⟨he,abs_le.mpr ⟨?_,?_⟩⟩
  · unfold actualSpatialLog
    rw [←sub_div]
    exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr (by linarith)
  · unfold actualSpatialLog
    rw [←sub_div]
    exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr (by linarith)

end YauGap.Sampling
