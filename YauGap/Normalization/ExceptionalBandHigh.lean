module

public import YauGap.Normalization.BandFromTail
public import YauGap.Normalization.SelectedPhysicalHodge

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Intrinsic YauGap.Resolvent

namespace YauGap.Normalization

variable {n : ℕ}

/-- Scale a single primitive to every high band; its amplitude grows
linearly but its derivative bound stays fixed. -/
theorem exists_scaled_highBand_primitive :
    ∃ B:ℝ,0≤B ∧ ∀ R:ℝ,0<R→∃ φ:ℝ→ℝ,ContDiff ℝ ∞ φ ∧
      (∀y,|φ y|≤R*B) ∧ (∀y,|y|≤R/2→φ y=0) ∧
      (∀y,0≤deriv φ y ∧ deriv φ y≤1) ∧
      (∀y,R≤|y|→|y|≤2*R→1≤deriv φ y) := by
  obtain ⟨ψ,B,hB,hψ,hψB,hzero,hder,hband⟩ :=
    exists_valueBand_primitive (c:=1) (C:=2) (by norm_num) (by norm_num)
  refine ⟨B,hB,fun R hR=>?_⟩
  let φ (x:ℝ) := R*ψ (x/R)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul (hψ.comp (contDiff_id.div_const R))
  have hD (x:ℝ) : deriv φ x=deriv ψ (x/R) := by
    have h := (((hψ.differentiable (by simp) (x/R)).hasDerivAt.comp x
      ((hasDerivAt_id' x).div_const R)).const_mul R).deriv
    change deriv φ x=R*(deriv ψ (x/R)*(1/R)) at h
    rw [h]; field_simp
  refine ⟨φ,hφ,fun x=>?_,fun x hx=>?_,fun x=>by rw [hD]; exact hder _,fun x hx hx'=>?_⟩
  · change |R*ψ (x/R)|≤_
    rw [abs_mul,abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (hψB _) hR.le
  · change R*ψ (x/R)=0
    rw [hzero (x/R) (by rw [abs_div,abs_of_pos hR];apply (div_le_iff₀ hR).mpr; linarith),mul_zero]
  · rw [hD]
    apply hband
    · rw [abs_div,abs_of_pos hR];exact (le_div_iff₀ hR).mpr (by simpa using hx)
    · rw [abs_div,abs_of_pos hR];exact (div_le_iff₀ hR).mpr hx'

/-- A genuine high-band bound with the explicit sublinear envelope
needed to remove the large-radius cutoff. The whole-area L² norm of f is
not used. -/
theorem exists_highBand_energy_envelope (hn:0<n) {D H:ℝ}
    (hD:0≤D) (hH:0≤H) :
    ∃ B:ℝ,0≤B ∧ ∀ R:ℝ,0<R→∀ (M:Set (E (n+2))) (hM:Hypersurface M)
      (f:E (n+2)→ℝ) (hf:ContDiff ℝ ∞ f) (a q:ℝ) (ha:0<a) (hq:0<q),
      let μ := selectedMeasure (areaProbability M) a q
      centeredIntrinsicDefect M μ ((n:ℝ)/2) f≤D→
      (∫ x,f x ∂areaProbability M)=0→
      (∫ x in {x | R/2 < |f x|},|f x|^(3/2:ℝ) ∂μ)≤H→
      (∫ x in {x | R ≤ |f x| ∧ |f x| ≤ 2*R},‖surfaceGradient M f x‖^2 ∂μ)≤
        (n:ℝ)*(R*B*((R/2)^(-1/2:ℝ)*H)+((R*B)^2*((R/2)^(-3/2:ℝ)*H))/2)+D := by
  obtain ⟨B,hB,hφ⟩ := exists_scaled_highBand_primitive
  refine ⟨B,hB,fun R hR M hM f hf a q ha hq hDf hmean htail=>?_⟩
  obtain ⟨φ,hφs,hφB,hφzero,hφd,hBand⟩ := hφ R hR
  let t := a^2/q
  have ht:0<t:=by positivity
  have htail' : t*(∫ x in {x | R/2 < |f x|},|f x|^(3/2:ℝ) ∂areaProbability M)≤H := by
    change (∫ x in {x | R/2 < |f x|},|f x|^(3/2:ℝ) ∂selectedMeasure (areaProbability M) a q)≤H at htail
    rw [selectedMeasure,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at htail
    exact htail
  obtain ⟨hL1,hMass⟩ := tail_l1_mass_from_threeHalves hM hf (show 0<R/2 by positivity) ht.le hH htail'
  let T := (R/2)^(-1/2:ℝ)*H
  let J := (R/2)^(-3/2:ℝ)*H
  let A := ((n:ℝ)/2)*(R*B*T+(0+(R*B)^2*J)/2)
  have hT:0≤T:=by dsimp [T]; positivity
  have hJ:0≤J:=by dsimp [J]; positivity
  have hA:0≤A:=by dsimp [A];positivity
  have hZ := primitive_massPair_bound hM hf hφs ht (mul_nonneg hR.le hB) hT hJ (Q:=0) (by norm_num)
    hφB hφzero hL1 hMass (by rw [hmean];simp)
  have hZ' : t*((n:ℝ)/2)*centeredAreaMassPair M f (φ ∘ f)≤A := by
    calc
      _ = ((n:ℝ)/2)*(t*centeredAreaMassPair M f (φ ∘ f)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (by positivity)
  have hD' : t*centeredIntrinsicDefect M (areaProbability M) ((n:ℝ)/2) f≤D := by
    rw [←centeredIntrinsicDefect_selectedMeasure hM ha hq]; exact hDf
  have h := restricted_valueBand_absorption hM hn hf hφs ht (K:=1) (by norm_num) hA hD hφd hBand hZ' hD'
  rw [mul_one] at h
  change (∫ x in {x | R ≤ |f x| ∧ |f x| ≤ 2*R},‖surfaceGradient M f x‖^2 ∂selectedMeasure (areaProbability M) a q)≤_
  rw [selectedMeasure,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
  rw [areaProbability,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (area_pos hM).le),smul_eq_mul]
  rw [mul_comm (area M)⁻¹,←div_eq_mul_inv]
  apply h.trans_eq
  dsimp [A,T,J]
  ring

end YauGap.Normalization
