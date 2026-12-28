module
public import YauGap.Sampling.LocalInnerMeasureScale

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge
open Metric Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology

variable {n : ℕ}

/-- Genuine scaled weak equation for the same two positive profiles.
The normalized charge is a_{j-1}-δ a_j with measure ρ/δ. -/
theorem localPositiveSourceDistribution_scale (ρ : Measure (E (n+2))) (U : Set (E (n+2)))
    (Z W : E (n+2)→ℝ) (hEq : localPositiveSourceDistribution ρ U Z (fun y=>W y-Z y))
    (δ α : ℝ) (hδ : 0<δ) :
    localPositiveSourceDistribution (ENNReal.ofReal δ⁻¹•ρ) U (fun y=>α*Z y)
      (fun y=>(α*δ)*W y-δ*(α*Z y)) := by
  intro φ hφ hSup
  have he:=hEq φ hφ hSup
  have hL : (∫ y,α*Z y*roundLaplacian φ y ∂sphereVolume n)=
      α*(∫ y,Z y*roundLaplacian φ y ∂sphereVolume n) := by
    simp_rw [mul_assoc]
    rw [integral_const_mul]
  have hR : (∫ y,((α*δ)*W y-δ*(α*Z y))*φ y ∂(ENNReal.ofReal δ⁻¹•ρ))=
      α*(∫ y,(W y-Z y)*φ y ∂ρ) := by
    rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hδ.le),smul_eq_mul]
    have heq (y:E (n+2)) : ((α*δ)*W y-δ*(α*Z y))*φ y=δ*α*((W y-Z y)*φ y):=by ring
    simp_rw [heq]
    rw [integral_const_mul,←mul_assoc,←mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul]
  change (∫ y,α*Z y*roundLaplacian φ y ∂sphereVolume n)=_
  rw [hL,hR,he,mul_neg]

/-- If the actual local surface mass vanishes, the same PDE is genuinely
homogeneous there, even when the omitted earlier values are unbounded. -/
theorem localPositiveSourceDistribution_zero_area (ρ : Measure (E (n+2)))
    (hρ : ∀ᵐ y ∂ρ,y∈unitSphere n) (U V : Set (E (n+2)))
    (hUV : V⊆U) (hV : ρ V=0)
    (Z W : E (n+2)→ℝ) (hEq : localPositiveSourceDistribution ρ U Z (fun y=>W y-Z y)) :
    localPositiveSourceDistribution (0 : Measure (E (n+2))) V Z (fun _=>0) := by
  intro φ hφ hSup
  have h := hEq φ hφ (hSup.trans hUV)
  have hZero : (∫ y,(W y-Z y)*φ y ∂ρ)=0 := by
    have hOff : ∀ᵐ y ∂ρ,y∉V := ae_iff.mpr (by simpa using hV)
    rw [←integral_zero]
    apply integral_congr_ae
    filter_upwards [hOff,hρ] with y hy hyS
    have hφ0 : φ y=0 := by
      by_contra hn
      exact hy (hSup ⟨subset_tsupport φ hn,hyS⟩)
    rw [hφ0,mul_zero]
  rw [h,hZero]
  simp

end YauGap.Sampling
