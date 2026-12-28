module
public import YauGap.Sampling.LocalCapMajorantSource

@[expose] public section
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic
open Metric Set Filter MeasureTheory
open scoped ENNReal

variable {n : ℕ}

/-- Actual conjunction of the two positive mixed Harnack budgets, from
the proven cap convolution and the true normalized inner measures.
The majorant comparison holds on the entire inner cap. -/
theorem localCapMixedHarnack_of_majorant (n : ℕ) (hn : 2≤n) (l L : ℝ) (hl : 0<l) (hL : 0<L) :
    ∃ C : ℝ,1≤C∧
      ∀ {R : ℝ},0<R→R≤1/8→(p : sphere (0:E (n+2)) 1)→
      ∀ [Nontrivial (localCapTangent (n:=n) p)]
      (μ : Measure (E (n+2))) [IsFiniteMeasure μ] (hAtom : ∀ z,μ {z}=0)
      (u w : E (n+2)→ℝ≥0∞) (hu : Measurable u) (hw : Measurable w)
      (hCmp : ∀ z∈localSphereCapSet p.val (R/4),
        (1/2:ℝ≥0∞)*localCapMajorant n R p μ u w z≤ENNReal.ofReal L*u z ∧
        u z≤(ENNReal.ofReal l)⁻¹*localCapMajorant n R p μ u w z),
      ∀ z∈localSphereCapSet p.val (R/4),
      ENNReal.ofReal ((R^(n+1))⁻¹)*(∫⁻ y in localSphereCapSet p.val (R/4),u y ∂sphereVolume n)+
        ENNReal.ofReal ((R^(n-1))⁻¹)*(∫⁻ y in localSphereCapSet p.val (R/4),w y ∂μ)≤
          ENNReal.ofReal C*u z := by
  obtain ⟨D,hD,hMean⟩:=localCapMajorant_mean n hn
  let A:=capInnerRowNearConstant n
  have hA : 0<A:=capInnerRowNearConstant_pos n hn
  let C:=1+(l⁻¹*D+A⁻¹)*(2*L)
  have hC : 1≤C:=by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨C,hC,?_⟩
  intro R hR hR1 p _ μ _ hAtom u w hu hw hCmp z hz
  let U:=localCapMajorant n R p μ u w
  let E₀:=localSphereCapSet p.val (R/4)
  let ν:=sphereVolume n
  let η:=ν.restrict E₀
  let : IsFiniteMeasure ν:=finite_sphereVolume n
  let a:=ENNReal.ofReal (l⁻¹*D)
  let b:=ENNReal.ofReal A⁻¹
  have hμ₀ : ∀ᵐ y ∂η,y∈E₀:=ae_restrict_mem (measurableSet_localSphereCapSet p.val (R/4))
  have hUm : Measurable U := by
    unfold U localCapMajorant
    let : IsFiniteMeasure (localSphereCapBoundaryMeasure n R p):=localSphereCapBoundaryMeasure_finite n R p
    exact localPositiveHarnackMajorant_measurable _ _ _ _ _
      (measurable_localSphereCapKernel n hn R p.val) (measurable_localSphereCapPoissonKernel n hn R p.val) _ u w hu hw
  have hUpperU : U z≤ENNReal.ofReal (2*L)*u z := by
    have h := mul_le_mul_right (hCmp z hz).1 (2:ℝ≥0∞)
    rw [←mul_assoc,show (2:ℝ≥0∞)*(1/2)=1 by rw [one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num)],one_mul] at h
    rw [ENNReal.ofReal_mul (by norm_num : 0≤(2:ℝ)),ENNReal.ofReal_ofNat, mul_assoc]
    exact h
  have hMeanU := hMean hR hR1 p μ hAtom u w hu hw z hz
  have hI : (∫⁻ y,u y ∂η)≤(ENNReal.ofReal l)⁻¹*ENNReal.ofReal (D*R^(n+1))*U z := by
    calc
      _≤∫⁻ y,(ENNReal.ofReal l)⁻¹*U y ∂η := lintegral_mono_ae (hμ₀.mono fun y hy=>(hCmp y hy).2)
      _=(ENNReal.ofReal l)⁻¹*(∫⁻ y,U y ∂η) := lintegral_const_mul _ hUm
      _≤(ENNReal.ofReal l)⁻¹*(ENNReal.ofReal (D*R^(n+1))*U z):=mul_le_mul_right hMeanU _
      _=_:=by ac_rfl
  have hVol : ENNReal.ofReal ((R^(n+1))⁻¹)*(∫⁻ y,u y ∂η)≤a*U z := by
    have h:=mul_le_mul_right hI (ENNReal.ofReal ((R^(n+1))⁻¹))
    refine h.trans_eq ?_
    rw [←ENNReal.ofReal_inv_of_pos hl,←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul (inv_nonneg.mpr (pow_pos hR _).le),
      ←ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (pow_pos hR _).le) (inv_nonneg.mpr hl.le))]
    congr 2
    field_simp [(pow_pos hR (n+1)).ne'] <;> ring
  have hSrc : ENNReal.ofReal ((R^(n-1))⁻¹)*(∫⁻ y in E₀,w y ∂μ)≤b*U z := by
    simpa only [b,ENNReal.ofReal_inv_of_pos hA] using localCapMajorant_source_normalized n hn μ hAtom hR (by linarith) p u w hw z hz
  calc
    _≤a*U z+b*U z := add_le_add hVol hSrc
    _=(a+b)*U z:=by rw [add_mul]
    _≤(a+b)*(ENNReal.ofReal (2*L)*u z):=mul_le_mul_right hUpperU _
    _=ENNReal.ofReal ((l⁻¹*D+A⁻¹)*(2*L))*u z := by
      dsimp [a,b]
      rw [←ENNReal.ofReal_add (mul_nonneg (inv_nonneg.mpr hl.le) hD.le) (inv_nonneg.mpr hA.le),
        ←mul_assoc,←ENNReal.ofReal_mul (add_nonneg (mul_nonneg (inv_nonneg.mpr hl.le) hD.le) (inv_nonneg.mpr hA.le))]
    _≤_ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by dsimp [C];linarith)) _

end YauGap.Sampling
