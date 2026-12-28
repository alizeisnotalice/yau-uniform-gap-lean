module
public import YauGap.Rotation.ProfileTangentialDualNormalBound

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace Classical
namespace YauGap.Rotation
open Geometry Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

def profileNormalPhysical (M:Set V)(c:YauGap.Separation.Round n→Bool)
    (weight t:ℝ)(k:ℝ→ℝ)(G:V→ℝ)(y:V):V:=
  ∫ x,G x•surfaceKernelNormalLimit M c weight t k y x∂surfaceMeasure M

/-- The enlarged cutoff A is exactly one on the profile source.
Consequently its weighted normalized integral equals the original
physical signed normal term, with the explicit sphere-volume factor. -/
theorem profileNormalWeighted_eq_physical {M:Set V}(hM:Hypersurface M)
    (c:YauGap.Separation.Round n→Bool)(weight t:ℝ)(k:ℝ→ℝ)
    (A G:V→ℝ)(hA:Measurable A)(hA0:∀x,0≤A x)
    (hAG:∀x∈M,A x≠1→G x=0)(y:S):
    (∫ x:S,G x.val•surfaceKernelNormalLimit M c weight t k y.val x.val
      ∂angularScaleWeightedMeasure (sphericalSurfaceMeasure M) (fun x:S=>A x.val))=
      ((roundVolume n).real univ)⁻¹•profileNormalPhysical M c weight t k G y.val:=by
  unfold angularScaleWeightedMeasure
  let m:=sphericalSurfaceMeasure M
  let g:S→V:=fun x=>G x.val•surfaceKernelNormalLimit M c weight t k y.val x.val
  have hb:Measurable (fun x:S=>ENNReal.ofReal (A x.val)):=(hA.comp measurable_subtypeVal).ennreal_ofReal
  change (∫ x:S,g x∂m.withDensity (fun x:S=>ENNReal.ofReal (A x.val)))=_
  rw [integral_withDensity_eq_integral_toReal_smul (μ:=m) hb (ae_of_all _ fun _=>ENNReal.ofReal_lt_top) g]
  have he:(∫x:S,(ENNReal.ofReal (A x.val)).toReal•g x∂m)=∫x:S,g x∂m:=by
    apply integral_congr_ae
    filter_upwards [sphericalSurfaceMeasure_ae hM] with x hx
    rw [ENNReal.toReal_ofReal (hA0 _)]
    by_cases h:A x.val=1
    · rw [h,one_smul]
    · simp [g,hAG x.val hx h]
  rw [he]
  let g₀(x:V):V:=G x•surfaceKernelNormalLimit M c weight t k y.val x
  change (∫ x:S,g₀ x.val∂m)=_
  have h:=(MeasurableEmbedding.subtypeVal (isClosed_sphere.measurableSet : MeasurableSet (sphere (0:V) 1))).integral_map
    (μ:=m) g₀
  rw [sphericalSurfaceMeasure_map hM,integral_smul_measure,ENNReal.toReal_inv] at h
  exact h.symm

theorem profileNormalList_physical_scale {M O:Set V}(hM:Hypersurface M)
    (c:YauGap.Separation.Round n→Bool)(weight t d:ℝ)(k:ℝ→ℝ)(hd:0≤d)
    (A:V→ℝ)(hA:Measurable A)(hA0:∀x,0≤A x)(hO:MeasurableSet O)(hAO:∀x∈O,A x=1)
    {ι:Type}(J:Finset ι)(G:ι→V→ℝ)(hAG:∀m x,x∈M→A x≠1→G m x=0):
    let η:=angularScaleWeightedMeasure (sphericalSurfaceMeasure M) (fun x:S=>A x.val)
    (∫⁻ y,ENNReal.ofReal (∑m∈J,‖d•profileNormalPhysical M c weight t k (G m) y‖^2)
      ∂(ENNReal.ofReal d•surfaceMeasure M).restrict O)≤
      (ENNReal.ofReal d*(roundVolume n univ))^3*
        (∫⁻ y,ENNReal.ofReal (∑m∈J,‖∫x:S,G m x.val•surfaceKernelNormalLimit M c weight t k y.val x.val∂η‖^2)∂η):=by
  dsimp only
  let η:=angularScaleWeightedMeasure (sphericalSurfaceMeasure M) (fun x:S=>A x.val)
  let W:=roundVolume n univ
  have hW:W≠0:=by
    intro h
    have H:=roundVolume_mass_pos n
    change 0<W.toReal at H
    rw [h,ENNReal.toReal_zero] at H
    exact lt_irrefl _ H
  have hWfin:W≠⊤:=measure_ne_top _ _
  have hWpos:0<W.toReal:=roundVolume_mass_pos n
  let M₀:=surfaceMeasure M
  have hRes:M₀.restrict O≤M₀.withDensity (fun x=>ENNReal.ofReal (A x)):=by
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.restrict_apply hs,withDensity_apply _ hs]
    calc
      _=∫⁻ x,(s∩O).indicator (fun _=>1) x∂M₀:=by
        rw [lintegral_indicator (hs.inter hO),lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
      _≤∫⁻ x,s.indicator (fun x=>ENNReal.ofReal (A x)) x∂M₀:=by
        apply lintegral_mono
        intro x
        by_cases hx:x∈s∩O
        · rw [indicator_of_mem hx,indicator_of_mem hx.1,hAO x hx.2,ENNReal.ofReal_one]
        · rw [indicator_of_notMem hx];exact zero_le
      _=_:=by rw [lintegral_indicator hs]
  let N(y:V):ℝ≥0∞:=ENNReal.ofReal (∑m∈J,‖d•profileNormalPhysical M c weight t k (G m) y‖^2)
  have hNorm(y:S)(m:ι):d•profileNormalPhysical M c weight t k (G m) y.val=
      (d*W.toReal)•(∫x:S,G m x.val•surfaceKernelNormalLimit M c weight t k y.val x.val∂η):=by
    rw [profileNormalWeighted_eq_physical hM c weight t k A (G m) hA hA0 (hAG m) y,smul_smul]
    change _=(d*W.toReal*W.toReal⁻¹)•_
    rw [mul_assoc,mul_inv_cancel₀ hWpos.ne',mul_one]
  have he(y:S):N y.val=(ENNReal.ofReal d*W)^2*
      ENNReal.ofReal (∑m∈J,‖∫x:S,G m x.val•surfaceKernelNormalLimit M c weight t k y.val x.val∂η‖^2):=by
    dsimp[N]
    simp_rw [hNorm,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hd hWpos.le),mul_pow]
    rw [←Finset.mul_sum,ENNReal.ofReal_mul (mul_nonneg (sq_nonneg d) (sq_nonneg W.toReal)),ENNReal.ofReal_mul (sq_nonneg d),ENNReal.ofReal_pow hd,ENNReal.ofReal_pow hWpos.le,ENNReal.ofReal_toReal hWfin]
  calc
    _=ENNReal.ofReal d*(∫⁻ y,N y∂M₀.restrict O):=by
      rw [Measure.restrict_smul,lintegral_smul_measure,smul_eq_mul]
    _≤ENNReal.ofReal d*(∫⁻ y,N y∂M₀.withDensity (fun x=>ENNReal.ofReal (A x))):=mul_le_mul' le_rfl (lintegral_mono' hRes le_rfl)
    _=ENNReal.ofReal d*W*(∫⁻ y:S,N y.val∂η):=by
      rw [angularScale_weighted_surface_lintegral hM A hA N]
      change _=ENNReal.ofReal d*W*(W⁻¹*(∫⁻ y,N y∂M₀.withDensity (fun x=>ENNReal.ofReal (A x))))
      rw [mul_assoc,←mul_assoc W,ENNReal.mul_inv_cancel hW hWfin,one_mul]
    _=_:=by
      simp_rw [he]
      let f(y:S):ℝ≥0∞:=ENNReal.ofReal (∑m∈J,‖∫x:S,G m x.val•surfaceKernelNormalLimit M c weight t k y.val x.val∂η‖^2)
      change ENNReal.ofReal d*W*(∫⁻ y,(ENNReal.ofReal d*W)^2*f y∂η)=(ENNReal.ofReal d*W)^3*(∫⁻ y,f y∂η)
      have hFin:(ENNReal.ofReal d*W)^2≠⊤:=by rw [pow_two]; exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWfin) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWfin)
      rw [lintegral_const_mul' _ _ hFin,←mul_assoc,←pow_succ']
end YauGap.Rotation
