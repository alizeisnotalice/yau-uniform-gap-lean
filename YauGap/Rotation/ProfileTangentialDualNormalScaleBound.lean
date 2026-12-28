module
public import YauGap.Rotation.ProfileTangentialDualNormalPhysical

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal Topology InnerProductSpace Classical
namespace YauGap.Rotation
open Geometry Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

set_option maxHeartbeats 1500000
/-- Physical area normalization cancels exactly: the weighted angular
supremum is converted by the square of the area factor, and the row
by its first power. The normal list bound is C κ_phys t B_phys. -/
theorem profileNormalList_physical_bound (hn:2≤n):
    ∃ δ D:ℝ,0<δ∧0<D∧∀ {M O:Set V}(hM:Hypersurface M)
    {c:YauGap.Separation.Round n→Bool}(hc:YauGap.Separation.GlobalSides (YauGap.Separation.wall M) c)
    (a:S)(w:V),‖w‖=1→⟪(a:V),w⟫_ℝ=0→
    ∀ {μ:Measure (orthogonalStabilizer (0:V))}[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {ν:Measure (orthogonalStabilizer (a:V))}[IsHaarMeasure ν][IsProbabilityMeasure ν]
    (A:V→ℝ),Measurable A→(∀x,0≤A x∧A x≤1)→MeasurableSet O→(∀x∈O,A x=1)→
    ∀ {t κ weight C L d:ℝ},0<t→t<δ→t≤Real.pi/2→0≤κ→0<weight→0≤C→0≤L→0<d→
    (∀s,0<s→s≤t→MeasurableSet (shortRotationBall V s))→
    ∀ (k:ℝ→ℝ),
    IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t)→
    (∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤C*edgeWeight n (l/t)/l^n)→
    (∀y s,0<s→s≤t→angularScaleWeightedMeasure (sphericalSurfaceMeasure M) (fun x:S=>A x.val) (ball y s)≤
      ENNReal.ofReal ((κ/(d*(roundVolume n).real univ))*s^n))→
    ∀ B:ℝ≥0∞,(∀s,0<s→s≤t→(ENNReal.ofReal d*(roundVolume n univ))^2*
      ENNReal.ofReal (angularScaleSharpIntegral μ ν w s (sphericalSurfaceMeasure M) (fun x:S=>A x.val)
      (physicalSurfaceNormal M c))≤B)→
    ∀{ι:Type}(J:Finset ι)(G:ι→V→ℝ),
    (∀m x,x∈M→A x≠1→G m x=0)→
    (∀x∈M,(∑m∈J,(G m x)^2)≤L^2)→
    (∫⁻ y,ENNReal.ofReal (∑m∈J,‖d•profileNormalPhysical M c weight t k (G m) y‖^2)
      ∂(ENNReal.ofReal d•surfaceMeasure M).restrict O)≤
      ENNReal.ofReal (D*L^2*C^2*κ*t)*B:=by
  obtain ⟨δ,D,hδ,hD,hP⟩:=profileNormalList_weighted_bound (n:=n) hn
  refine ⟨δ,D,hδ,hD,?_⟩
  intro M O hM c hc a w hw haw μ _ _ ν _ _ A hA hAb hO hAO t κ weight C L d ht htδ htπ hκ hwgt hC hL hd hBall k hI hDer hGrowth B hB ι J G hAG hList
  let W:=roundVolume n univ
  let F:=ENNReal.ofReal d*W
  have hW:W≠0:=by
    intro h
    have H:=roundVolume_mass_pos n
    change 0<W.toReal at H
    rw [h,ENNReal.toReal_zero] at H
    exact lt_irrefl _ H
  have hWfin:W≠⊤:=measure_ne_top _ _
  have hWpos:0<W.toReal:=roundVolume_mass_pos n
  have hF:0<F:=ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hd).ne' hW
  have hFfin:F≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWfin
  have hFreal:F=ENNReal.ofReal (d*W.toReal):=by dsimp[F];rw [ENNReal.ofReal_mul hd.le,ENNReal.ofReal_toReal hWfin]
  have hF2:F^2≠0:=pow_ne_zero _ hF.ne'
  have hFF:F^2≠⊤:=by rw [pow_two];exact ENNReal.mul_ne_top hFfin hFfin
  have hB₀ s (hs:0<s)(hst:s≤t):ENNReal.ofReal (angularScaleSharpIntegral μ ν w s (sphericalSurfaceMeasure M) (fun x:S=>A x.val)
      (physicalSurfaceNormal M c))≤(F^2)⁻¹*B:=by
    have hh:=mul_le_mul' (le_rfl : (F^2)⁻¹≤(F^2)⁻¹) (hB s hs hst)
    rw [←mul_assoc,ENNReal.inv_mul_cancel hF2 hFF,one_mul] at hh
    exact hh
  let η:=angularScaleWeightedMeasure (sphericalSurfaceMeasure M) (fun x:S=>A x.val)
  have hSupp:∀ᵐ y:S∂η,(y:V)∈M:=ae_mono
    (angularScaleWeightedMeasure_le (sphericalSurfaceMeasure M) (fun x:S=>A x.val) (fun x=>(hAb x.val).2)) (sphericalSurfaceMeasure_ae hM)
  have hList':∀ᵐ x∂η,(∑m∈J,(G m x.val)^2)≤L^2:=hSupp.mono fun x hx=>hList x.val hx
  have hκ₀:0≤κ/(d*W.toReal):=by positivity
  have hh:=hP hM hc a w hw haw (μ:=μ) (ν:=ν) (fun x:S=>A x.val) (hA.comp measurable_subtypeVal)
    (fun x=>hAb x.val) ht htδ htπ hκ₀ hwgt hC hL hBall k hI hDer hGrowth ((F^2)⁻¹*B) hB₀ J
      (fun (m:ι) (x:S)=>G m x.val) hList'
  have hScale:=profileNormalList_physical_scale hM c weight t d k hd.le A hA (fun x=>(hAb x).1) hO hAO J G hAG
  refine hScale.trans ((mul_le_mul' (le_rfl : F^3≤F^3) hh).trans_eq ?_)
  have hCeq:F*ENNReal.ofReal (D*L^2*C^2*(κ/(d*W.toReal))*t)=ENNReal.ofReal (D*L^2*C^2*κ*t):=by
    rw [hFreal,←ENNReal.ofReal_mul (mul_nonneg hd.le hWpos.le)]
    congr 1
    field_simp [hd.ne',hWpos.ne'] <;> ring
  calc
    _=F*ENNReal.ofReal (D*L^2*C^2*(κ/(d*W.toReal))*t)*(F^2*(F^2)⁻¹)*B:=by
      rw [show F^3=F*F^2 by rw [pow_succ']]
      ac_rfl
    _=_:=by rw [hCeq,ENNReal.mul_inv_cancel hF2 hFF,mul_one]
end YauGap.Rotation
