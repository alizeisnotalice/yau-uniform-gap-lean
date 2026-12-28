module
public import YauGap.Limit.ActualPoissonH1CurlTests

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "m" => sphericalSurfaceMeasure M

set_option maxHeartbeats 2500000 in
/-- The actual compensated weak curl for the genuine canonical regular
Hessian of Lipschitz profiles. The smooth product G_j = ξ_j F_j is
formed before passing to the limit: hence the original boundary
cancellation holds exactly at every approximating stage. -/
theorem actual_compensated_Lip_increment_weak_curl
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {F ξ:V→ℝ}{K L D:ℝ≥0}(hF:LipschitzOnWith K F (unitSphere n))
    (hξ:LipschitzOnWith L ξ (unitSphere n))
    (hG:LipschitzOnWith D (fun x=>ξ x*F x) (unitSphere n))
    {X Y:V→V}(hX:ContDiff ℝ ∞ X)(hY:ContDiff ℝ ∞ Y)(e:V):
    let Bf:=actualLipschitzGraph hM hc F hF
    let Bg:=actualLipschitzGraph hM hc _ hG
    let pg:=actualPoissonH1PN hM Bg
    let pf:=actualPoissonH1PN hM Bf
    let Tg:=actualPoissonH1TN hM hc hn Bg
    let Tf:=actualPoissonH1TN hM hc hn Bf
    let Jg:=actualPoissonH1JN hM Bg
    let Jf:=actualPoissonH1JN hM Bf
    let A:=incrementWedgeTest (fun y:V=>⟪y,e⟫_ℝ) X Y
    let C:=incrementExteriorTestDiv X Y
    let B:=incrementWedgeTestLip ξ X Y
    let Q:=incrementSurfaceWedgeTest M c e X Y;
    (∫x:S,⟪pg x,A x⟫_ℝ∂ρ)+(∫x:S,⟪pf x,-ξ x • A x⟫_ℝ∂ρ)+
      (∫x:S,⟪actualTensorColumnCLM e (Tg x),C x⟫_ℝ∂ρ)+
      (∫x:S,⟪actualTensorColumnCLM e (Tf x),-ξ x • C x-B x⟫_ℝ∂ρ)=
      (∫x:S,⟪Jg x,Q x⟫_ℝ∂m)+(∫x:S,⟪Jf x,-ξ x • Q x⟫_ℝ∂m):=by
  letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  obtain ⟨P⟩:=actualProduct_scalar_data_sphere hM hc F hF
  obtain ⟨R⟩:=actualProduct_scalar_data_sphere hM hc ξ hξ
  let Bf:=actualLipschitzGraph hM hc F hF
  let Bg:=actualLipschitzGraph hM hc _ hG
  let pg:=actualPoissonH1PN hM Bg
  let pf:=actualPoissonH1PN hM Bf
  let Tg:=actualPoissonH1TN hM hc hn Bg
  let Tf:=actualPoissonH1TN hM hc hn Bf
  let Jg:=actualPoissonH1JN hM Bg
  let Jf:=actualPoissonH1JN hM Bf
  let ff (j:ℕ):V→ℝ:=P.u j
  let xx (j:ℕ):V→ℝ:=R.u j
  let gg (j:ℕ)(q:V):ℝ:=xx j q*ff j q
  have hff (j:ℕ):ContDiff ℝ ∞ (ff j):=P.smooth j
  have hxx (j:ℕ):ContDiff ℝ ∞ (xx j):=R.smooth j
  have hgg (j:ℕ):ContDiff ℝ ∞ (gg j):=(hxx j).mul (hff j)
  obtain ⟨hFV,hFJ⟩:=actualLipschitzGraph_approx hM hc hF P
  obtain ⟨hGV,hGJ⟩:=actualLipschitzGraph_product_approx hM hc hF hξ hG P R
  obtain ⟨hTf,hpf,hJf⟩:=actualPoissonH1_fields_tendsto hM hc hn Bf hff hFV hFJ
  obtain ⟨hTg,hpg,hJg⟩:=actualPoissonH1_fields_tendsto hM hc hn Bg hgg hGV hGJ
  let Tf' (j:ℕ):=actualCanonicalTensorN hM hc hn (ff j) (hff j)
  let Tg' (j:ℕ):=actualCanonicalTensorN hM hc hn (gg j) (hgg j)
  let pf' (j:ℕ):=actualCanonicalPN hM (ff j) (hff j)
  let pg' (j:ℕ):=actualCanonicalPN hM (gg j) (hgg j)
  let Jf' (j:ℕ):=actualCanonicalJN hM (ff j) (hff j)
  let Jg' (j:ℕ):=actualCanonicalJN hM (gg j) (hgg j)
  let A (x:S):V:=incrementWedgeTest (fun y:V=>⟪y,e⟫_ℝ) X Y x
  let C (x:S):V:=incrementExteriorTestDiv X Y x
  let B (x:S):V:=incrementWedgeTestLip ξ X Y x
  let B' (j:ℕ)(x:S):V:=incrementWedgeTest (xx j) X Y x
  obtain ⟨N,hN,_,hTrace⟩:=exists_smooth_tangent_outwardSphereNormal hM hc
  let Q (x:S):V:=actualSurfaceWedgeExtension N e X Y x
  have hQC:Continuous Q:=actualSurfaceWedgeExtension_continuous hN hX hY e
  have hAC:Continuous A:=(increment_wedgeTest_continuousOn (contDiff_id.inner ℝ contDiff_const) hX hY).restrict
  have hCC:Continuous C:=(increment_testDiv_continuousOn hX hY).restrict
  have hBC (j:ℕ):Continuous (B' j):=(increment_wedgeTest_continuousOn (hxx j) hX hY).restrict
  have hξC(j:ℕ):Continuous (fun x:S=>-xx j x):=((hxx j).continuous.comp continuous_subtypeVal).neg
  obtain ⟨A0,hA0,hAb,hAL⟩:=actualProductScalarData_coefficient_test hM R hAC
  obtain ⟨C0,hC0,hCb,hCL⟩:=actualProductScalarData_coefficient_test hM R hCC
  obtain ⟨Q0,hQ0,hQb,hQL⟩:=actualProductScalarData_coefficient_test hM R hQC
  obtain ⟨B0,hB0,hBb,hBL⟩:=actualWedgeTestLip_approx hM R hX hY
  let iV:=ContinuousLinearMap.id ℝ V
  have h1:=actualL2_mapped_pair_tendsto iV (actual_normalized_test_memLp hAC) hpg
  have h2:=actualL2_bounded_variable_pair_tendsto iV hpf
    (fun j=>((hξC j).smul hAC).aestronglyMeasurable)
    (fun j=>ae_of_all _ (hAb j)) (ae_of_all _ hAL)
  have h3:=actualL2_mapped_pair_tendsto (actualTensorColumnCLM e) (actual_normalized_test_memLp hCC) hTg
  have h4:=actualL2_bounded_variable_pair_tendsto (actualTensorColumnCLM e) hTf
    (fun j=>(((hξC j).smul hCC).sub (hBC j)).aestronglyMeasurable)
    (C:=C0+B0) (fun j=>ae_of_all _ fun x=>(norm_sub_le _ _).trans (add_le_add (hCb j x) (hBb j x)))
    (by filter_upwards [hBL] with x hx; exact (hCL x).sub hx)
  have h5:=actualL2_mapped_pair_tendsto iV (actual_normalized_test_memLp (μ:=m) hQC) hJg
  have h6:=actualL2_bounded_variable_pair_tendsto iV hJf
    (fun j=>((hξC j).smul hQC).aestronglyMeasurable)
    (fun j=>ae_of_all _ (hQb j)) (ae_of_all _ hQL)
  have hTest (j:ℕ):
      (∫x:S,⟪iV (pg' j x),A x⟫_ℝ∂ρ)+(∫x:S,⟪iV (pf' j x),-xx j x • A x⟫_ℝ∂ρ)+
      (∫x:S,⟪actualTensorColumnCLM e (Tg' j x),C x⟫_ℝ∂ρ)+
      (∫x:S,⟪actualTensorColumnCLM e (Tf' j x),-xx j x • C x-B' j x⟫_ℝ∂ρ)=
      (∫x:S,⟪iV (Jg' j x),Q x⟫_ℝ∂m)+(∫x:S,⟪iV (Jf' j x),-xx j x • Q x⟫_ℝ∂m):=by
    have hgQ:(∫x:S,⟪iV (Jg' j x),Q x⟫_ℝ∂m)=
      ∫x:S,⟪physicalSurfaceGradient M (gg j) x,incrementSurfaceWedgeTest M c e X Y x⟫_ℝ∂m:=by
      apply integral_congr_ae
      filter_upwards [actualCanonicalJN_ae hM (gg j) (hgg j),
        actualSurfaceWedgeExtension_ae hM hTrace e X Y] with x hx hy
      change ⟪actualCanonicalJN hM (gg j) (hgg j) x,actualSurfaceWedgeExtension N e X Y x⟫_ℝ=_
      rw [hx,hy]
    have hfQ:(∫x:S,⟪iV (Jf' j x),-xx j x • Q x⟫_ℝ∂m)=
      ∫x:S,⟪physicalSurfaceGradient M (ff j) x,-xx j x • incrementSurfaceWedgeTest M c e X Y x⟫_ℝ∂m:=by
      apply integral_congr_ae
      filter_upwards [actualCanonicalJN_ae hM (ff j) (hff j),
        actualSurfaceWedgeExtension_ae hM hTrace e X Y] with x hx hy
      change ⟪actualCanonicalJN hM (ff j) (hff j) x,-xx j x • actualSurfaceWedgeExtension N e X Y x⟫_ℝ=_
      rw [hx,hy]
    rw [hgQ,hfQ]
    exact incrementExterior_canonical_normalized hM hc hn (hgg j) (hff j) (hxx j) (fun _ _=>rfl) hX hY e
  have hL:=((h1.add h2).add h3).add h4
  have hR:=h5.add h6
  have hEq:=tendsto_nhds_unique hL (hR.congr' (Eventually.of_forall fun j=>(hTest j).symm))
  have hgQ:(∫x:S,⟪iV (Jg x),Q x⟫_ℝ∂m)=
      ∫x:S,⟪Jg x,incrementSurfaceWedgeTest M c e X Y x⟫_ℝ∂m:=by
    apply integral_congr_ae
    filter_upwards [actualSurfaceWedgeExtension_ae hM hTrace e X Y] with x hx
    change ⟪Jg x,actualSurfaceWedgeExtension N e X Y x⟫_ℝ=_
    rw [hx]
  have hfQ:(∫x:S,⟪iV (Jf x),-ξ x • Q x⟫_ℝ∂m)=
      ∫x:S,⟪Jf x,-ξ x • incrementSurfaceWedgeTest M c e X Y x⟫_ℝ∂m:=by
    apply integral_congr_ae
    filter_upwards [actualSurfaceWedgeExtension_ae hM hTrace e X Y] with x hx
    change ⟪Jf x,-ξ x • actualSurfaceWedgeExtension N e X Y x⟫_ℝ=_
    rw [hx]
  change (∫x:S,⟪iV (pg x),A x⟫_ℝ∂ρ)+(∫x:S,⟪iV (pf x),-ξ x • A x⟫_ℝ∂ρ)+
      (∫x:S,⟪actualTensorColumnCLM e (Tg x),C x⟫_ℝ∂ρ)+
      (∫x:S,⟪actualTensorColumnCLM e (Tf x),-ξ x • C x-B x⟫_ℝ∂ρ)=
      (∫x:S,⟪iV (Jg x),Q x⟫_ℝ∂m)+(∫x:S,⟪iV (Jf x),-ξ x • Q x⟫_ℝ∂m) at hEq
  rwa [hgQ,hfQ] at hEq

end YauGap.Limit
