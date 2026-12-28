module
public import YauGap.Limit.ActualIncrementH1Component
public import YauGap.Limit.ActualPoissonH1Increment

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Rotation YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
namespace YauGap.Limit
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
set_option maxHeartbeats 2000000

/-- Complete exact scalar component elimination of the inverse Laplace test:
all first-order charges are the actual canonical div/curl measures. The
constants d are the true physical compensations, not assumed zero. -/
theorem actual_increment_H1_component_formula {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)(hn:0<n)
    {F ξ:V→ℝ}{K L D0:ℝ≥0}(hF:LipschitzOnWith K F (unitSphere n))
    (hξ:LipschitzOnWith L ξ (unitSphere n))
    (hG:LipschitzOnWith D0 (fun q=>ξ q*F q) (unitSphere n))(e v:V){b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    let Bf:=actualLipschitzGraph hM hc F hF
    let Bg:=actualLipschitzGraph hM hc _ hG
    let m:=sphericalSurfaceMeasure M
    let pg:=actualPoissonH1PN hM Bg
    let pf:=actualPoissonH1PN hM Bf
    let Tg:=actualPoissonH1TN hM hc hn Bg
    let Tf:=actualPoissonH1TN hM hc hn Bf
    let U(x:S):CovariantTensor n:=Tg x-ξ x • Tf x
    let H(x:S):V:=actualTensorColumnCLM e (U x)
    let A:=incrementWedgeTest (fun y:V=>⟪y,e⟫_ℝ) (fun _=>v) (gradient b)
    let B:=incrementWedgeTestLip ξ (fun _=>v) (gradient b)
    let φ:=incrementScalarDivTest b v
    let Q:=incrementSurfaceWedgeTest M c e (fun _=>v) (gradient b)
    let D(x:S):V:=actualPoissonH1JN hM Bg x-ξ x • actualPoissonH1JN hM Bf x
    (∫x:S,(-roundLaplacian b x)*⟪H x,v⟫_ℝ∂ρ)=
      (∫x:S,⟪pg x,A x⟫_ℝ∂ρ)+(∫x:S,⟪pf x,-ξ x • A x⟫_ℝ∂ρ)-
      (∫x:S,⟪actualTensorColumnCLM e (Tf x),B x⟫_ℝ∂ρ)-
      (∫x:S,⟪actualPoissonH1JN hM Bg x,Q x⟫_ℝ∂m)-
      (∫x:S,⟪actualPoissonH1JN hM Bf x,-ξ x • Q x⟫_ℝ∂m)+
      (∫x:S,φ x*((n:ℝ)*⟪pg x-ξ x • pf x,e⟫_ℝ-
        ⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)-
        ⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ)∂ρ)-
      (∫x:S,φ x*⟪D x,e⟫_ℝ∂m)-
      ((n:ℝ)-1)*(∫x:S,b x*⟪H x,v⟫_ℝ∂ρ):=by
  dsimp only
  let Bf:=actualLipschitzGraph hM hc F hF
  let Bg:=actualLipschitzGraph hM hc _ hG
  let m:=sphericalSurfaceMeasure M
  let pg:=actualPoissonH1PN hM Bg
  let pf:=actualPoissonH1PN hM Bf
  let Tg:=actualPoissonH1TN hM hc hn Bg
  let Tf:=actualPoissonH1TN hM hc hn Bf
  let U(x:S):CovariantTensor n:=Tg x-ξ x • Tf x
  let H(x:S):V:=actualTensorColumnCLM e (U x)
  let A:=incrementWedgeTest (fun y:V=>⟪y,e⟫_ℝ) (fun _=>v) (gradient b)
  let B:=incrementWedgeTestLip ξ (fun _=>v) (gradient b)
  let C:=incrementExteriorTestDiv (fun _=>v) (gradient b)
  let φ:=incrementScalarDivTest b v
  let Q:=incrementSurfaceWedgeTest M c e (fun _=>v) (gradient b)
  let D(x:S):V:=actualPoissonH1JN hM Bg x-ξ x • actualPoissonH1JN hM Bf x
  have hbG:=smooth_gradient_contDiff hb
  have hC:Continuous (fun x:S=>C x):=continuousOn_univ.mp
    ((increment_testDiv_continuousOn (contDiff_const (c:=v)) hbG).comp continuous_subtypeVal.continuousOn (fun x _=>x.property))
  have hB:MemLp (fun x:S=>B x) 2 ρ:=by
    obtain ⟨P⟩:=actualProduct_scalar_data_sphere hM hc ξ hξ
    obtain ⟨C,hC,hBound,hLimit⟩:=actualWedgeTestLip_approx hM P (contDiff_const (c:=v)) hbG
    have hm(j:ℕ):Continuous (fun x:S=>incrementWedgeTest (P.u j) (fun _=>v) (gradient b) x):=
      (increment_wedgeTest_continuousOn (P.smooth j) (contDiff_const (c:=v)) hbG).restrict
    have hMeas:=aestronglyMeasurable_of_tendsto_ae atTop (fun j=>(hm j).aestronglyMeasurable) hLimit
    have hBd:∀ᵐ x:S ∂ρ,‖B x‖≤C:=by
      filter_upwards [hLimit] with x hx
      exact le_of_tendsto hx.norm (Eventually.of_forall fun j=>hBound j x)
    exact MemLp.of_bound hMeas _ hBd
  have hξC:Continuous (fun x:S=>ξ x):=hξ.continuousOn.comp_continuous continuous_subtypeVal (fun x=>mem_sphere_zero_iff_norm.mp x.property)
  have hGC:Integrable (fun x:S=>⟪actualTensorColumnCLM e (Tg x),C x⟫_ℝ) ρ:=
    actualL2_mapped_pair_integrable (actualTensorColumnCLM e) Tg (actual_normalized_test_memLp hC)
  have hFC:Integrable (fun x:S=>⟪actualTensorColumnCLM e (Tf x),-ξ x • C x⟫_ℝ) ρ:=
    actualL2_mapped_pair_integrable (actualTensorColumnCLM e) Tf (actual_normalized_test_memLp (hξC.neg.smul hC))
  have hFB:Integrable (fun x:S=>⟪actualTensorColumnCLM e (Tf x),B x⟫_ℝ) ρ:=
    actualL2_mapped_pair_integrable (actualTensorColumnCLM e) Tf hB
  have hCol:(∫x:S,⟪H x,C x⟫_ℝ∂ρ)=(∫x:S,⟪actualTensorColumnCLM e (Tg x),C x⟫_ℝ∂ρ)+
      (∫x:S,⟪actualTensorColumnCLM e (Tf x),-ξ x • C x⟫_ℝ∂ρ):=by
    rw [←integral_add hGC hFC]
    apply integral_congr_ae (ae_of_all _ fun x=>?_)
    change ⟪actualTensorColumnCLM e (Tg x-ξ x • Tf x),C x⟫_ℝ=_
    rw [map_sub,map_smul,inner_sub_left,real_inner_smul_left,real_inner_smul_right]
    ring
  have hColF:(∫x:S,⟪actualTensorColumnCLM e (Tf x),-ξ x • C x-B x⟫_ℝ∂ρ)=
      (∫x:S,⟪actualTensorColumnCLM e (Tf x),-ξ x • C x⟫_ℝ∂ρ)-
      (∫x:S,⟪actualTensorColumnCLM e (Tf x),B x⟫_ℝ∂ρ):=by
    rw [←integral_sub hFC hFB]
    apply integral_congr_ae (ae_of_all _ fun x=>inner_sub_right _ _ _)
  have hEx:=actual_compensated_Lip_increment_weak_curl hM hc hn hF hξ hG
    (contDiff_const (c:=v)) hbG e
  change (∫x:S,⟪pg x,A x⟫_ℝ∂ρ)+(∫x:S,⟪pf x,-ξ x • A x⟫_ℝ∂ρ)+
      (∫x:S,⟪actualTensorColumnCLM e (Tg x),C x⟫_ℝ∂ρ)+
      (∫x:S,⟪actualTensorColumnCLM e (Tf x),-ξ x • C x-B x⟫_ℝ∂ρ)=
      (∫x:S,⟪actualPoissonH1JN hM Bg x,Q x⟫_ℝ∂m)+
      (∫x:S,⟪actualPoissonH1JN hM Bf x,-ξ x • Q x⟫_ℝ∂m) at hEx
  rw [hColF] at hEx
  have hDiv:=actual_compensated_H1_increment_weak_divergence hM hc hn Bf Bg hξ (increment_scalarDivTest_smooth hb v) e
  change -(∫x:S,⟪H x,roundGradient φ x⟫_ℝ∂ρ)=
      (∫x:S,φ x*((n:ℝ)*⟪pg x-ξ x • pf x,e⟫_ℝ-
        ⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)-
        ⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ)∂ρ)-
      (∫x:S,φ x*⟪D x,e⟫_ℝ∂m) at hDiv
  have hId:=actual_increment_H1_scalar_component hM hc hn Bg Bf hξ e v hb
  change (∫x:S,(-roundLaplacian b x)*⟪H x,v⟫_ℝ∂ρ)=
      -(∫x:S,⟪H x,C x⟫_ℝ∂ρ)-(∫x:S,⟪H x,roundGradient φ x⟫_ℝ∂ρ)-
      ((n:ℝ)-1)*(∫x:S,b x*⟪H x,v⟫_ℝ∂ρ) at hId
  rw [hCol] at hId
  change _=(∫x:S,⟪pg x,A x⟫_ℝ∂ρ)+(∫x:S,⟪pf x,-ξ x • A x⟫_ℝ∂ρ)-
      (∫x:S,⟪actualTensorColumnCLM e (Tf x),B x⟫_ℝ∂ρ)-
      (∫x:S,⟪actualPoissonH1JN hM Bg x,Q x⟫_ℝ∂m)-
      (∫x:S,⟪actualPoissonH1JN hM Bf x,-ξ x • Q x⟫_ℝ∂m)+
      (∫x:S,φ x*((n:ℝ)*⟪pg x-ξ x • pf x,e⟫_ℝ-
        ⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)-
        ⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ)∂ρ)-
      (∫x:S,φ x*⟪D x,e⟫_ℝ∂m)-((n:ℝ)-1)*(∫x:S,b x*⟪H x,v⟫_ℝ∂ρ)
  linarith only [hId,hDiv,hEx]

end YauGap.Limit
