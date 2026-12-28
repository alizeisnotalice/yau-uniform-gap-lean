module
public import YauGap.Rotation.IncrementFirstOrderPairs

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "T" => CovariantTensor n
local notation "ρ" => sphericalProbability V
set_option maxHeartbeats 1600000

theorem increment_pair_sub {X E:Type*}[MeasurableSpace X][NormedAddCommGroup E][InnerProductSpace ℝ E]
    [CompleteSpace E]{μ:Measure X}{f g q:X→E}(hf:MemLp f 2 μ)(hg:MemLp g 2 μ)(hq:MemLp q 2 μ):
    (∫x,⟪f x-g x,q x⟫_ℝ∂μ)=(∫x,⟪f x,q x⟫_ℝ∂μ)-(∫x,⟪g x,q x⟫_ℝ∂μ):=by
  simp_rw [inner_sub_left]
  exact integral_sub (increment_memLp_inner_integrable hf hq) (increment_memLp_inner_integrable hg hq)

theorem increment_surface_wedge_memLp {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)(e v:V)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    MemLp (fun x:S=>incrementSurfaceWedgeTest M c e (fun _=>v) (gradient b) x) 2 (sphericalSurfaceMeasure M):=by
  letI:IsFiniteMeasure (sphericalSurfaceMeasure M):=sphericalSurfaceMeasure_finite hM
  obtain ⟨N,hN,_,hTrace⟩:=exists_smooth_tangent_outwardSphereNormal hM hc
  have hC:=actualSurfaceWedgeExtension_continuous hN (contDiff_const (c:=v)) (smooth_gradient_contDiff hb) e
  exact (actual_normalized_test_memLp hC).ae_eq (actualSurfaceWedgeExtension_ae hM hTrace e (fun _=>v) (gradient b))

/-- Combine the volume and boundary linear measures in the exact actual
H¹ scalar component formula. All integrability is proved on their true
different measures, not on a surrogate source. -/
theorem increment_actual_component_grouped_formula {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)(hn:0<n)
    {F ξ:V→ℝ}{K L D0:ℝ≥0}(hF:LipschitzOnWith K F (unitSphere n))
    (hξ:LipschitzOnWith L ξ (unitSphere n))
    (hG:LipschitzOnWith D0 (fun q=>ξ q*F q) (unitSphere n))(e v:V)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    let Bf:=actualLipschitzGraph hM hc F hF
    let Bg:=actualLipschitzGraph hM hc _ hG
    let m:=sphericalSurfaceMeasure M
    let pg:=actualPoissonH1PN hM Bg
    let pf:=actualPoissonH1PN hM Bf
    let Tg:=actualPoissonH1TN hM hc hn Bg
    let Tf:=actualPoissonH1TN hM hc hn Bf
    let U(x:S):T:=Tg x-ξ x • Tf x
    let H(x:S):V:=actualTensorColumnCLM e (U x)
    let A:=incrementWedgeTest (fun y:V=>⟪y,e⟫_ℝ) (fun _=>v) (gradient b)
    let B:=incrementWedgeTestLip ξ (fun _=>v) (gradient b)
    let φ:=incrementScalarDivTest b v
    let Q:=incrementSurfaceWedgeTest M c e (fun _=>v) (gradient b)
    let D(x:S):V:=actualPoissonH1JN hM Bg x-ξ x • actualPoissonH1JN hM Bf x
    let P(x:S):V:=pg x-ξ x • pf x
    (∫x:S,(-roundLaplacian b x)*⟪H x,v⟫_ℝ∂ρ)=
      (∫x:S,⟪P x,A x⟫_ℝ∂ρ)+
      (n:ℝ)*(∫x:S,φ x*⟪P x,e⟫_ℝ∂ρ)-
      (∫x:S,⟪actualTensorColumnCLM e (Tf x),B x⟫_ℝ∂ρ)-
      (∫x:S,φ x*⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ∂ρ)-
      (∫x:S,φ x*⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)∂ρ)-
      (∫x:S,⟪D x,Q x⟫_ℝ∂m)-
      (∫x:S,φ x*⟪D x,e⟫_ℝ∂m)-
      ((n:ℝ)-1)*(∫x:S,b x*⟪H x,v⟫_ℝ∂ρ):=by
  dsimp only
  let Bf:=actualLipschitzGraph hM hc F hF
  let Bg:=actualLipschitzGraph hM hc _ hG
  let m:=sphericalSurfaceMeasure M
  letI:IsFiniteMeasure m:=sphericalSurfaceMeasure_finite hM
  let pg:=actualPoissonH1PN hM Bg
  let pf:=actualPoissonH1PN hM Bf
  let Tg:=actualPoissonH1TN hM hc hn Bg
  let Tf:=actualPoissonH1TN hM hc hn Bf
  let Jg:=actualPoissonH1JN hM Bg
  let Jf:=actualPoissonH1JN hM Bf
  let U(x:S):T:=Tg x-ξ x • Tf x
  let H(x:S):V:=actualTensorColumnCLM e (U x)
  let A:=incrementWedgeTest (fun y:V=>⟪y,e⟫_ℝ) (fun _=>v) (gradient b)
  let B:=incrementWedgeTestLip ξ (fun _=>v) (gradient b)
  let φ:=incrementScalarDivTest b v
  let Q:=incrementSurfaceWedgeTest M c e (fun _=>v) (gradient b)
  let D(x:S):V:=Jg x-ξ x • Jf x
  let P(x:S):V:=pg x-ξ x • pf x
  have hξC:Continuous (fun x:S=>ξ x):=hξ.continuousOn.comp_continuous continuous_subtypeVal
    (fun x=>mem_sphere_zero_iff_norm.mp x.property)
  obtain ⟨C,hC,hξB⟩:=continuous_sphere_bounded hξC
  have hξρ:MemLp (fun x:S=>ξ x) ∞ ρ:=memLp_top_of_bound hξC.aestronglyMeasurable C (ae_of_all _ hξB)
  have hξm:MemLp (fun x:S=>ξ x) ∞ m:=memLp_top_of_bound hξC.aestronglyMeasurable C (ae_of_all _ hξB)
  have hP:MemLp P 2 ρ:=(Lp.memLp pg).sub (hξρ.smul (Lp.memLp pf))
  have hU:MemLp U 2 ρ:=(Lp.memLp Tg).sub (hξρ.smul (Lp.memLp Tf))
  have hD:MemLp D 2 m:=(Lp.memLp Jg).sub (hξm.smul (Lp.memLp Jf))
  have hA:MemLp (fun x:S=>A x) 2 ρ:=actual_normalized_test_memLp
    (increment_wedgeTest_continuousOn (contDiff_id.inner ℝ contDiff_const) (contDiff_const (c:=v)) (smooth_gradient_contDiff hb)).restrict
  have hQ:MemLp (fun x:S=>Q x) 2 m:=increment_surface_wedge_memLp hM hc e v hb
  have hpA:(∫x:S,⟪pg x,A x⟫_ℝ∂ρ)+(∫x:S,⟪pf x,-ξ x • A x⟫_ℝ∂ρ)=
      ∫x:S,⟪P x,A x⟫_ℝ∂ρ:=by
    have hh:=increment_pair_sub (Lp.memLp pg) (hξρ.smul (Lp.memLp pf)) hA
    have he0:(∫x:S,⟪pf x,-ξ x • A x⟫_ℝ∂ρ)= -(∫x:S,⟪ξ x • pf x,A x⟫_ℝ∂ρ):=by
      rw [←integral_neg]
      apply integral_congr_ae (ae_of_all _ fun x=>by rw [real_inner_smul_right,real_inner_smul_left];ring)
    rw [he0,←sub_eq_add_neg]
    exact hh.symm
  have hJQ:(∫x:S,⟪Jg x,Q x⟫_ℝ∂m)+(∫x:S,⟪Jf x,-ξ x • Q x⟫_ℝ∂m)=
      ∫x:S,⟪D x,Q x⟫_ℝ∂m:=by
    have hh:=increment_pair_sub (Lp.memLp Jg) (hξm.smul (Lp.memLp Jf)) hQ
    have he0:(∫x:S,⟪Jf x,-ξ x • Q x⟫_ℝ∂m)= -(∫x:S,⟪ξ x • Jf x,Q x⟫_ℝ∂m):=by
      rw [←integral_neg]
      apply integral_congr_ae (ae_of_all _ fun x=>by rw [real_inner_smul_right,real_inner_smul_left];ring)
    rw [he0,←sub_eq_add_neg]
    exact hh.symm
  have hφC:Continuous (fun x:S=>φ x):=(increment_scalarDivTest_smooth hb v).continuous.comp continuous_subtypeVal
  have hφT:MemLp (fun x:S=>φ x) 2 ρ:=actual_normalized_test_memLp hφC
  have hPφ:Integrable (fun x:S=>φ x*⟪P x,e⟫_ℝ) ρ:=by
    have hh:MemLp (fun x:S=>⟪P x,e⟫_ℝ) 2 ρ:=(hP.continuousLinearMap_comp (innerSL ℝ e)).ae_eq
      (ae_of_all _ fun x=>by rw [innerSL_apply_apply];exact real_inner_comm _ _)
    exact hφT.integrable_mul hh
  have hTφ:Integrable (fun x:S=>φ x*⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)) ρ:=by
    have hF:Continuous (fun x:S=>φ x*⟪(x:V),e⟫_ℝ):=hφC.mul (continuous_subtypeVal.inner continuous_const)
    have hFt:MemLp (fun x:S=>φ x*⟪(x:V),e⟫_ℝ) 2 ρ:=actual_normalized_test_memLp hF
    exact hFt.integrable_mul (hU.continuousLinearMap_comp (actualTensorTraceCLM n))
  have hTfφ:Integrable (fun x:S=>φ x*⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ) ρ:=by
    have hφB:MemLp (fun x:S=>φ x • gradient (radialExtension ξ) x) 2 ρ:=by
      obtain ⟨K0,hK0,hK0B⟩:=continuous_sphere_bounded hφC
      exact (memLp_top_of_bound hφC.aestronglyMeasurable K0 (ae_of_all _ hK0B)).smul
        (actualRadialGradientN_memLp hM hc hξ)
    apply (increment_memLp_inner_integrable ((Lp.memLp Tf).continuousLinearMap_comp (actualTensorColumnCLM e)) hφB).congr
    exact ae_of_all _ fun x=>real_inner_smul_right _ _ _
  have hDivSplit:(∫x:S,φ x*((n:ℝ)*⟪P x,e⟫_ℝ-
        ⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)-
        ⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ)∂ρ)=
      (n:ℝ)*(∫x:S,φ x*⟪P x,e⟫_ℝ∂ρ)-
      (∫x:S,φ x*⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)∂ρ)-
      (∫x:S,φ x*⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ∂ρ):=by
    have he0:(fun x:S=>φ x*((n:ℝ)*⟪P x,e⟫_ℝ-
          ⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)-
          ⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ))=
        fun x:S=>(n:ℝ)*(φ x*⟪P x,e⟫_ℝ)-φ x*⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)-
          φ x*⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ:=by funext x;ring
    have hi:Integrable (fun x:S=>(n:ℝ)*(φ x*⟪P x,e⟫_ℝ)-φ x*⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)) ρ:=
      (hPφ.const_mul _).sub hTφ
    rw [he0,integral_sub hi hTfφ,integral_sub (hPφ.const_mul _) hTφ,integral_const_mul]
  have h:=actual_increment_H1_component_formula hM hc hn hF hξ hG e v hb
  change (∫x:S,(-roundLaplacian b x)*⟪H x,v⟫_ℝ∂ρ)=
      (∫x:S,⟪pg x,A x⟫_ℝ∂ρ)+(∫x:S,⟪pf x,-ξ x • A x⟫_ℝ∂ρ)-
      (∫x:S,⟪actualTensorColumnCLM e (Tf x),B x⟫_ℝ∂ρ)-
      (∫x:S,⟪Jg x,Q x⟫_ℝ∂m)-(∫x:S,⟪Jf x,-ξ x • Q x⟫_ℝ∂m)+
      (∫x:S,φ x*((n:ℝ)*⟪P x,e⟫_ℝ-⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)-
        ⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ)∂ρ)-
      (∫x:S,φ x*⟪D x,e⟫_ℝ∂m)-((n:ℝ)-1)*(∫x:S,b x*⟪H x,v⟫_ℝ∂ρ) at h
  rw [hpA,hDivSplit] at h
  change _=(∫x:S,⟪P x,A x⟫_ℝ∂ρ)+(n:ℝ)*(∫x:S,φ x*⟪P x,e⟫_ℝ∂ρ)-
      (∫x:S,⟪actualTensorColumnCLM e (Tf x),B x⟫_ℝ∂ρ)-
      (∫x:S,φ x*⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ∂ρ)-
      (∫x:S,φ x*⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)∂ρ)-
      (∫x:S,⟪D x,Q x⟫_ℝ∂m)-(∫x:S,φ x*⟪D x,e⟫_ℝ∂m)-
      ((n:ℝ)-1)*(∫x:S,b x*⟪H x,v⟫_ℝ∂ρ)
  linarith only [h,hJQ]

end YauGap.Rotation
