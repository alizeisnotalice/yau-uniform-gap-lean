module
public import YauGap.Rotation.IncrementGroupedActualGradient
public import YauGap.Limit.ActualPoissonH1Geometry
public import YauGap.Limit.ActualPoissonH1Hessian

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization YauGap.Resolvent YauGap.Spectral
namespace YauGap.Rotation

variable {n:ℕ}{Ms:ℕ→Set (E (n+2))}{hMs:∀i,Hypersurface (Ms i)}

/-- The genuine selected common chamber potential with its actual
normal-pair jump. Its compensation is exactly zero. -/
def incrementSelectedNormalCharge (P:SelectedPhysicalData Ms hMs)(hn:0<n)(i:ℕ):
    ActualSmoothPoissonCharge ((P.filtered hn).M i) ((P.filtered hn).c i) 0:=by
  let Q:=P.filtered hn
  let b:=fun q:E (n+2)=>(Q.κ i/Q.σ i)*Q.f i q
  have hb:ContDiff ℝ ∞ b:=contDiff_const.mul (Q.hf i)
  have hB:surfaceL2 (Q.hM i) b hb.continuous=(Q.κ i/Q.σ i)•surfaceL2 (Q.hM i) (Q.f i) (Q.hf i).continuous:=
    surfaceL2_mul (Q.hM i) (Q.hf i).continuous _
  have hPair:Normal.IsNormalPair (Q.hM i) (surfaceL2 (Q.hM i) (Q.a i) (Q.ha i).continuous) (surfaceL2 (Q.hM i) b hb.continuous):=hB.symm ▸ Q.pair i
  have hClass:=radial_sides_of_ae_valueSlot (Q.hM i) (Q.hc i) (Q.ha i) (Q.A i).smooth (Q.A i).rep
  exact ⟨radialExtension∘(Q.A i).chambers,Q.a i,b,Q.ha i,hb,hClass.1,
    fun s q _=>Eventually.of_forall (hClass.2.1 s),hClass.2.2.1,hClass.2.2.2,
    eqOn_sphereTraceCharge_of_normalPair (Q.hM i) (Q.hc i) (Q.ha i) hb (Q.A i).smooth (Q.A i).rep hPair⟩

/-- Scale by σ, producing the actual physical charge κ_i f_i as used
in the compact/angular and rotation calculations. -/
def incrementSelectedScaledCharge (P:SelectedPhysicalData Ms hMs)(hn:0<n)(i:ℕ):
    ActualSmoothPoissonCharge ((P.filtered hn).M i) ((P.filtered hn).c i) (((P.filtered hn).σ i)*0):=
  (incrementSelectedNormalCharge P hn i).smul ((P.filtered hn).hM i) ((P.filtered hn).hc i) ((P.filtered hn).σ i)

theorem increment_selected_charge_value (P:SelectedPhysicalData Ms hMs)(hn:0<n)(i:ℕ)(q:E (n+2)):
    (incrementSelectedScaledCharge P hn i).b q=(P.filtered hn).κ i*(P.filtered hn).f i q:=by
  change (P.filtered hn).σ i*(((P.filtered hn).κ i/(P.filtered hn).σ i)*(P.filtered hn).f i q)=_
  field_simp [((P.filtered hn).hσ i).ne']

/-- Exact physical selected regular gradient, not a new independently
chosen field. -/
theorem increment_selected_canonical_p_ae (P:SelectedPhysicalData Ms hMs)(hn:0<n)(i:ℕ):
    let Q:=P.filtered hn
    let F:=incrementSelectedScaledCharge P hn i
    (sphereGradientVolume n (spherePoissonJet (Q.hM i) (surfaceL2 (Q.hM i) F.b F.hb.continuous)):E (n+2)→E (n+2))
      =ᵐ[sphereVolume n] incrementSelectedPhysicalGradient P hn i:=by
  let Q:=P.filtered hn
  let F:=incrementSelectedScaledCharge P hn i
  refine (actual_chamber_p_canonical (Q.hM i) (Q.hc i) F).trans ?_
  filter_upwards [normal_chain_ae_chamber (c:=Q.c i) (Q.hM i)] with q hq
  have he(s:Bool)(hs:q∈region (Q.M i) (Q.c i) s):actualChamberP (Q.M i) (Q.c i) F.f q=incrementSelectedPhysicalGradient P hn i q:=by
    have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp (region_subset (Q.M i) (Q.c i) s hs).1
    have hq0:q≠0:=fun h=>by simp [h] at hq1
    let u:=radialExtension ((Q.A i).chambers s)
    have hu:ContDiffAt ℝ ∞ u q:=contDiffAt_radialExtension hq0 ((Q.A i).smooth s).contDiffAt
    have hG:gradient (F.f s) q=Q.σ i•gradient u q:=by
      unfold gradient
      change (InnerProductSpace.toDual ℝ (E (n+2))).symm (fderiv ℝ (Q.σ i • u) q)=_
      rw [fderiv_const_smul (hu.differentiableAt (by simp)),map_smul]
    unfold actualChamberP incrementSelectedPhysicalGradient
    change glueSphereRegions (Q.M i) (Q.c i) (fun s=>radialTangentField (gradient (F.f s))) q=
      Q.σ i•glueSphereRegions (Q.M i) (Q.c i) (roundGradient∘(Q.A i).chambers) q
    rw [eqOn_glueSphereRegions _ s hs,eqOn_glueSphereRegions _ s hs]
    change radialTangentField (gradient (F.f s)) q=Q.σ i•roundGradient ((Q.A i).chambers s) q
    have hTan:⟪q,gradient u q⟫_ℝ=0:=by
      rw [real_inner_comm,inner_gradient_left,fderiv_radialExtension_self _]
    have hTan':⟪q,gradient (F.f s) q⟫_ℝ=0:=by rw [hG,real_inner_smul_right,hTan,mul_zero]
    rw [radialTangentField_eq _ hq1 hTan',hG]
    rw [gradient_radialExtension_eq_sphereProjectedGradient hq1 (((Q.A i).smooth s).differentiable (by simp) q)]
    rfl
  exact hq.elim (he false) (he true)

end YauGap.Rotation
