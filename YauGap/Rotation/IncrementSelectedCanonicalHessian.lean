module
public import YauGap.Rotation.IncrementSelectedCanonical

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization YauGap.Resolvent YauGap.Spectral
namespace YauGap.Rotation

variable {n:ℕ}{Ms:ℕ→Set (E (n+2))}{hMs:∀i,Hypersurface (Ms i)}

/-- True constant scalar multiplication of the physical Hessian of a
smooth local radial extension; exact at every unit point. -/
theorem increment_hessian_constant_scale {u:E (n+2)→ℝ}{q:E (n+2)}(hq:‖q‖=1)
    (hu:ContDiffAt ℝ ∞ u q)(s:ℝ):
    covariantCoordinates (covariantDerivative (gradient (s•u)) q)=
      s•covariantCoordinates (covariantDerivative (gradient u) q):=by
  have hG:gradient (s•u)=fun y=>s•gradient u y:=by
    funext y
    unfold gradient
    rw [fderiv_const_smul_field]
    change (InnerProductSpace.toDual ℝ (E (n+2))).symm (s • fderiv ℝ u y)=_
    rw [map_smul]
  rw [hG,covariantDerivative_smul hq (differentiableAt_const s) ((contDiffAt_sphereGradient_of_contDiffAt hu).of_le (by simp))]
  have hz:roundGradient (fun _:E (n+2)=>s) q=0:=by
    have h:gradient (fun _:E (n+2)=>s) q=0:=gradient_const q s
    rw [roundGradient,h,roundProjection,inner_zero_left,zero_smul,sub_zero]
  rw [hz]
  simp only [map_zero,ContinuousLinearMap.zero_smulRight,add_zero]
  exact map_smul (covariantCoordinatesCLM (n:=n)) s _

/-- Actual canonical selected tensor energy, with no comparison to a
synthetic representative. Equal to the literal σ²-scaled regular
chamber Hessian of the selected normal pair. -/
theorem increment_selected_canonical_T_energy (P:SelectedPhysicalData Ms hMs)(hn:0<n)(i:ℕ):
    let Q:=P.filtered hn
    let F:=incrementSelectedScaledCharge P hn i
    ‖actualCanonicalPoissonT (Q.hM i) (Q.hc i) hn F.b F.hb‖^2=
      (Q.σ i)^2*(∫q,(Q.A i).hessianEnergyDensity q∂sphereVolume n):=by
  let Q:=P.filtered hn
  let F:=incrementSelectedScaledCharge P hn i
  change ‖actualCanonicalPoissonT (Q.hM i) (Q.hc i) hn F.b F.hb‖^2=_
  rw [actualCanonicalPoissonT_eq_of_profile (Q.hM i) (Q.hc i) hn F]
  unfold ActualSmoothPoissonCharge.T
  rw [actualChamberTL2_norm_sq,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [normal_chain_ae_chamber (c:=Q.c i) (Q.hM i)] with q hq
  have he(s:Bool)(hs:q∈region (Q.M i) (Q.c i) s):‖actualChamberT (Q.M i) (Q.c i) F.f q‖^2=
      (Q.σ i)^2*(Q.A i).hessianEnergyDensity q:=by
    have hq1:‖q‖=1:=mem_sphere_zero_iff_norm.mp (region_subset (Q.M i) (Q.c i) s hs).1
    have hq0:q≠0:=fun h=>by simp [h] at hq1
    let u:=radialExtension ((Q.A i).chambers s)
    have hu:ContDiffAt ℝ ∞ u q:=contDiffAt_radialExtension hq0 ((Q.A i).smooth s).contDiffAt
    have hSc:covariantCoordinates (covariantDerivative (gradient (F.f s)) q)=
      Q.σ i•covariantCoordinates (covariantDerivative (gradient u) q):=
      increment_hessian_constant_scale hq1 hu (Q.σ i)
    unfold actualChamberT ActualChamberExtension.hessianEnergyDensity
    rw [eqOn_glueSphereRegions _ s hs,eqOn_glueSphereRegions _ s hs,hSc,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      covariantCoordinates_norm_sq]
    have hH:=covariantGradientEnergy_eq_sphereHessianSquared hq1 (hu.of_le (by simp))
      (Eventually.of_forall (fderiv_radialExtension_self ((Q.A i).chambers s)))
    change (Q.σ i)^2*covariantEnergy (gradient u) q=(Q.σ i)^2*sphereHessianSquared u q
    rw [hH]
  exact hq.elim (he false) (he true)

/-- Exact little-o regular tensor estimate from actual selected Reilly
budget, not a limit hypothesis for an unrelated tensor field. -/
theorem increment_selected_canonical_T_small (P:SelectedPhysicalData Ms hMs)(hn:0<n)
    (hR:Tendsto (fun i=>(P.filtered hn).κ i*thresholdForm ((P.filtered hn).M i) ((P.filtered hn).a i) ((P.filtered hn).f i)) atTop (𝓝 0)):
    Tendsto (fun i=>let Q:=P.filtered hn;let F:=incrementSelectedScaledCharge P hn i;
      ‖actualCanonicalPoissonT (Q.hM i) (Q.hc i) hn F.b F.hb‖^2/Q.σ i) atTop (𝓝 0):=by
  have h:=hR.const_mul 2
  simp only [mul_zero] at h
  apply h.congr
  intro i
  let Q:=P.filtered hn
  let F:=incrementSelectedScaledCharge P hn i
  change 2*(Q.κ i*thresholdForm (Q.M i) (Q.a i) (Q.f i))=
    ‖actualCanonicalPoissonT (Q.hM i) (Q.hc i) hn F.b F.hb‖^2/Q.σ i
  rw [increment_selected_canonical_T_energy]
  have hE:Q.σ i*(∫q,(Q.A i).hessianEnergyDensity q∂sphereVolume n)=2*(Q.κ i*thresholdForm (Q.M i) (Q.a i) (Q.f i)):=
    (Q.A i).normalPair_hessianEnergy (Q.B i) (Q.hκ i) (Q.hσ i) (Q.pair i)
  rw [←hE]
  field_simp [(Q.hσ i).ne'] <;> rfl

end YauGap.Rotation
