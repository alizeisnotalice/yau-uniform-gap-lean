module
public import YauGap.Limit.ActualPoissonSmoothChargeCanonical

@[expose] public noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit

variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n

namespace ActualSmoothPoissonCharge

/-- Uniform fixed-interface regular-field stability for arbitrary constant
compensations, retaining the genuine constant volume term in Reilly. -/
theorem actual_compensated_energy_bound (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n):
    ∃ C:ℝ,0<C ∧ ∀ {d:ℝ}(F:ActualSmoothPoissonCharge M c d),
      ‖F.p hM hc‖^2+‖F.T hM hc‖^2≤
        2*d^2*(sphereVolume n).real univ+C*‖F.J hM‖^2:=by
  obtain ⟨C,hC,hTrace⟩:=actual_chamberGradient_trace_bound hM hc
  refine ⟨4*C,by positivity,fun {d} F=>?_⟩
  let E:=‖F.p hM hc‖^2+‖F.T hM hc‖^2
  let A:=surfaceGradientL2 hM F.a (F.ha.of_le (by simp : (1:ℕ∞ω)≤(∞:ℕ∞ω)))
  let B:=F.J hM
  let V0:=(sphereVolume n).real univ
  have hB:‖A‖^2≤C*E:=by
    change ‖A‖^2≤C*(‖actualChamberPL2 hM hc F.hf‖^2+‖actualChamberTL2 hM hc F.hf‖^2)
    rw [show ‖A‖^2=dirichletEnergy M F.a from surfaceGradientL2_norm_sq hM _,
      actualChamberPL2_norm_sq,actualChamberTL2_norm_sq]
    exact hTrace F.f F.a F.hf F.ha F.trace
  have hR:=poisson_self_energy_covariant hM hc F.ha F.hb F.hf F.radial F.laplace F.trace F.charge
  change (∫q,‖actualChamberT M c F.f q‖^2∂sphereVolume n)+(n:ℝ)*(∫q,‖actualChamberP M c F.f q‖^2∂sphereVolume n)=_ at hR
  rw [←actualChamberTL2_norm_sq hM hc F.hf,←actualChamberPL2_norm_sq hM hc F.hf] at hR
  have hDir : dirichletForm M F.a F.b=⟪A,B⟫_ℝ:=(inner_surfaceGradientL2 hM (F.ha.of_le (by simp)) (F.hb.of_le (by simp))).symm
  rw [hDir] at hR
  change ‖F.T hM hc‖^2+(n:ℝ)*‖F.p hM hc‖^2=d^2*V0+2*⟪A,B⟫_ℝ at hR
  have hn1:1≤(n:ℝ):=by exact_mod_cast hn
  have hE:E≤d^2*V0+2*‖A‖*‖B‖:=by
    have hAB:⟪A,B⟫_ℝ≤‖A‖*‖B‖:=(le_abs_self _).trans (abs_real_inner_le_norm _ _)
    dsimp [E]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (sq_nonneg ‖F.p hM hc‖)]
  have hCE:=mul_le_mul_of_nonneg_left hE (show 0≤2*C by positivity)
  have hY:4*C*‖A‖*‖B‖≤‖A‖^2+4*C^2*‖B‖^2:=by nlinarith [sq_nonneg (‖A‖-2*C*‖B‖)]
  change E≤2*d^2*V0+4*C*‖B‖^2
  by_contra! hh
  nlinarith [mul_lt_mul_of_pos_left hh hC]

theorem actual_compensated_difference_bound (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n):
    ∃ C:ℝ,0<C ∧ ∀ {d e:ℝ}(F:ActualSmoothPoissonCharge M c d)(G:ActualSmoothPoissonCharge M c e),
      ‖F.p hM hc-G.p hM hc‖^2+‖F.T hM hc-G.T hM hc‖^2≤
        2*(d-e)^2*(sphereVolume n).real univ+C*‖F.J hM-G.J hM‖^2:=by
  obtain ⟨C,hC,hE⟩:=actual_compensated_energy_bound hM hc hn
  exact ⟨C,hC,fun F G=>by simpa only [sub_p,sub_T,sub_J] using hE (F.sub hM hc G)⟩

/-- Every pair of actual approximants with the same charge limit and same
compensation has the same regular-Hessian limit. This gives choice
independence even before using the weak Hessian identity. -/
theorem tensor_limit_unique (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {d:ℝ}(F G:ℕ→ActualSmoothPoissonCharge M c d)
    {J:Lp V 2 (surfaceMeasure M)} {T U:Lp (CovariantTensor n) 2 (sphereVolume n)}
    (hF:Tendsto (fun j=>(F j).J hM) atTop (𝓝 J))
    (hG:Tendsto (fun j=>(G j).J hM) atTop (𝓝 J))
    (hT:Tendsto (fun j=>(F j).T hM hc) atTop (𝓝 T))
    (hU:Tendsto (fun j=>(G j).T hM hc) atTop (𝓝 U)):T=U:=by
  obtain ⟨C,hC,hB⟩:=actual_compensated_difference_bound hM hc hn
  have hDiff(j:ℕ):‖(F j).T hM hc-(G j).T hM hc‖≤
      Real.sqrt C*‖(F j).J hM-(G j).J hM‖:=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hC.le]
    have h:=hB (F j) (G j)
    simp only [sub_self,zero_pow (by decide : 2≠0),mul_zero,zero_mul,zero_add] at h
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
  have hJ:=hF.sub hG
  rw [sub_self] at hJ
  have hJ':Tendsto (fun j=>Real.sqrt C*‖(F j).J hM-(G j).J hM‖) atTop (𝓝 0):=by
    simpa using (hJ.norm.const_mul (Real.sqrt C))
  have h0:Tendsto (fun j=>(F j).T hM hc-(G j).T hM hc) atTop (𝓝 0):=squeeze_zero_norm hDiff hJ'
  exact sub_eq_zero.mp (tendsto_nhds_unique (hT.sub hU) h0)

end ActualSmoothPoissonCharge

/-- Canonical regular Hessian of the actual compensated Poisson potential
for a smooth surface charge, determined by the actual approximation, not
by a blanket smooth-transmission hypothesis. -/
def actualCanonicalPoissonT (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    (b:V→ℝ)(hb:ContDiff ℝ ∞ b) : Lp (CovariantTensor n) 2 (sphereVolume n):=
  (exists_actual_smooth_charge_approx_canonical hM hc hn hb).choose_spec.choose

theorem actualCanonicalPoissonT_approx
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    let d:=(∫q,b q∂surfaceMeasure M)/(sphereVolume n).real univ
    ∃ F:ℕ→ActualSmoothPoissonCharge M c d,
      Tendsto (fun j=>(F j).bL2 hM) atTop (𝓝 (surfaceL2 hM b hb.continuous)) ∧
      Tendsto (fun j=>(F j).J hM) atTop (𝓝 (surfaceGradientL2 hM b (hb.of_le (by simp)))) ∧
      Tendsto (fun j=>(F j).p hM hc) atTop
        (𝓝 (sphereGradientVolume n (spherePoissonJet hM (surfaceL2 hM b hb.continuous)))) ∧
      Tendsto (fun j=>(F j).T hM hc) atTop (𝓝 (actualCanonicalPoissonT hM hc hn b hb)) :=
  ⟨(exists_actual_smooth_charge_approx_canonical hM hc hn hb).choose,
    (exists_actual_smooth_charge_approx_canonical hM hc hn hb).choose_spec.choose_spec⟩

theorem actualCanonicalPoissonT_eq_of_profile
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {d:ℝ}(F:ActualSmoothPoissonCharge M c d):
    actualCanonicalPoissonT hM hc hn F.b F.hb=F.T hM hc:=by
  obtain ⟨G,_,hG,_,hT⟩:=actualCanonicalPoissonT_approx hM hc hn F.hb
  have hd : (∫q,F.b q∂surfaceMeasure M)/(sphereVolume n).real univ=d:=by
    have h:=actual_poisson_compensation_eq hM hc F
    unfold spherePoissonCompensation at h
    rwa [integral_congr_ae (surfaceL2_ae hM F.b F.hb.continuous)] at h
  let F':ActualSmoothPoissonCharge M c ((∫q,F.b q∂surfaceMeasure M)/(sphereVolume n).real univ):=hd.symm ▸ F
  have hJcast : ∀ {d e:ℝ}(h:d=e)(Q:ActualSmoothPoissonCharge M c d),
      (h ▸ Q :ActualSmoothPoissonCharge M c e).J hM=Q.J hM:=by intro d' e' h Q; cases h; rfl
  have hTcast : ∀ {d e:ℝ}(h:d=e)(Q:ActualSmoothPoissonCharge M c d),
      (h ▸ Q :ActualSmoothPoissonCharge M c e).T hM hc=Q.T hM hc:=by intro d' e' h Q; cases h; rfl
  have hJF':F'.J hM=F.J hM:=hJcast hd.symm F
  have hTF':F'.T hM hc=F.T hM hc:=hTcast hd.symm F
  exact (ActualSmoothPoissonCharge.tensor_limit_unique hM hc hn G (fun _=>F') hG
    (by rw [hJF']; exact tendsto_const_nhds) hT tendsto_const_nhds).trans hTF'

end YauGap.Limit
