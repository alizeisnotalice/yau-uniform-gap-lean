module
public import YauGap.Limit.ActualPoissonSmoothChargeCentered
public import YauGap.Limit.ActualPoissonSmoothChargeEnergy

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n→Bool}

structure ActualSmoothPoissonCharge (M:Set (LocalAmbient n))(c:Round n→Bool)(d:ℝ) where
  f : Bool→LocalAmbient n→ℝ
  a : LocalAmbient n→ℝ
  b : LocalAmbient n→ℝ
  ha : ContDiff ℝ ∞ a
  hb : ContDiff ℝ ∞ b
  hf : ∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q
  radial : ∀s q,q∈closure (region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0
  laplace : ∀s q,q∈region M c s→Laplacian.laplacian (f s) q=d
  trace : ∀s,EqOn (f s) a M
  charge : EqOn b (sphereTraceCharge M c f) M

namespace ActualSmoothPoissonCharge

def p {d:ℝ}(hM:Hypersurface M)(hc:GlobalSides (wall M) c)(F:ActualSmoothPoissonCharge M c d) :=
  actualChamberPL2 hM hc F.hf

def T {d:ℝ}(hM:Hypersurface M)(hc:GlobalSides (wall M) c)(F:ActualSmoothPoissonCharge M c d) :=
  actualChamberTL2 hM hc F.hf

def J {d:ℝ}(hM:Hypersurface M)(F:ActualSmoothPoissonCharge M c d) :=
  surfaceGradientL2 hM F.b (F.hb.of_le (by simp))

def bL2 {d:ℝ}(hM:Hypersurface M)(F:ActualSmoothPoissonCharge M c d) :=
  surfaceL2 hM F.b F.hb.continuous

theorem exists_centered
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {b:LocalAmbient n→ℝ}(hb:ContDiff ℝ ∞ b)(hzero:∫q,b q∂surfaceMeasure M=0) :
    ∃ F:ℕ→ActualSmoothPoissonCharge M c 0,
      Tendsto (fun j=>(F j).bL2 hM) atTop (𝓝 (surfaceL2 hM b hb.continuous)) ∧
      Tendsto (fun j=>(F j).J hM) atTop (𝓝 (surfaceGradientL2 hM b (hb.of_le (by simp)))) := by
  obtain ⟨a,B,ha,hB,hPair,hVal,hGrad⟩:=exists_centered_smooth_charge_approx hM hn hb hzero
  choose F hF hRep using fun j=>Extension.smooth_harmonicSideJet hM hc (ha j)
  let U(j:ℕ):Bool→LocalAmbient n→ℝ:=radialExtension ∘ F j
  have hClass(j:ℕ):=(radial_sides_of_ae_valueSlot hM hc (ha j) (hF j) (hRep j))
  let V(j:ℕ):ActualSmoothPoissonCharge M c 0:=
    ⟨U j,a j,B j,ha j,hB j,(hClass j).1,
      fun s q _=>Eventually.of_forall ((hClass j).2.1 s),
      (hClass j).2.2.1,(hClass j).2.2.2,
      eqOn_sphereTraceCharge_of_normalPair hM hc (ha j) (hB j) (hF j) (hRep j) (hPair j)⟩
  exact ⟨V,hVal,hGrad⟩

def sub (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {d e:ℝ}(F:ActualSmoothPoissonCharge M c d)(G:ActualSmoothPoissonCharge M c e):
    ActualSmoothPoissonCharge M c (d-e) where
  f := fun s=>F.f s-G.f s
  a := F.a-G.a
  b := F.b-G.b
  ha := F.ha.sub G.ha
  hb := F.hb.sub G.hb
  hf := fun s q hq=>(F.hf s q hq).sub (G.hf s q hq)
  radial := by
    intro s q hq
    filter_upwards [F.radial s q hq,G.radial s q hq,
      ((F.hf s q hq).of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp),
      ((G.hf s q hq).of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp)] with y hF hG hFd hGd
    rw [fderiv_sub (hFd.differentiableAt (by simp)) (hGd.differentiableAt (by simp)),sub_apply,hF,hG,sub_zero]
  laplace := fun s q hq=>by
    rw [(F.hf s q (subset_closure hq)).of_le (show (2:ℕ∞ω)≤∞ by simp) |>.laplacian_sub
      ((G.hf s q (subset_closure hq)).of_le (by simp)),F.laplace s q hq,G.laplace s q hq]
  trace := fun s q hq=>by
    change F.f s q-G.f s q=F.a q-G.a q
    rw [F.trace s hq,G.trace s hq]
  charge := by
    intro q hq
    have hcl(s:Bool):q∈closure (region M c s):=by rw [hc.region_closure hM s]; exact Or.inr hq
    change F.b q-G.b q=sphereTraceCharge M c (fun s=>F.f s-G.f s) q
    rw [F.charge hq,G.charge hq]
    unfold sphereTraceCharge
    rw [fderiv_sub ((F.hf false q (hcl false)).differentiableAt (by simp)) ((G.hf false q (hcl false)).differentiableAt (by simp)),
      fderiv_sub ((F.hf true q (hcl true)).differentiableAt (by simp)) ((G.hf true q (hcl true)).differentiableAt (by simp))]
    simp only [sub_apply]
    ring

end ActualSmoothPoissonCharge

/-- Linearity at actual smooth chamber points, using a finite-order
neighborhood only, never global smoothness across the interface. -/
theorem radial_gradient_sub_eventually {f g:LocalAmbient n→ℝ}{q:LocalAmbient n}
    (hq:‖q‖=1)(hf:ContDiffAt ℝ ∞ f q)(hg:ContDiffAt ℝ ∞ g q):
    radialTangentField (gradient (f-g)) =ᶠ[𝓝 q]
      (fun y=>radialTangentField (gradient f) y-radialTangentField (gradient g) y) := by
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hr:=((contDiffAt_radialRetraction (k:=1) hq0).continuousAt).tendsto
  rw [radialRetraction_eq_self_of_norm_eq_one hq] at hr
  have hF:=((hf.of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp))
  have hG:=((hg.of_le (show (1:ℕ∞ω)≤∞ by simp)).eventually (by simp))
  filter_upwards [hr.eventually hF,hr.eventually hG] with y hFy hGy
  have hh : gradient (f-g) (radialRetraction y)=gradient f (radialRetraction y)-gradient g (radialRetraction y):=by
    simp only [gradient,fderiv_sub (hFy.differentiableAt (by simp)) (hGy.differentiableAt (by simp)),map_sub]
  unfold radialTangentField
  rw [hh]
  simp only [roundProjection,inner_sub_left,sub_smul]
  abel

theorem covariant_gradient_sub_at {f g:LocalAmbient n→ℝ}{q:LocalAmbient n}
    (hq:‖q‖=1)(hf:ContDiffAt ℝ ∞ f q)(hg:ContDiffAt ℝ ∞ g q):
    covariantDerivative (gradient (f-g)) q = covariantDerivative (gradient f) q - covariantDerivative (gradient g) q := by
  have he:=radial_gradient_sub_eventually hq hf hg
  have hq0:q≠0:=by intro h; simp [h] at hq
  have hF:ContDiffAt ℝ ∞ (radialTangentField (gradient f)) q:=by
    apply contDiffAt_radialTangentField hq0
    rw [radialRetraction_eq_self_of_norm_eq_one hq]
    exact contDiffAt_sphereGradient_of_contDiffAt hf
  have hG:ContDiffAt ℝ ∞ (radialTangentField (gradient g)) q:=by
    apply contDiffAt_radialTangentField hq0
    rw [radialRetraction_eq_self_of_norm_eq_one hq]
    exact contDiffAt_sphereGradient_of_contDiffAt hg
  unfold covariantDerivative
  rw [he.fderiv_eq]
  change (sphereTangentProjection q).comp (fderiv ℝ
    (radialTangentField (gradient f)-radialTangentField (gradient g)) q) = _
  rw [fderiv_sub (hF.differentiableAt (by simp)) (hG.differentiableAt (by simp))]
  ext v
  simp

namespace ActualSmoothPoissonCharge

theorem sub_p (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {d e:ℝ}(F:ActualSmoothPoissonCharge M c d)(G:ActualSmoothPoissonCharge M c e):
    (F.sub hM hc G).p hM hc=F.p hM hc-G.p hM hc:=by
  apply Lp.ext
  have hAE:∀ᵐ q∂sphereVolume n,q∈region M c false ∪ region M c true:=by
    rw [sphereVolume_eq_hausdorff_restrict,←restrict_sphere_sdiff_hypersurface hM,region_union]
    exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
  filter_upwards [hAE, actualChamberPL2_ae hM hc (F.sub hM hc G).hf,
    actualChamberPL2_ae hM hc F.hf,actualChamberPL2_ae hM hc G.hf,
    Lp.coeFn_sub (F.p hM hc) (G.p hM hc)] with q hq h1 h2 h3 h4
  change (F.sub hM hc G).p hM hc q=(F.p hM hc-G.p hM hc) q
  rw [h4,Pi.sub_apply]
  change (actualChamberPL2 hM hc (F.sub hM hc G).hf) q =
    (actualChamberPL2 hM hc F.hf) q-(actualChamberPL2 hM hc G.hf) q
  rw [h1,h2,h3]
  have hOne(s:Bool)(hs:q∈region M c s):actualChamberP M c (F.sub hM hc G).f q=
      actualChamberP M c F.f q-actualChamberP M c G.f q:=by
    unfold actualChamberP
    rw [eqOn_glueSphereRegions _ s hs,eqOn_glueSphereRegions _ s hs,eqOn_glueSphereRegions _ s hs]
    exact (radial_gradient_sub_eventually (mem_sphere_zero_iff_norm.mp (region_subset M c s hs).1)
      (F.hf s q (subset_closure hs)) (G.hf s q (subset_closure hs))).self_of_nhds
  exact hq.elim (hOne false) (hOne true)

theorem sub_T (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {d e:ℝ}(F:ActualSmoothPoissonCharge M c d)(G:ActualSmoothPoissonCharge M c e):
    (F.sub hM hc G).T hM hc=F.T hM hc-G.T hM hc:=by
  apply Lp.ext
  have hAE:∀ᵐ q∂sphereVolume n,q∈region M c false ∪ region M c true:=by
    rw [sphereVolume_eq_hausdorff_restrict,←restrict_sphere_sdiff_hypersurface hM,region_union]
    exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
  filter_upwards [hAE,actualChamberTL2_ae hM hc (F.sub hM hc G).hf,
    actualChamberTL2_ae hM hc F.hf,actualChamberTL2_ae hM hc G.hf,
    Lp.coeFn_sub (F.T hM hc) (G.T hM hc)] with q hq h1 h2 h3 h4
  change (F.sub hM hc G).T hM hc q=(F.T hM hc-G.T hM hc) q
  rw [h4,Pi.sub_apply]
  change (actualChamberTL2 hM hc (F.sub hM hc G).hf) q =
    (actualChamberTL2 hM hc F.hf) q-(actualChamberTL2 hM hc G.hf) q
  rw [h1,h2,h3]
  have hOne(s:Bool)(hs:q∈region M c s):actualChamberT M c (F.sub hM hc G).f q=
      actualChamberT M c F.f q-actualChamberT M c G.f q:=by
    unfold actualChamberT
    rw [eqOn_glueSphereRegions _ s hs,eqOn_glueSphereRegions _ s hs,eqOn_glueSphereRegions _ s hs]
    change covariantCoordinates (covariantDerivative (gradient (F.f s-G.f s)) q)=_
    rw [covariant_gradient_sub_at (mem_sphere_zero_iff_norm.mp (region_subset M c s hs).1)
      (F.hf s q (subset_closure hs)) (G.hf s q (subset_closure hs)), covariantCoordinates_sub]
  exact hq.elim (hOne false) (hOne true)

theorem sub_J (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {d e:ℝ}(F:ActualSmoothPoissonCharge M c d)(G:ActualSmoothPoissonCharge M c e):
    (F.sub hM hc G).J hM=F.J hM-G.J hM:=
  surfaceGradientL2_sub hM (F.hb.of_le (by simp)) (G.hb.of_le (by simp))

/-- Strong Cauchy of the actual volume fields, on every fixed compensated
level, follows from intrinsic strong first-order convergence of the
genuine charge. In particular it does not require a smooth limit
potential on the interface. -/
theorem cauchy_fields_of_charge (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {d:ℝ}(F:ℕ→ActualSmoothPoissonCharge M c d)
    (hJ:CauchySeq (fun j=>(F j).J hM)):
    CauchySeq (fun j=>(F j).p hM hc) ∧ CauchySeq (fun j=>(F j).T hM hc):=by
  obtain ⟨C,hC,hB⟩:=actual_harmonic_charge_energy_bound hM hc hn
  have hBound(i j:ℕ):‖(F i).p hM hc-(F j).p hM hc‖^2+
      ‖(F i).T hM hc-(F j).T hM hc‖^2≤C*‖(F i).J hM-(F j).J hM‖^2:=by
    let U:(ActualSmoothPoissonCharge M c (d-d)) := (F i).sub hM hc (F j)
    have h:=hB U.f U.a U.b U.ha U.hb U.hf U.radial
      (fun s q hq=> (U.laplace s q hq).trans (sub_self d)) U.trace U.charge
    change ‖U.p hM hc‖^2+‖U.T hM hc‖^2≤C*‖U.J hM‖^2 at h
    simpa only [U,sub_p,sub_T,sub_J] using h
  have hS : 0<Real.sqrt C:=Real.sqrt_pos.mpr hC
  have hP(i j:ℕ):‖(F i).p hM hc-(F j).p hM hc‖≤
      Real.sqrt C*‖(F i).J hM-(F j).J hM‖:=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hC.le]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hBound i j)
  have hT(i j:ℕ):‖(F i).T hM hc-(F j).T hM hc‖≤
      Real.sqrt C*‖(F i).J hM-(F j).J hM‖:=by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hC.le]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hBound i j)
  constructor <;> apply Metric.cauchySeq_iff.mpr <;> intro ε hε <;>
    obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hJ (ε/(Real.sqrt C)) (by positivity)
  · refine ⟨N,fun i hi j hj=>?_⟩
    rw [dist_eq_norm]
    have hh:=hN i hi j hj
    rw [dist_eq_norm] at hh
    exact (hP i j).trans_lt (by rwa [mul_comm,←lt_div_iff₀ hS])
  · refine ⟨N,fun i hi j hj=>?_⟩
    rw [dist_eq_norm]
    have hh:=hN i hi j hj
    rw [dist_eq_norm] at hh
    exact (hT i j).trans_lt (by rwa [mul_comm,←lt_div_iff₀ hS])

end ActualSmoothPoissonCharge
end YauGap.Limit
