module

public import YauGap.Limit.ActualPoissonSmoothChargeTrace

/-! # Uniform fixed-interface stability of the actual regular Hessian
for a smooth compensated charge difference. -/

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit

variable {n : ℕ} {M : Set (LocalAmbient n)} {c : Round n → Bool}

def actualChamberP (M:Set (LocalAmbient n))(c:Round n→Bool)
    (f:Bool→LocalAmbient n→ℝ) :=
  glueSphereRegions M c (fun s=>radialTangentField (gradient (f s)))

def actualChamberT (M:Set (LocalAmbient n))(c:Round n→Bool)
    (f:Bool→LocalAmbient n→ℝ) :=
  glueSphereRegions M c (fun s q=>covariantCoordinates (covariantDerivative (gradient (f s)) q))

theorem actualChamberP_memLp (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:Bool→LocalAmbient n→ℝ}
    (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q) :
    MemLp (actualChamberP M c f) 2 (sphereVolume n) := by
  rw [sphereVolume_eq_hausdorff_restrict,←restrict_sphere_sdiff_hypersurface hM]
  exact memLp_glueSphereRegions hM hc
    (fun s q hq=>(actual_chamberGradient_contDiff hf s q hq).continuousAt.continuousWithinAt)

theorem actualChamberT_memLp (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:Bool→LocalAmbient n→ℝ}
    (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q) :
    MemLp (actualChamberT M c f) 2 (sphereVolume n) := by
  rw [sphereVolume_eq_hausdorff_restrict,←restrict_sphere_sdiff_hypersurface hM]
  exact memLp_glueSphereRegions hM hc
    (fun s q hq=>(continuousAt_covariantCoordinates_local (actual_chamberGradient_contDiff hf s q hq)).continuousWithinAt)

def actualChamberPL2 (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:Bool→LocalAmbient n→ℝ}
    (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q) :
    Lp (LocalAmbient n) 2 (sphereVolume n) :=
  (actualChamberP_memLp hM hc hf).toLp _

def actualChamberTL2 (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:Bool→LocalAmbient n→ℝ}
    (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q) :
    Lp (CovariantTensor n) 2 (sphereVolume n) :=
  (actualChamberT_memLp hM hc hf).toLp _

theorem actualChamberPL2_ae (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:Bool→LocalAmbient n→ℝ}
    (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q) :
    (actualChamberPL2 hM hc hf : LocalAmbient n→LocalAmbient n) =ᵐ[sphereVolume n]
      actualChamberP M c f :=
  (actualChamberP_memLp hM hc hf).coeFn_toLp

theorem actualChamberTL2_ae (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:Bool→LocalAmbient n→ℝ}
    (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q) :
    (actualChamberTL2 hM hc hf : LocalAmbient n→CovariantTensor n) =ᵐ[sphereVolume n]
      actualChamberT M c f :=
  (actualChamberT_memLp hM hc hf).coeFn_toLp

theorem actualChamberPL2_norm_sq (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:Bool→LocalAmbient n→ℝ}
    (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q) :
    ‖actualChamberPL2 hM hc hf‖^2 = ∫q,‖actualChamberP M c f q‖^2 ∂sphereVolume n := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae ((actualChamberPL2_ae hM hc hf).mono
    (fun q hq=>by dsimp only; rw [hq,real_inner_self_eq_norm_sq]))

theorem actualChamberTL2_norm_sq (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:Bool→LocalAmbient n→ℝ}
    (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q) :
    ‖actualChamberTL2 hM hc hf‖^2 = ∫q,‖actualChamberT M c f q‖^2 ∂sphereVolume n := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae ((actualChamberTL2_ae hM hc hf).mono
    (fun q hq=>by dsimp only; rw [hq,real_inner_self_eq_norm_sq]))

/-- The same fixed-surface constant bounds the actual regular volume
gradient and Hessian of every centered classical charge by its intrinsic
first-order charge. No bound on the potential trace is assumed. -/
theorem actual_harmonic_charge_energy_bound (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (hn:0<n):
    ∃ C:ℝ,0<C ∧ ∀(f:Bool→LocalAmbient n→ℝ)(a b:LocalAmbient n→ℝ)
      (ha:ContDiff ℝ ∞ a)(hb:ContDiff ℝ ∞ b)
      (hf:∀s q,q∈closure (region M c s)→ContDiffAt ℝ ∞ (f s) q),
      (∀s q,q∈closure (region M c s)→∀ᶠ y in 𝓝 q,fderiv ℝ (f s) y y=0) →
      (∀s q,q∈region M c s→Laplacian.laplacian (f s) q=0) →
      (∀s,EqOn (f s) a M) → EqOn b (sphereTraceCharge M c f) M →
      ‖actualChamberPL2 hM hc hf‖^2 + ‖actualChamberTL2 hM hc hf‖^2 ≤
        C*‖surfaceGradientL2 hM b (hb.of_le (by simp))‖^2 := by
  obtain ⟨C,hC,hTraceBound⟩:=actual_chamberGradient_trace_bound hM hc
  refine ⟨4*C,by positivity,fun f a b ha hb hf hE hL hTr hCh=>?_⟩
  let E:=‖actualChamberPL2 hM hc hf‖^2 + ‖actualChamberTL2 hM hc hf‖^2
  let A:=surfaceGradientL2 hM a (ha.of_le (by simp : (1:ℕ∞ω)≤∞))
  let B:=surfaceGradientL2 hM b (hb.of_le (by simp : (1:ℕ∞ω)≤∞))
  have hTrB:‖A‖^2≤C*E:=by
    change ‖A‖^2≤C*(‖actualChamberPL2 hM hc hf‖^2+‖actualChamberTL2 hM hc hf‖^2)
    rw [show ‖A‖^2=dirichletEnergy M a from surfaceGradientL2_norm_sq hM _,
      actualChamberPL2_norm_sq,actualChamberTL2_norm_sq]
    exact hTraceBound f a hf ha hTr
  have hRe:=poisson_self_energy_covariant hM hc ha hb hf hE hL hTr hCh
  change (∫q,‖actualChamberT M c f q‖^2∂sphereVolume n)+(n:ℝ)*
    (∫q,‖actualChamberP M c f q‖^2∂sphereVolume n)=_ at hRe
  rw [←actualChamberPL2_norm_sq hM hc hf,←actualChamberTL2_norm_sq hM hc hf] at hRe
  have hDir : dirichletForm M a b = ⟪A,B⟫_ℝ:= (inner_surfaceGradientL2 hM (ha.of_le (by simp)) (hb.of_le (by simp))).symm
  rw [hDir] at hRe
  have hn1:1≤(n:ℝ):=by exact_mod_cast hn
  have hEC : E≤2*‖A‖*‖B‖:=by
    have hAB:⟪A,B⟫_ℝ≤‖A‖*‖B‖:=(le_abs_self _).trans (abs_real_inner_le_norm _ _)
    dsimp [E]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn1) (sq_nonneg ‖actualChamberPL2 hM hc hf‖)]
  have hE0:0≤E:=by dsimp [E]; positivity
  have hSq:=pow_le_pow_left₀ hE0 hEC 2
  have hMul:=mul_le_mul_of_nonneg_right hTrB (sq_nonneg ‖B‖)
  have hEE:E^2≤(4*C*‖B‖^2)*E:=by nlinarith
  change E≤4*C*‖B‖^2
  by_cases hz:E=0
  · rw [hz]; positivity
  · have hpos:0<E:=lt_of_le_of_ne hE0 (Ne.symm hz)
    by_contra! hh
    nlinarith [mul_lt_mul_of_pos_right hh hpos]

end YauGap.Limit
