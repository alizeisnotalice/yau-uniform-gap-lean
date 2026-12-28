module
public import YauGap.Limit.ActualIncrementDivergenceCanonical
public import YauGap.Sampling.LocalConformalProduct

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

theorem actualL2_scalar_mul_integrable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]
    {μ:Measure S}[IsFiniteMeasure μ](A:H→L[ℝ]ℝ)(u:Lp H 2 μ)
    {ψ:S→ℝ}(hψ:Continuous ψ):Integrable (fun x=>ψ x*A (u x)) μ:=by
  refine (actualL2_mapped_pair_integrable A u (actual_normalized_test_memLp hψ)).congr ?_
  exact ae_of_all _ fun _=>by simp [Real.inner_apply,mul_comm]

theorem actualL2_column_mul_integrable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]
    {μ:Measure S}[IsFiniteMeasure μ](A:H→L[ℝ]V)(u:Lp H 2 μ)
    {ψ:S→ℝ}(hψ:Continuous ψ){v:S→V}(hv:Continuous v):
    Integrable (fun x=>ψ x*⟪A (u x),v x⟫_ℝ) μ:=by
  refine (actualL2_mapped_pair_integrable A u (actual_normalized_test_memLp (hψ.smul hv))).congr ?_
  exact ae_of_all _ fun _=>by simp [real_inner_smul_right]

theorem actual_surface_gradient_test_integrable (hM:Hypersurface M)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b){ψ:S→ℝ}(hψ:Continuous ψ)(e:V):
    Integrable (fun x=>ψ x*⟪physicalSurfaceGradient M b x,e⟫_ℝ) (sphericalSurfaceMeasure M):=by
  letI:IsFiniteMeasure (sphericalSurfaceMeasure M):=sphericalSurfaceMeasure_finite hM
  refine (actualL2_scalar_mul_integrable (innerSL ℝ e) (actualCanonicalJN hM b hb) hψ).congr ?_
  filter_upwards [actualCanonicalJN_ae hM b hb] with x hx
  change ψ x*⟪e,actualCanonicalJN hM b hb x⟫_ℝ=_
  rw [hx,real_inner_comm e _]

/-- Exact weak divergence of each ambient column of the compensated
increment U = T_G - ξ T_F. All fields are the genuine canonical ones
on this same fixed surface, with arbitrary smooth actual source.
Every term, including the angular trace term and ∇ξ term, is retained. -/
theorem actual_compensated_increment_weak_divergence
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {b g ξ φ:V→ℝ}(hb:ContDiff ℝ ∞ b)(hg:ContDiff ℝ ∞ g)
    (hξ:ContDiff ℝ ∞ ξ)(hφ:ContDiff ℝ ∞ φ)(e:V):
    let Tf:=actualCanonicalTensorN hM hc hn b hb
    let Tg:=actualCanonicalTensorN hM hc hn g hg
    let pf:=actualCanonicalPN hM b hb
    let pg:=actualCanonicalPN hM g hg
    let U(x:S):CovariantTensor n:=Tg x-ξ x • Tf x;
    -(∫x:S,⟪actualTensorColumnCLM e (U x),roundGradient φ x⟫_ℝ∂ρ)=
      (∫x:S,φ x*((n:ℝ)*⟪pg x-ξ x • pf x,e⟫_ℝ-
        ⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)-
        ⟪actualTensorColumnCLM e (Tf x),roundGradient ξ x⟫_ℝ)∂ρ)-
      (∫x:S,φ x*⟪physicalSurfaceGradient M g x-ξ x • physicalSurfaceGradient M b x,e⟫_ℝ∂sphericalSurfaceMeasure M) := by
  let Tf:=actualCanonicalTensorN hM hc hn b hb
  let Tg:=actualCanonicalTensorN hM hc hn g hg
  let pf:=actualCanonicalPN hM b hb
  let pg:=actualCanonicalPN hM g hg
  let U(x:S):CovariantTensor n:=Tg x-ξ x • Tf x
  let ξφ(q:V):ℝ:=ξ q*φ q
  have hξφ:ContDiff ℝ ∞ ξφ:=hξ.mul hφ
  let Af(x:S):ℝ:=ξ x*⟪actualTensorColumnCLM e (Tf x),roundGradient φ x⟫_ℝ
  let Ag(x:S):ℝ:=⟪actualTensorColumnCLM e (Tg x),roundGradient φ x⟫_ℝ
  let Df(x:S):ℝ:=φ x*⟪actualTensorColumnCLM e (Tf x),roundGradient ξ x⟫_ℝ
  let Kf(x:S):ℝ:=ξφ x*⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (Tf x)
  let Kg(x:S):ℝ:=φ x*⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (Tg x)
  let Pf(x:S):ℝ:=ξφ x*⟪pf x,e⟫_ℝ
  let Pg(x:S):ℝ:=φ x*⟪pg x,e⟫_ℝ
  let Jf(x:S):ℝ:=ξφ x*⟪physicalSurfaceGradient M b x,e⟫_ℝ
  let Jg(x:S):ℝ:=φ x*⟪physicalSurfaceGradient M g x,e⟫_ℝ
  have hξC:Continuous (fun x:S=>ξ x):=hξ.continuous.comp continuous_subtypeVal
  have hφC:Continuous (fun x:S=>φ x):=hφ.continuous.comp continuous_subtypeVal
  have hξφC:Continuous (fun x:S=>ξφ x):=hξφ.continuous.comp continuous_subtypeVal
  have hφGC:Continuous (fun x:S=>roundGradient φ x):=(continuous_roundGradient (hφ.of_le (by simp))).comp continuous_subtypeVal
  have hξGC:Continuous (fun x:S=>roundGradient ξ x):=(continuous_roundGradient (hξ.of_le (by simp))).comp continuous_subtypeVal
  have heC:Continuous (fun x:S=>⟪(x:V),e⟫_ℝ):=continuous_subtypeVal.inner continuous_const
  have hAf:Integrable Af ρ:=actualL2_column_mul_integrable (actualTensorColumnCLM e) Tf hξC hφGC
  have hAg:Integrable Ag ρ:=actualL2_mapped_pair_integrable (actualTensorColumnCLM e) Tg (actual_normalized_test_memLp hφGC)
  have hDf:Integrable Df ρ:=actualL2_column_mul_integrable (actualTensorColumnCLM e) Tf hφC hξGC
  have hKf:Integrable Kf ρ:=actualL2_scalar_mul_integrable (actualTensorTraceCLM n) Tf (hξφC.mul heC)
  have hKg:Integrable Kg ρ:=actualL2_scalar_mul_integrable (actualTensorTraceCLM n) Tg (hφC.mul heC)
  have hPf:Integrable Pf ρ:=by
    refine (actualL2_scalar_mul_integrable (innerSL ℝ e) pf hξφC).congr (ae_of_all _ ?_)
    intro x; change ξφ x*⟪e,pf x⟫_ℝ=ξφ x*⟪pf x,e⟫_ℝ;rw [real_inner_comm e _]
  have hPg:Integrable Pg ρ:=by
    refine (actualL2_scalar_mul_integrable (innerSL ℝ e) pg hφC).congr (ae_of_all _ ?_)
    intro x; change φ x*⟪e,pg x⟫_ℝ=φ x*⟪pg x,e⟫_ℝ;rw [real_inner_comm e _]
  have hJf:Integrable Jf (sphericalSurfaceMeasure M):=actual_surface_gradient_test_integrable hM hb hξφC e
  have hJg:Integrable Jg (sphericalSurfaceMeasure M):=actual_surface_gradient_test_integrable hM hg hφC e
  have hf':(∫x:S,Af x∂ρ)+∫x:S,Df x∂ρ=
      (∫x:S,Kf x∂ρ)-(n:ℝ)*(∫x:S,Pf x∂ρ)+∫x:S,Jf x∂sphericalSurfaceMeasure M:=by
    have h:=actual_canonical_poisson_column_weak_split hM hc hn hb hξφ e
    change (∫x:S,⟪actualTensorColumnCLM e (Tf x),roundGradient ξφ x⟫_ℝ∂ρ)=
      (∫x:S,Kf x∂ρ)-(n:ℝ)*(∫x:S,Pf x∂ρ)+∫x:S,Jf x∂sphericalSurfaceMeasure M at h
    have hEq:(fun x:S=>⟪actualTensorColumnCLM e (Tf x),roundGradient ξφ x⟫_ℝ)=fun x=>Af x+Df x:=by
      funext x
      have he:=Sampling.local_roundGradient_mul (hξ.differentiable (by simp)) (hφ.differentiable (by simp))
      change roundGradient ξφ=_ at he
      rw [he]
      dsimp only
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    rw [hEq,integral_add hAf hDf] at h
    exact h
  have hg':(∫x:S,Ag x∂ρ)=
      (∫x:S,Kg x∂ρ)-(n:ℝ)*(∫x:S,Pg x∂ρ)+∫x:S,Jg x∂sphericalSurfaceMeasure M:=
    actual_canonical_poisson_column_weak_split hM hc hn hg hφ e
  have heU:(fun x:S=>⟪actualTensorColumnCLM e (U x),roundGradient φ x⟫_ℝ)=fun x=>Ag x-Af x:=by
    funext x
    change ⟪actualTensorColumnCLM e (Tg x-ξ x • Tf x),roundGradient φ x⟫_ℝ=_
    rw [map_sub,map_smul,inner_sub_left,real_inner_smul_left]
  have heBulk:(fun x:S=>φ x*((n:ℝ)*⟪pg x-ξ x • pf x,e⟫_ℝ-
        ⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)-⟪actualTensorColumnCLM e (Tf x),roundGradient ξ x⟫_ℝ))=
    (fun x:S=>(n:ℝ)*Pg x-(n:ℝ)*Pf x-Kg x+Kf x-Df x):=by
    funext x
    dsimp [U,Pg,Pf,Kg,Kf,Df,ξφ]
    rw [inner_sub_left,real_inner_smul_left,map_sub,map_smul,smul_eq_mul]
    ring
  have heJ:(fun x:S=>φ x*⟪physicalSurfaceGradient M g x-ξ x • physicalSurfaceGradient M b x,e⟫_ℝ)=fun x=>Jg x-Jf x:=by
    funext x
    dsimp [Jg,Jf,ξφ]
    rw [inner_sub_left,real_inner_smul_left];ring
  change -(∫x:S,⟪actualTensorColumnCLM e (U x),roundGradient φ x⟫_ℝ∂ρ)=_
  rw [heU,heBulk,heJ,integral_sub hAg hAf]
  change -(∫x:S,Ag x∂ρ-∫x:S,Af x∂ρ)=
    (∫x:S,(((fun x:S=>(n:ℝ)*Pg x)-(fun x:S=>(n:ℝ)*Pf x)-Kg+Kf) x)-Df x∂ρ)-
    ∫x:S,Jg x-Jf x∂sphericalSurfaceMeasure M
  rw [integral_sub (((hPg.const_mul (n:ℝ)).sub (hPf.const_mul (n:ℝ))).sub hKg |>.add hKf) hDf]
  change _=(∫x:S,(((fun x:S=>(n:ℝ)*Pg x)-(fun x:S=>(n:ℝ)*Pf x)-Kg) x+Kf x)∂ρ)-
    (∫x:S,Df x∂ρ)-∫x:S,Jg x-Jf x∂sphericalSurfaceMeasure M
  rw [integral_add (((hPg.const_mul (n:ℝ)).sub (hPf.const_mul (n:ℝ))).sub hKg) hKf]
  change _=(∫x:S,(((fun x:S=>(n:ℝ)*Pg x)-(fun x:S=>(n:ℝ)*Pf x)) x-Kg x)∂ρ)+
    (∫x:S,Kf x∂ρ)-(∫x:S,Df x∂ρ)-∫x:S,Jg x-Jf x∂sphericalSurfaceMeasure M
  rw [integral_sub ((hPg.const_mul (n:ℝ)).sub (hPf.const_mul (n:ℝ))) hKg]
  change _=((∫x:S,(n:ℝ)*Pg x-(n:ℝ)*Pf x∂ρ)-(∫x:S,Kg x∂ρ))+
    (∫x:S,Kf x∂ρ)-(∫x:S,Df x∂ρ)-∫x:S,Jg x-Jf x∂sphericalSurfaceMeasure M
  rw [integral_sub (hPg.const_mul (n:ℝ)) (hPf.const_mul (n:ℝ)),
    integral_const_mul,integral_const_mul,integral_sub hJg hJf]
  linarith [hf', hg']

end YauGap.Limit
