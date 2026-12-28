module
public import YauGap.Limit.ActualPoissonH1LipTest

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

/-- Exact weak divergence of each ambient column of the compensated
increment U = T_G - ξ T_F. All fields are the genuine canonical ones
on this same fixed surface, with arbitrary actual H¹ graph sources and Lipschitz multiplier.
Every term, including the angular trace term and ∇ξ term, is retained. -/
theorem actual_compensated_H1_increment_weak_divergence
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    (B G:graphClosure hM){ξ φ:V→ℝ}{K:ℝ≥0}
    (hξ:LipschitzOnWith K ξ (unitSphere n))(hφ:ContDiff ℝ ∞ φ)(e:V):
    let Tf:=actualPoissonH1TN hM hc hn B
    let Tg:=actualPoissonH1TN hM hc hn G
    let pf:=actualPoissonH1PN hM B
    let pg:=actualPoissonH1PN hM G
    let U(x:S):CovariantTensor n:=Tg x-ξ x • Tf x;
    -(∫x:S,⟪actualTensorColumnCLM e (U x),roundGradient φ x⟫_ℝ∂ρ)=
      (∫x:S,φ x*((n:ℝ)*⟪pg x-ξ x • pf x,e⟫_ℝ-
        ⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)-
        ⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ)∂ρ)-
      (∫x:S,φ x*⟪actualPoissonH1JN hM G x-ξ x • actualPoissonH1JN hM B x,e⟫_ℝ∂sphericalSurfaceMeasure M) := by
  letI:IsFiniteMeasure (sphericalSurfaceMeasure M):=sphericalSurfaceMeasure_finite hM
  let Tf:=actualPoissonH1TN hM hc hn B
  let Tg:=actualPoissonH1TN hM hc hn G
  let pf:=actualPoissonH1PN hM B
  let pg:=actualPoissonH1PN hM G
  let U(x:S):CovariantTensor n:=Tg x-ξ x • Tf x
  let ξφ(q:V):ℝ:=ξ q*φ q
  let Af(x:S):ℝ:=ξ x*⟪actualTensorColumnCLM e (Tf x),roundGradient φ x⟫_ℝ
  let Ag(x:S):ℝ:=⟪actualTensorColumnCLM e (Tg x),roundGradient φ x⟫_ℝ
  let Df(x:S):ℝ:=φ x*⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ
  let Kf(x:S):ℝ:=ξφ x*⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (Tf x)
  let Kg(x:S):ℝ:=φ x*⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (Tg x)
  let Pf(x:S):ℝ:=ξφ x*⟪pf x,e⟫_ℝ
  let Pg(x:S):ℝ:=φ x*⟪pg x,e⟫_ℝ
  let Jf(x:S):ℝ:=ξφ x*⟪actualPoissonH1JN hM B x,e⟫_ℝ
  let Jg(x:S):ℝ:=φ x*⟪actualPoissonH1JN hM G x,e⟫_ℝ
  have hξC:Continuous (fun x:S=>ξ x):=hξ.continuousOn.comp_continuous continuous_subtypeVal (fun x=>mem_sphere_zero_iff_norm.mp x.property)
  have hφC:Continuous (fun x:S=>φ x):=hφ.continuous.comp continuous_subtypeVal
  have hξφC:Continuous (fun x:S=>ξφ x):=hξC.mul hφC
  have hφGC:Continuous (fun x:S=>roundGradient φ x):=(continuous_roundGradient (hφ.of_le (by simp))).comp continuous_subtypeVal
  have hξG:=actualRadialGradientN_memLp hM hc hξ
  obtain ⟨C,hC⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hφ.continuous.continuousOn
  have hφG : MemLp (fun x:S=>φ x • gradient (radialExtension ξ) x) 2 ρ:=
    hξG.of_le_mul (c:=max C 0) (hφC.aestronglyMeasurable.smul hξG.aestronglyMeasurable)
      (ae_of_all _ fun x=>by rw [norm_smul];exact mul_le_mul_of_nonneg_right ((hC x (mem_sphere_zero_iff_norm.mp x.property)).trans (le_max_left C 0)) (norm_nonneg _))
  have heC:Continuous (fun x:S=>⟪(x:V),e⟫_ℝ):=continuous_subtypeVal.inner continuous_const
  have hAf:Integrable Af ρ:=actualL2_column_mul_integrable (actualTensorColumnCLM e) Tf hξC hφGC
  have hAg:Integrable Ag ρ:=actualL2_mapped_pair_integrable (actualTensorColumnCLM e) Tg (actual_normalized_test_memLp hφGC)
  have hDf:Integrable Df ρ:=by
    refine (actualL2_mapped_pair_integrable (actualTensorColumnCLM e) Tf hφG).congr ?_
    exact ae_of_all _ fun _=>by dsimp [Df];rw [real_inner_smul_right]
  have hKf:Integrable Kf ρ:=actualL2_scalar_mul_integrable (actualTensorTraceCLM n) Tf (hξφC.mul heC)
  have hKg:Integrable Kg ρ:=actualL2_scalar_mul_integrable (actualTensorTraceCLM n) Tg (hφC.mul heC)
  have hPf:Integrable Pf ρ:=by
    refine (actualL2_scalar_mul_integrable (innerSL ℝ e) pf hξφC).congr (ae_of_all _ ?_)
    intro x; change ξφ x*⟪e,pf x⟫_ℝ=ξφ x*⟪pf x,e⟫_ℝ;rw [real_inner_comm e _]
  have hPg:Integrable Pg ρ:=by
    refine (actualL2_scalar_mul_integrable (innerSL ℝ e) pg hφC).congr (ae_of_all _ ?_)
    intro x; change φ x*⟪e,pg x⟫_ℝ=φ x*⟪pg x,e⟫_ℝ;rw [real_inner_comm e _]
  have hJf:Integrable Jf (sphericalSurfaceMeasure M):=by
    refine (actualL2_scalar_mul_integrable (innerSL ℝ e) (actualPoissonH1JN hM B) hξφC).congr (ae_of_all _ ?_)
    intro x;change ξφ x*⟪e,actualPoissonH1JN hM B x⟫_ℝ=_;dsimp only [Jf];rw [real_inner_comm e _]
  have hJg:Integrable Jg (sphericalSurfaceMeasure M):=by
    refine (actualL2_scalar_mul_integrable (innerSL ℝ e) (actualPoissonH1JN hM G) hφC).congr (ae_of_all _ ?_)
    intro x;change φ x*⟪e,actualPoissonH1JN hM G x⟫_ℝ=_;dsimp only [Jg];rw [real_inner_comm e _]
  have hf':(∫x:S,Af x∂ρ)+∫x:S,Df x∂ρ=
      (∫x:S,Kf x∂ρ)-(n:ℝ)*(∫x:S,Pf x∂ρ)+∫x:S,Jf x∂sphericalSurfaceMeasure M:=by
    have h:=actualPoissonH1_column_weak_product_test hM hc hn B hξ hφ e
    change (∫x:S,⟪actualTensorColumnCLM e (Tf x),ξ x • roundGradient φ x+φ x • gradient (radialExtension ξ) x⟫_ℝ∂ρ)=
      (∫x:S,Kf x∂ρ)-(n:ℝ)*(∫x:S,Pf x∂ρ)+∫x:S,Jf x∂sphericalSurfaceMeasure M at h
    have hEq:(fun x:S=>⟪actualTensorColumnCLM e (Tf x),ξ x • roundGradient φ x+φ x • gradient (radialExtension ξ) x⟫_ℝ)=fun x=>Af x+Df x:=by
      funext x
      dsimp only [Af,Df]
      rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    rw [hEq,integral_add hAf hDf] at h
    exact h
  have hg':(∫x:S,Ag x∂ρ)=
      (∫x:S,Kg x∂ρ)-(n:ℝ)*(∫x:S,Pg x∂ρ)+∫x:S,Jg x∂sphericalSurfaceMeasure M:=
    actualPoissonH1_column_weak_split hM hc hn G hφ e
  have heU:(fun x:S=>⟪actualTensorColumnCLM e (U x),roundGradient φ x⟫_ℝ)=fun x=>Ag x-Af x:=by
    funext x
    change ⟪actualTensorColumnCLM e (Tg x-ξ x • Tf x),roundGradient φ x⟫_ℝ=_
    rw [map_sub,map_smul,inner_sub_left,real_inner_smul_left]
  have heBulk:(fun x:S=>φ x*((n:ℝ)*⟪pg x-ξ x • pf x,e⟫_ℝ-
        ⟪(x:V),e⟫_ℝ*actualTensorTraceCLM n (U x)-⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ))=
    (fun x:S=>(n:ℝ)*Pg x-(n:ℝ)*Pf x-Kg x+Kf x-Df x):=by
    funext x
    dsimp [U,Pg,Pf,Kg,Kf,Df,ξφ]
    rw [inner_sub_left,real_inner_smul_left,map_sub,map_smul,smul_eq_mul]
    ring
  have heJ:(fun x:S=>φ x*⟪actualPoissonH1JN hM G x-ξ x • actualPoissonH1JN hM B x,e⟫_ℝ)=fun x=>Jg x-Jf x:=by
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
