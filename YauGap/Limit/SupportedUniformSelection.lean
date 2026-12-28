module

public import YauGap.Limit.SupportedEnergyBound

@[expose] public noncomputable section

open scoped ENNReal ContDiff Topology InnerProductSpace
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Regularity Extension Resolvent Normalization

/-- Exact uniform choice of the regular threshold, strip width and
Dirichlet mass parameter in §4.5. The threshold varies by surface, while
ε, Λ and the energy bound depend only on prescribed band budgets. -/
theorem uniform_supported_sublevel_selection {Q W c₀:ℝ}(hQ:0≤Q)(hW:0≤W)(hc₀:0<c₀):
    ∃Λ C:ℝ,1≤Λ∧0≤C∧
      ∀{d:ℕ}{M:Set (E ((d+1)+2))}(hM:Hypersurface M)
      {f:E ((d+1)+2)→ℝ}(hf:ContDiff ℝ ∞ f){κ:ℝ}(hκ:0≤κ),
      let μ:=ENNReal.ofReal κ • surfaceMeasure M
      μ.real {x|f x∈Icc (1/24:ℝ) (1/16)}≤Q →
      (∫ x in {x|f x∈Icc (1/24:ℝ) (1/16)},‖surfaceGradient M f x‖^2∂μ)≤W →
      ∃t∈Ioo (1/24:ℝ) (1/16),let O:={x|f x<t}
      ∃(p:supportedGraph hM O)(F v:E ((d+1)+2)→ℝ),
      ContDiff ℝ ∞ F ∧ ContinuousOn v M ∧
      (∀x∈M,v x∈Icc (0:ℝ) 1) ∧
      (∀x∈O,v x=F x) ∧ (∀x∉O,v x=0) ∧
      (∀U X,Patch M U X→∀z∈U,X z∈O→localLaplacian X (v∘X) z=Λ*(v (X z)-1)) ∧
      (p.val.fst=ᵐ[surfaceMeasure M] v) ∧
      (∫x in O,(1-v x)^2∂μ)<c₀/64 ∧ κ*‖p.val.snd‖^2≤C:=by
  let B:=c₀/256
  have hB:0<B:=by positivity
  obtain ⟨ε,hε,_,hT⟩:=exists_uniform_regular_threshold hQ hB (show (1/24:ℝ)<1/16 by norm_num)
  obtain ⟨D,hD,hEnergy⟩:=supported_cutoff_energy hε
  let Λ:=1+D*W/B
  have hΛ:1≤Λ:=by
    dsimp[Λ]
    exact le_add_of_nonneg_right (by positivity)
  have hΛ0:0<Λ:=lt_of_lt_of_le zero_lt_one hΛ
  let C:=Λ*B+D*W
  have hC:0≤C:=by dsimp[C];positivity
  refine ⟨Λ,C,hΛ,hC,?_⟩
  intro d M hM f hf κ hκ μ hMass hBand
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure μ:=Measure.smul_finite _ ENNReal.ofReal_ne_top
  obtain ⟨t,ht,hReg,ha,hStrip⟩:=hT hM μ hf hMass
  obtain ⟨p,F,v,hF,hv,hRange,hvO,hvC,hEq,hRep,hMin⟩:=exists_actual_sublevel_solution hM hf hΛ hReg
  have hEst:=hEnergy hM hf hκ hΛ hB.le hW ha ht.2.le hStrip.le hBand p hMin
  have hError:=hEst.1
  rw[supported_scalar_error_eq hM (measurableSet_lt hf.continuous.measurable measurable_const)
    p.val.fst hRep hvC hκ] at hError
  have hLin:Λ⁻¹*D*W≤B:=by
    rw[mul_assoc]
    apply (inv_mul_le_iff₀ hΛ0).2
    have he:Λ*B=B+D*W:=by dsimp[Λ];field_simp[hB.ne']
    rw[he]
    linarith
  have hFin:(∫x in {x|f x<t},(1-v x)^2∂μ)<c₀/64:=by
    dsimp[B] at hLin hError
    linarith
  exact ⟨t,ht,p,F,v,hF,hv,hRange,hvO,hvC,hEq,hRep,hFin,hEst.2⟩

end YauGap.Limit
