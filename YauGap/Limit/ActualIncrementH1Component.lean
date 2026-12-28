module
public import YauGap.Rotation.IncrementScalarComponentPair
public import YauGap.Limit.ActualPoissonH1Geometry
public import YauGap.Limit.ActualPoissonH1Curl

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Rotation YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
namespace YauGap.Limit
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
set_option maxHeartbeats 1600000

/-- Actual canonical compensated column belongs to L² and is tangent;
no choice of its pointwise values outside a conull set is imposed. -/
theorem actual_increment_H1_column_geometry {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)(hn:0<n)
    (Bg Bf:graphClosure hM){ξ:V→ℝ}{K:ℝ≥0}(hξ:LipschitzOnWith K ξ (unitSphere n))(e:V):
    let U(x:S):CovariantTensor n:=actualPoissonH1TN hM hc hn Bg x-
      ξ x • actualPoissonH1TN hM hc hn Bf x
    let H(x:S):V:=actualTensorColumnCLM e (U x)
    MemLp H 2 ρ ∧ (∀ᵐ x:S∂ρ,⟪(x:V),H x⟫_ℝ=0):=by
  dsimp only
  let Tg:=actualPoissonH1TN hM hc hn Bg
  let Tf:=actualPoissonH1TN hM hc hn Bf
  let U(x:S):CovariantTensor n:=Tg x-ξ x • Tf x
  let H(x:S):V:=actualTensorColumnCLM e (U x)
  have hξC:Continuous (fun x:S=>ξ x):=hξ.continuousOn.comp_continuous continuous_subtypeVal (fun x=>mem_sphere_zero_iff_norm.mp x.property)
  obtain ⟨C,hC,hξB⟩:=continuous_sphere_bounded hξC
  have hTop:MemLp (fun x:S=>ξ x) ∞ ρ:=memLp_top_of_bound hξC.aestronglyMeasurable C (ae_of_all _ hξB)
  have hTf:MemLp (⇑Tf) 2 ρ:=Lp.memLp _
  have hTg:MemLp (⇑Tg) 2 ρ:=Lp.memLp _
  have hS:MemLp (fun x:S=>ξ x • Tf x) 2 ρ:=hTop.smul hTf
  have hU:MemLp U 2 ρ:=hTg.sub hS
  refine ⟨hU.continuousLinearMap_comp (actualTensorColumnCLM e),?_⟩
  filter_upwards [actualPoissonH1TN_geometry hM hc hn Bg,actualPoissonH1TN_geometry hM hc hn Bf] with x hx hy
  change ⟪(x:V),actualTensorColumnCLM e (Tg x-ξ x • Tf x)⟫_ℝ=0
  rw [map_sub,map_smul,inner_sub_right,real_inner_smul_right,hx.1 e,hy.1 e,mul_zero,sub_zero]

/-- Genuine canonical scalar column test identity. The right-hand div/curl
tests are exactly those of the actual canonical weak first-order formulas. -/
theorem actual_increment_H1_scalar_component {M:Set V}{c:Separation.Round n→Bool}
    (hM:Hypersurface M)(hc:Separation.GlobalSides (Separation.wall M) c)(hn:0<n)
    (Bg Bf:graphClosure hM){ξ:V→ℝ}{K:ℝ≥0}(hξ:LipschitzOnWith K ξ (unitSphere n))
    (e v:V){b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    let U(x:S):CovariantTensor n:=actualPoissonH1TN hM hc hn Bg x-
      ξ x • actualPoissonH1TN hM hc hn Bf x
    let H(x:S):V:=actualTensorColumnCLM e (U x)
    let C:=incrementExteriorTestDiv (fun _=>v) (gradient b)
    let φ:=incrementScalarDivTest b v
    (∫x:S,(-roundLaplacian b x)*⟪H x,v⟫_ℝ∂ρ)=
      -(∫x:S,⟪H x,C x⟫_ℝ∂ρ)-
      (∫x:S,⟪H x,roundGradient φ x⟫_ℝ∂ρ)-
      ((n:ℝ)-1)*(∫x:S,b x*⟪H x,v⟫_ℝ∂ρ):=by
  dsimp only
  obtain ⟨hH,hTan⟩:=actual_increment_H1_column_geometry hM hc hn Bg Bf hξ e
  exact increment_scalar_component_pair hH hTan hb v

end YauGap.Limit
