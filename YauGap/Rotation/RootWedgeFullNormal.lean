module
public import YauGap.Rotation.RootWedgeFamily
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped InnerProductSpace ENNReal BigOperators Topology
namespace YauGap.Rotation
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
local notation "S" => sphere (0:F) 1

/-- Each output point outside the actual closed source carrier has positive
separation from source a.e.; the volume-null interface is the only exception. -/
theorem root_wedge_separated_ae (μ ν:Measure S) (C:Set S)
    (hC:IsClosed C) (hμ:μ Cᶜ=0) (hν:ν C=0) :
    ∀ᵐ x∂ν,∃d:ℝ,0<d∧∀ᵐ y∂μ,d≤dist x y := by
  have hOut:∀ᵐ x∂ν,x∈Cᶜ:=by rw [ae_iff]; change ν (Cᶜ)ᶜ=0; simpa using hν
  have hIn:∀ᵐ y∂μ,y∈C:=by rw [ae_iff]; exact hμ
  filter_upwards[hOut] with x hx
  obtain ⟨d,hd,hb⟩:=Metric.isOpen_iff.mp hC.isOpen_compl x hx
  refine ⟨d,hd,?_⟩
  filter_upwards[hIn] with y hy
  by_contra h
  exact (hb (mem_ball.mpr (by simpa [dist_comm] using lt_of_not_ge h))) hy

theorem root_wedge_full_measurable (K:ℝ→ℝ) (t:ℝ) :
    Measurable (Function.uncurry (rootWedgeRadialFull (F:=F) K t)) := by
  have hL:Measurable (fun p:S×S=>sphericalRotationDistance p.2 p.1):=by unfold sphericalRotationDistance;fun_prop
  unfold rootWedgeRadialFull Function.uncurry
  exact ((measurable_deriv K).comp hL).ite ((measurableSet_lt measurable_const hL).inter (measurableSet_lt hL measurable_const)) measurable_const

/-- Literal measurable vector integral of the transported normal with the
actual jointly measurable scalar kernel. -/
theorem root_wedge_normal_integral_measurable (μ:Measure S)[SFinite μ]
    (k:S→S→ℝ)(hk:Measurable (Function.uncurry k)) (G:S→ℝ)(hG:Measurable G)
    (N:S→F)(hN:Measurable N):
    Measurable (fun x:S=>∫ y,(k x y*G y) • directSphereTransport (y:F) (x:F) (N y)∂μ) := by
  have hT:Measurable (fun p:S×S=>directSphereTransport (p.2:F) (p.1:F) (N p.2)):=by unfold directSphereTransport;fun_prop
  have hF:Measurable (fun p:S×S=>(k p.1 p.2*G p.2) • directSphereTransport (p.2:F) (p.1:F) (N p.2)):=
    (hk.mul (hG.comp measurable_snd)).smul hT
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

theorem root_wedge_linear_measurable {X:Type*}[MeasurableSpace X] (v u:X→F)
    (hv:Measurable v)(hu:Measurable u):Measurable (fun x=>rootWedgeLinear (v x) (u x)):=by
  simp_rw [root_wedge_linear_apply]
  fun_prop

/-- The complete normal part of the finite profile/radius family is a
literal kernel integral. Assuming only the true annulus energy bounds
proved from projected-gradient budgets, its squared wedge energy satisfies
one common dyadic bound. Actual compact interface support supplies the
limit, without a hypothesis of convergence of derivatives at a wall. -/
theorem root_wedge_actual_full_normal_family {I:Type*}[Fintype I][MeasurableSpace I][MeasurableSingletonClass I]
    (ν:Measure S)[SFinite ν] (μ:I→Measure S) [∀i,IsFiniteMeasure (μ i)]
    (K:I→ℝ→ℝ) (t:I→ℝ)(ht:∀i,0<t i)
    (α:I→S→S→ℝ) (hα:∀i,Measurable (Function.uncurry (α i)))
    (G:I→S→ℝ)(hG:∀i,Measurable (G i)) (N v:I→S→F)(hN:∀i,Measurable (N i)) (hv:∀i,Measurable (v i))
    (C:I→Set S)(hC:∀i,IsClosed (C i))(hμ:∀i,(μ i) (C i)ᶜ=0)(hν:∀i,ν (C i)=0)
    (hI:∀j i x,Integrable (fun y=>(rootWedgeRadialFactor (K i) (t i) (rootWedgeDyadicRadius (t i) j) (α i) x y * G i y) •
      directSphereTransport (y:F) (x:F) (N i y)) (μ i))
    (B:ℝ≥0∞)
    (hE:∀j,(∑ i,∫⁻ x,ENNReal.ofReal (rootWedgeSquared
      (∫ y,(rootWedgeRadialFactor (K i) (t i) (rootWedgeDyadicRadius (t i) j) (α i) x y * G i y) •
        directSphereTransport (y:F) (x:F) (N i y)∂μ i) (v i x))∂ν)≤ENNReal.ofReal ((1/2:ℝ)^j)*B) :
    (∑ i,∫⁻ x,ENNReal.ofReal (rootWedgeSquared
      (∫ y,(rootWedgeRadialFull (K i) (t i) x y * α i x y * G i y) •
        directSphereTransport (y:F) (x:F) (N i y)∂μ i) (v i x))∂ν)≤12*B := by
  let U j i x:=rootWedgeLinear (v i x) (∫ y,(rootWedgeRadialFactor (K i) (t i) (rootWedgeDyadicRadius (t i) j) (α i) x y * G i y) •
      directSphereTransport (y:F) (x:F) (N i y)∂μ i)
  let W i x:=rootWedgeLinear (v i x) (∫ y,(rootWedgeRadialFull (K i) (t i) x y * α i x y * G i y) •
      directSphereTransport (y:F) (x:F) (N i y)∂μ i)
  have hUm (j:ℕ)(i:I):Measurable (U j i):=root_wedge_linear_measurable _ _ (hv i)
    (root_wedge_normal_integral_measurable (μ i) _ (root_wedge_radial_factor_measurable (K i) _ _ (α i) (hα i)) _ (hG i) _ (hN i))
  have hWm (i:I):Measurable (W i):=root_wedge_linear_measurable _ _ (hv i)
    (root_wedge_normal_integral_measurable (μ i) (fun x y=>rootWedgeRadialFull (K i) (t i) x y*α i x y) ((root_wedge_full_measurable (F:=F) (K i) (t i)).mul (hα i)) _ (hG i) _ (hN i))
  have hLim (i:I):∀ᵐ x∂ν,Tendsto (fun j=>∑ k∈Finset.range j,U k i x) atTop (𝓝 (W i x)):=by
    filter_upwards[root_wedge_separated_ae (μ i) ν (C i) (hC i) (hμ i) (hν i)] with x hx
    obtain ⟨d,hd,hdsep⟩:=hx
    have he:=root_wedge_dyadic_eventual_factor (μ i) (K i) (ht i) hd x (α i) (G i) (N i) hdsep (fun j=>hI j i x)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards[he] with j hj
    dsimp[U,W]
    rw [←map_sum,hj]
  have hB (j:ℕ):(∑ i,∫⁻ x,ENNReal.ofReal (‖U j i x‖^2)∂ν)≤ENNReal.ofReal ((1/2:ℝ)^j)*B:=by
    simpa only [U,root_wedge_linear_norm_sq] using hE j
  simpa only [W,root_wedge_linear_norm_sq] using root_wedge_dyadic_family ν U hUm W hWm B hB hLim

end YauGap.Rotation
