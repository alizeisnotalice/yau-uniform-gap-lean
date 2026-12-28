module
public import YauGap.Limit.SelectedCenterInput

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Normalization Hodge Intrinsic
  YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}

/-- The actual central set for §4.5, before the local Dirichlet cutoff.
The set lies on the original selected physical hypersurface. -/
def selectedCenterSet (P:SelectedPhysicalData M hM)(hn:0<n)(K:ℝ)(i:ℕ):Set (E (n+2)):=
  {q∈M (P.k i)|((P.filtered hn).f i q)∈Icc (3/4:ℝ) (9/4)∧
    (selectedPositiveH P hn i).value q≤K}

theorem selectedCenterSet_measurable (P:SelectedPhysicalData M hM)(hn:0<n)(K:ℝ)(i:ℕ):
    MeasurableSet (selectedCenterSet P hn K i):=by
  exact (hM (P.k i)).1.measurableSet.inter
    ((isClosed_Icc.measurableSet.preimage ((P.filtered hn).hf i).continuous.measurable).inter
      (measurableSet_le (selectedPositiveH P hn i).smooth.continuous.measurable measurable_const))

theorem selectedCenterSet_mass (P:SelectedPhysicalData M hM)(hn:0<n):
    ∃ K:ℝ,0<K∧∀ᶠ i in atTop,(1/16:ℝ)≤((P.filtered hn).area i).real (selectedCenterSet P hn K i):=by
  let Q:=P.filtered hn
  let H i:=selectedPositiveH P hn i
  obtain ⟨W,hW,hHTail⟩:=selectedPositiveH_tail P hn (1/4) (by norm_num)
  have hMass:∀ᶠ i in atTop,(1/8:ℝ)≤(Q.area i).real {x∈Q.M i|(P.u i).value x∈Icc (1:ℝ) 2}:=by
    apply Eventually.of_forall
    intro i
    have hμ:∀ᵐ x∂Q.area i,x∈Q.M i:=Measure.ae_smul_measure
      (ae_restrict_mem (Q.hM i).1.measurableSet) _
    have he:(Q.area i) (Q.M i∩{x|(P.u i).value x∈Icc (1:ℝ) 2})=
        (Q.area i) {x|(P.u i).value x∈Icc (1:ℝ) 2}:=Measure.measure_inter_eq_of_ae hμ
    change (1/8:ℝ)≤((Q.area i) (Q.M i∩{x|(P.u i).value x∈Icc (1:ℝ) 2})).toReal
    rw[he]
    exact P.central_mass i
  have hClose:Tendsto (fun i=>∫q,(Q.f i q-(P.u i).value q)^2∂Q.area i) atTop (𝓝 0):=
    physicalFilter_scaled_error_tendsto hn (fun i=>M (P.k i)) (fun i=>hM (P.k i))
      (fun i=>P.σ i/P.κ i) P.κ (fun i=>div_pos (P.hσ i) (P.hκ i)) (fun i=>(P.hκ i).le)
      P.u (p:=n+8) (a:=n+8) (b:=n+8) (by omega) P.reflection_zero
  have hInt (i:ℕ):Integrable (fun q=>|(H i).value q|^(3/2:ℝ)) (Q.area i):=
    (surface_integrable_of_continuousOn (Q.hM i)
      (((Real.continuous_rpow_const (q:=(3/2:ℝ)) (by norm_num)).comp
      (H i).smooth.continuous.abs).continuousOn)).smul_measure ENNReal.ofReal_ne_top
  have he:=exists_center_band_mass Q (fun i=>(P.u i).value) (fun i=>(H i).value)
    (fun i=>(P.u i).smooth) (fun i=>(H i).smooth.continuous.measurable)
    (q:=1/8) (by norm_num) hW.le hMass hClose (Eventually.of_forall hHTail) hInt
  obtain ⟨K,hK,h⟩:=he
  refine ⟨K,hK,?_⟩
  filter_upwards[h] with i hi
  exact (show (1/16:ℝ)=(1/8:ℝ)/2 by norm_num).le.trans hi

/-- Positive tail bounds control each lower-superlevel mass, also
for arbitrarily large total area. -/
theorem positive_lower_superlevel_mass {M₀:Set (E (n+2))}(hM₀:Hypersurface M₀)
    {κ c W:ℝ}(hκ:0≤κ)(hc:0<c){f:E (n+2)→ℝ}(hf:ContDiff ℝ ∞ f)
    (hTail:(∫q in {q|c≤ |f q|},|f q|^(3/2:ℝ)∂(ENNReal.ofReal κ•surfaceMeasure M₀))≤W):
    let μ:=ENNReal.ofReal κ•surfaceMeasure M₀
    μ.real {q|c≤f q}≤W/c^(3/2:ℝ):=by
  intro μ
  letI:IsFiniteMeasure (surfaceMeasure M₀):=surfaceMeasure_finite hM₀.1 hM₀.2.2.2.1
  letI:IsFiniteMeasure μ:=Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hInt:Integrable (fun q=>|f q|^(3/2:ℝ)) μ:=
    (surface_integrable_of_continuousOn hM₀
      (((Real.continuous_rpow_const (q:=(3/2:ℝ)) (by norm_num)).comp hf.continuous.abs).continuousOn)).smul_measure ENNReal.ofReal_ne_top
  have hSub:{q|c≤f q}⊆{q|c≤ |f q|}:=fun q hq=>show c≤ |f q| from (show c≤f q from hq).trans (le_abs_self _)
  have hBd:=measureReal_le_integral_div μ (measurableSet_le measurable_const hf.continuous.measurable)
    hSub hInt.integrableOn (fun _=>Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_pos_of_pos hc _) (fun q hq=>Real.rpow_le_rpow hc.le (hSub hq) (by norm_num))
  exact hBd.trans (div_le_div_of_nonneg_right hTail (Real.rpow_nonneg hc.le _))

theorem selectedFilter_low_band_mass (P:SelectedPhysicalData M hM)(hn:0<n):
    ∃ Q:ℝ,0<Q∧∀i,((P.filtered hn).area i).real {q|1/24≤(P.filtered hn).f i q}≤Q:=by
  obtain ⟨W,hW,hTail⟩:=selectedFilter_tail P hn (n+8) (n+8) (n+8) (1/24) (by norm_num)
  exact ⟨W/(1/24:ℝ)^(3/2:ℝ),by positivity,fun i=>positive_lower_superlevel_mass
    (hM (P.k i)) (P.hκ i).le (by norm_num) ((P.filtered hn).hf i) (hTail i)⟩

end YauGap.Limit
