module
public import YauGap.Limit.ActualSamplingFrameBasic
public import YauGap.Rotation.ProfileTangentialDualFrameFinal
public import YauGap.Sampling.ActualSpatialCutoffErrorTrace

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling YauGap.Normalization
namespace YauGap.Limit
variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G₀" => orthogonalStabilizer (0:V)
local notation "W" => Measure.real (roundVolume n) univ

namespace ActualSamplingFixedFamily
set_option maxHeartbeats 3000000
def traceAt (F:ActualSamplingFixedFamily n)(i:ℕ)(r:ℤ)(m:ℝ):V→V:=
  if h:r∈F.I i∧m∈F.J then F.traceDerivative i (⟨r,h.1⟩,⟨m,h.2⟩) else 0

theorem traceAt_eq (F:ActualSamplingFixedFamily n)(i:ℕ)(r:↥(F.I i))(m:↥F.J):
    F.traceAt i r.val m.val=F.traceDerivative i (r,m):=by
  unfold traceAt
  rw [dif_pos ⟨r.property,m.property⟩]

/-- Literal original (6.4), no constant depending on profile count. -/
theorem trace_cut_bound (F:ActualSamplingFixedFamily n)(i:ℕ):
    |F.traceCut i|≤Real.sqrt (∑r∈F.I i,∫x,‖intrinsicTraceGradient (F.Q.M i) (F.χ i r) x‖^2∂F.Q.area i)*
      Real.sqrt (∑j:F.Index i,∫x,‖F.traceDerivative i j x‖^2∂F.Q.area i):=by
  let μ:=F.Q.area i
  let g(r:ℤ):V→V:=intrinsicTraceGradient (F.Q.M i) (F.χ i r)
  let φ(m:ℝ)(x:V):ℝ:=F.φ m (F.Q.f i x)
  let u:=F.traceAt i
  have hg(r:ℤ)(hr:r∈F.I i):MemLp (g r) 2 μ:=
    (actualProduct_sphereLip_trace_memLp (F.Q.hM i) (F.Q.hc i) (F.hχ i r hr)).smul_measure ENNReal.ofReal_ne_top
  have hu(r:ℤ)(hr:r∈F.I i)(m:ℝ)(hm:m∈F.J):MemLp (u r m) 2 μ:=by
    let j:F.Index i:=(⟨r,hr⟩,⟨m,hm⟩)
    have he:u r m=F.traceDerivative i j:=F.traceAt_eq i j.1 j.2
    rw [he]
    exact (actualSampling_trace_memLp (F.Q.hM i) (F.data i j)).smul_measure ENNReal.ofReal_ne_top
  have hφ(m:ℝ)(hm:m∈F.J):Measurable (φ m):=
    ((F.φ_smooth m hm).continuous.comp (F.Q.hf i).continuous).measurable
  have h:=actualSpatial_profile_trace_error μ (F.I i) F.J φ g u hφ
    (fun x=>F.square_list (F.Q.f i x)) hg hu
  have he₁:F.traceCut i=∑r∈F.I i,∑m∈F.J,∫x,φ m x*⟪g r x,u r m x⟫_ℝ∂μ:=by
    rw [←F.index_sum i (fun r m=>∫x,φ m x*⟪g r x,u r m x⟫_ℝ∂μ)]
    unfold traceCut
    apply sum_congr rfl
    intro j _
    rw [show u j.1.val j.2.val=F.traceDerivative i j from F.traceAt_eq i j.1 j.2]
  have he₂:(∑j:F.Index i,∫x,‖F.traceDerivative i j x‖^2∂μ)=
      ∑r∈F.I i,∑m∈F.J,∫x,‖u r m x‖^2∂μ:=by
    rw [←F.index_sum i (fun r m=>∫x,‖u r m x‖^2∂μ)]
    apply sum_congr rfl
    intro j _
    rw [show u j.1.val j.2.val=F.traceDerivative i j from F.traceAt_eq i j.1 j.2]
  rw [he₁,he₂]
  exact h
end ActualSamplingFixedFamily

/-- Actual selected trace and value bound with the exact same
normalization and radius/profile product indexing as the final sampling
family. Only the independently proved angular supersum is an input. -/
theorem actualSamplingFrame_trace_value
    {P:SelectedPhysicalData M hM}{hn:2≤n}(T:ActualSelectedSamplingFrame P hn)
    (μ:Measure G₀)[IsHaarMeasure μ][IsProbabilityMeasure μ]
    {a:S}(ν:Measure (orthogonalStabilizer (a:V)))[IsHaarMeasure ν][IsProbabilityMeasure ν]
    {w:V}(D:ActualSelectedSamplingKernelData T μ ν w)
    {CA:ℝ}(hCA:0≤CA):
    ∃δ C:ℝ,0<δ∧0<C∧∀(b:ℝ)(hb:0<b)(hbb:b≤D.b₀),b<δ→
      ∀(B:ℕ→ℤ→ℝ)(eA:ℕ→ℝ),(∀i,0≤eA i)→Tendsto eA atTop (𝓝 0)→
      (∀ᶠ i in atTop,
        let Q:=P.filtered (show 0<n by omega)
        (∀j∈T.F.I i,0≤B i j∧∀t,0<t→t≤b*T.F.r i j→
          (ENNReal.ofReal (P.κ i)*roundVolume n univ)^2*ENNReal.ofReal
          (angularScaleSharpIntegral μ ν w t (sphericalSurfaceMeasure (Q.M i))
            (fun x:S=>T.F.A i j x.val) (physicalSurfaceNormal (Q.M i) (Q.c i)))≤ENNReal.ofReal (B i j))∧
        (∑j∈T.F.I i,B i j)≤(CA*b+eA i)*P.σ i)→
      ∀(J:Finset ℝ)(φ:ℝ→ℝ→ℝ)
      (hφ:∀m∈J,ContDiff ℝ ∞ (φ m)∧HasCompactSupport (φ m)∧∀u,0≤φ m u)
      (hSq:∀u,∑m∈J,φ m u^2≤1),
      let F:=D.family b hb hbb J φ hφ hSq
      ∃e:ℕ→ℝ,(∀i,0≤e i)∧Tendsto e atTop (𝓝 0)∧∀ᶠ i in atTop,
        Real.sqrt (∑j:F.Index i,∫x,‖F.traceDerivative i j x‖^2∂F.Q.area i)≤C*b+e i ∧
        ∀j∈F.I i,∀x∈unitSphere n,Real.sqrt (∑m∈F.J,(F.coefficientAt i j m x)^2)≤C*b:=by
  obtain ⟨δ,C,hδ,hC,hBound⟩:=profileFrame_trace_and_value T a w D.hw D.haw μ ν hCA
  refine ⟨δ,C,hδ,hC,?_⟩
  intro b hb hbb hbδ B eA heA0 heA hBE J φ hφ hSq
  let F:=D.family b hb hbb J φ hφ hSq
  obtain ⟨e,he0,he,hE⟩:=hBound hb hbδ B eA heA0 heA hBE (fun j:↥J=>φ j)
    (fun j=>(hφ j j.property).1) (fun j=>(hφ j j.property).2.1)
    (fun u=>(Finset.sum_coe_sort J (fun m=>φ m u^2)).le.trans (hSq u))
  refine ⟨e,he0,he,?_⟩
  filter_upwards [hE] with i hi
  constructor
  · rw [Fintype.sum_prod_type]
    have hS(r:↥(F.I i)):(∑m:↥F.J,∫x,‖F.traceDerivative i (r,m) x‖^2∂F.Q.area i)=
        ∑m:↥J,∫x,‖(-P.κ i/(P.σ i*W))•actualCompactLipTrace (F.Q.M i) (F.Q.c i)
          (sphericalRadialAreaRatio V n) (b*T.F.r i r.val) (shortHaarKernel μ ν w (b*T.F.r i r.val))
          (fun y=>T.F.chi i r.val y*φ m (F.Q.f i y))
          (intrinsicTraceGradient (F.Q.M i) (fun y=>T.F.chi i r.val y*φ m (F.Q.f i y))) x‖^2∂F.Q.area i:=by
      apply sum_congr rfl
      intro m _
      unfold ActualSamplingFixedFamily.traceDerivative actualSamplingCompactTrace
      change (∫x,‖(-(P.κ i/(P.σ i*W)))•actualCompactLipTrace (F.Q.M i) (F.Q.c i)
          (sphericalRadialAreaRatio V n) (b*T.F.r i r.val) (shortHaarKernel μ ν w (b*T.F.r i r.val))
          (fun y=>T.F.chi i r.val y*φ m (F.Q.f i y))
          (intrinsicTraceGradient (F.Q.M i) (fun y=>T.F.chi i r.val y*φ m (F.Q.f i y))) x‖^2∂F.Q.area i)=_
      rw [neg_div]
    have hAll:(∑r:↥(F.I i),∑m:↥F.J,∫x,‖F.traceDerivative i (r,m) x‖^2∂F.Q.area i)=
        ∑r∈T.F.I i,∑m:↥J,∫x,‖(-P.κ i/(P.σ i*W))•actualCompactLipTrace (F.Q.M i) (F.Q.c i)
          (sphericalRadialAreaRatio V n) (b*T.F.r i r) (shortHaarKernel μ ν w (b*T.F.r i r))
          (fun y=>T.F.chi i r y*φ m (F.Q.f i y))
          (intrinsicTraceGradient (F.Q.M i) (fun y=>T.F.chi i r y*φ m (F.Q.f i y))) x‖^2∂F.Q.area i:=by
      calc
        _=∑r:↥(F.I i),∑m:↥J,∫x,‖(-P.κ i/(P.σ i*W))•actualCompactLipTrace (F.Q.M i) (F.Q.c i)
          (sphericalRadialAreaRatio V n) (b*T.F.r i r.val) (shortHaarKernel μ ν w (b*T.F.r i r.val))
          (fun y=>T.F.chi i r.val y*φ m (F.Q.f i y))
          (intrinsicTraceGradient (F.Q.M i) (fun y=>T.F.chi i r.val y*φ m (F.Q.f i y))) x‖^2∂F.Q.area i:=sum_congr rfl (fun r _=>hS r)
        _=_:=Finset.sum_coe_sort (T.F.I i) (fun r:ℤ=>∑m:↥J,∫x,‖(-P.κ i/(P.σ i*W))•actualCompactLipTrace (F.Q.M i) (F.Q.c i)
          (sphericalRadialAreaRatio V n) (b*T.F.r i r) (shortHaarKernel μ ν w (b*T.F.r i r))
          (fun y=>T.F.chi i r y*φ m (F.Q.f i y))
          (intrinsicTraceGradient (F.Q.M i) (fun y=>T.F.chi i r y*φ m (F.Q.f i y))) x‖^2∂F.Q.area i)
    rw [hAll]
    exact hi.1
  · intro j hj x hx
    have hEq(m:↥J):F.coefficientAt i j m.val x=
        (-P.κ i/(P.σ i*W))*wedgeActualPotential (F.Q.M i) (sphericalRadialAreaRatio V n)
          (b*T.F.r i j) (shortHaarKernel μ ν w (b*T.F.r i j)) (fun y=>T.F.chi i j y*φ m (F.Q.f i y)) x:=by
      rw [show F.coefficientAt i j m.val=F.coefficient i (⟨j,hj⟩,m) from F.coefficientAt_eq i ⟨j,hj⟩ m]
      unfold ActualSamplingFixedFamily.coefficient actualSamplingCompactCoefficient
      change -(P.κ i/(P.σ i*W))*_ =_
      rw [neg_div]
      rfl
    have hAll:(∑m∈F.J,(F.coefficientAt i j m x)^2)=
        ∑m:↥J,((-P.κ i/(P.σ i*W))*wedgeActualPotential (F.Q.M i) (sphericalRadialAreaRatio V n)
          (b*T.F.r i j) (shortHaarKernel μ ν w (b*T.F.r i j)) (fun y=>T.F.chi i j y*φ m (F.Q.f i y)) x)^2:=by
      calc
        _=∑m:↥F.J,(F.coefficientAt i j m.val x)^2:=(Finset.sum_coe_sort F.J (fun m=>(F.coefficientAt i j m x)^2)).symm
        _=_:=sum_congr rfl (fun m _=>congrArg (fun z:ℝ=>z^2) (hEq m))
    rw [hAll]
    exact hi.2 j hj x hx

end YauGap.Limit
