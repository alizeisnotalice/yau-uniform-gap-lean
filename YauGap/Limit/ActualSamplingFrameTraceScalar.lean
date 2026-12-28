module
public import YauGap.Limit.ActualSamplingFrameTrace

@[expose] public noncomputable section
open Finset MeasureTheory MeasureTheory.Measure Set Filter Function Metric
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal BigOperators
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent YauGap.Sampling YauGap.Normalization
namespace YauGap.Limit
variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G₀" => orthogonalStabilizer (0:V)

set_option maxHeartbeats 3500000
/-- The actual second/third scalar error and size bound. The size
constant for the mainpair may depend on the fixed list, but neither
leading scalar error constant does. -/
theorem actualSamplingFrame_trace_scalar
    {P:SelectedPhysicalData M hM}{hn:2≤n}(T:ActualSelectedSamplingFrame P hn)
    {μ:Measure G₀}{a:S}{ν:Measure (orthogonalStabilizer (a:V))}{w:V}
    (D:ActualSelectedSamplingKernelData T μ ν w):
    ∃Ctrace Cpot:ℝ,0≤Ctrace∧0≤Cpot∧
      ∀(b:ℝ)(hb:0<b)(hbb:b≤D.b₀)
      (J:Finset ℝ)(φ:ℝ→ℝ→ℝ)
      (hφ:∀m∈J,ContDiff ℝ ∞ (φ m)∧HasCompactSupport (φ m)∧∀u,0≤φ m u)
      (hSq:∀u,∑m∈J,φ m u^2≤1),
      let F:=D.family b hb hbb J φ hφ hSq
      ∀{C:ℝ}(hC:0≤C)(e:ℕ→ℝ),(∀i,0≤e i)→Tendsto e atTop (𝓝 0)→
      (∀ᶠ i in atTop,
        Real.sqrt (∑j:F.Index i,∫x,‖F.traceDerivative i j x‖^2∂F.Q.area i)≤C*b+e i ∧
        ∀j∈F.I i,∀x∈unitSphere n,Real.sqrt (∑m∈F.J,(F.coefficientAt i j m x)^2)≤C*b)→
      (∀ᶠ i in atTop,|F.traceCut i|≤(Ctrace*C)*b+Ctrace*e i)∧
      (∀ᶠ i in atTop,|F.scalarPair i|≤(Cpot*C)*b)∧
      (∀ᶠ i in atTop,∑j:F.Index i,∫x,‖F.traceDerivative i j x‖^2∂F.Q.area i≤(C*b+1)^2)∧
      ∃B:ℝ,0≤B∧∀i,∀j:F.Index i,∀x∈F.Q.M i,F.χ i j.1 x≠0→|F.coefficient i j x|≤B:=by
  let T':=projectorVariable_frameContact T
  obtain ⟨A,hA,hMass⟩:=T.F.actualSpatial_family_mass T.Kpos T.δpos T.Bnonneg T.Lcpos
  obtain ⟨W,hW,hEnergy⟩:=T'.actualSpatial_contact_family_energy hn T.a_pos T.Kpos T.δpos
    T.cap_pos T.εpos T.Lcpos (by linarith [T.Λone]) T.Bnonneg
  refine ⟨Real.sqrt W,A,Real.sqrt_nonneg _,hA.le,?_⟩
  intro b hb hbb J φ hφ hSq F C hC e he0 he hBound
  refine ⟨?_,?_,?_,?_⟩
  · filter_upwards [hBound,eventually_ge_atTop T.G.N] with i hi hN
    have hEnergy' : (∑r∈F.I i,∫x,‖intrinsicTraceGradient (F.Q.M i) (F.χ i r) x‖^2∂F.Q.area i)≤W:=
      (hEnergy i hN).2.1
    calc
      _≤_:=F.trace_cut_bound i
      _≤Real.sqrt W*(C*b+e i):=mul_le_mul (Real.sqrt_le_sqrt hEnergy') hi.1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _=_:=by ring
  · filter_upwards [hBound,hMass] with i hi hMi
    have h:=F.scalar_pair_bound i hC hMi.1 (fun r hr=> (F.Q.area_ae_sphere i).mono fun x hx=>hi.2 r hr x hx)
    exact h.trans_eq (by change C*b*A=A*C*b;ring)
  · have he1:∀ᶠ i in atTop,e i≤1:=(he.eventually (Iio_mem_nhds (by norm_num: (0:ℝ)<1))).mono (fun _ h=>h.le)
    filter_upwards [he1,hBound] with i hei hi
    let E:=∑j:F.Index i,∫x,‖F.traceDerivative i j x‖^2∂F.Q.area i
    have hE:0≤E:=sum_nonneg fun j _=>integral_nonneg fun x=>sq_nonneg _
    have hL:Real.sqrt E≤C*b+1:=hi.1.trans (add_le_add le_rfl hei)
    change E≤(C*b+1)^2
    rw [←Real.sq_sqrt hE]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hL _
  · apply F.all_size_of_eventual (mul_nonneg hC hb.le)
    filter_upwards [hBound] with i hi j x hx _
    have hS:x∈unitSphere n:=(F.Q.hM i).2.2.1 x hx
    have h:=hi.2 j.1 j.1.property x hS
    have hSingle:(F.coefficient i j x)^2≤∑m∈F.J,(F.coefficientAt i j.1 m x)^2:=by
      rw [←show F.coefficientAt i j.1.val j.2.val x=F.coefficient i j x from congrFun (F.coefficientAt_eq i j.1 j.2) x]
      exact single_le_sum (f:=fun m:ℝ=>(F.coefficientAt i j.1 m x)^2) (fun m _=>sq_nonneg _) j.2.property
    have hSquare:|F.coefficient i j x|≤Real.sqrt (∑m∈F.J,(F.coefficientAt i j.1 m x)^2):=by
      rw [←Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hSingle
    exact hSquare.trans h

end YauGap.Limit
