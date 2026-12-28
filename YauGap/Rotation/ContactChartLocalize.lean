module
public import YauGap.Rotation.ContactCutoffMollify
public import YauGap.Limit.JumpTestPartition

/-! Localization of the actual contact distribution on an entire regular
chart. All values and derivatives are those of the real logarithmic
minimum on that chart; local Lipschitz representatives are used only
inside their true neighborhoods. -/
@[expose] public noncomputable section
open Set Filter Function MeasureTheory YauGap Geometry Metric Matrix
open scoped Topology ContDiff BigOperators NNReal Matrix
namespace YauGap.Rotation
variable {n:ℕ} {M M':Set (E (n+2))} {v:E (n+2)→ℝ} {L:ℝ}
 {O W:Set (E n)} {X:E n→E (n+2)}

def contactChartLog (M:Set (E (n+2))) (v:E (n+2)→ℝ) (L:ℝ) (X:E n→E (n+2)) (x:E n) : ℝ :=
  Real.log (Contacts.distance M v L (X x))

def contactChartRHS (X:E n→E (n+2)) (u ψ:E n→ℝ) (L C₃:ℝ) (x:E n) : ℝ :=
  ψ x*Area.jacobian X x*(1+2*L*C₃-Contacts.contactCoercivity n L*Contacts.contactGradientSq X x u)

theorem metricFlux_local_eq {A:E n→Matrix (Fin n) (Fin n) ℝ} {u u' ψ:E n→ℝ}
    (hEq:∀ x∈tsupport ψ,u=ᶠ[𝓝 x]u') : metricFlux A ψ u=metricFlux A ψ u' := by
  funext x
  by_cases hx:x∈tsupport ψ
  · unfold metricFlux coordD
    simp_rw [(hEq x hx).fderiv_eq]
  · have h0:fderiv ℝ ψ x=0:=fderiv_of_notMem_tsupport ℝ hx
    simp [metricFlux,coordD,h0]

theorem contactChartRHS_local_eq {u u' ψ:E n→ℝ} (hEq:∀ x∈tsupport ψ,u=ᶠ[𝓝 x]u') (L C₃:ℝ) :
    contactChartRHS X u ψ L C₃=contactChartRHS X u' ψ L C₃ := by
  funext x
  by_cases hx:x∈tsupport ψ
  · unfold contactChartRHS Contacts.contactGradientSq
    rw [(hEq x hx).fderiv_eq]
  · have h0:ψ x=0:=notMem_support.mp fun h=>hx (subset_tsupport _ h)
    simp [contactChartRHS,h0]

theorem metricFlux_finset_sum {A:E n→Matrix (Fin n) (Fin n) ℝ} {u:E n→ℝ}
    {ι:Type*} (I:Finset ι) (ψ:ι→E n→ℝ) (hψ:∀ i,ContDiff ℝ ∞ (ψ i)) :
    metricFlux A (fun x=>∑ i∈I,ψ i x) u=fun x=>∑ i∈I,metricFlux A (ψ i) u x := by
  funext x
  have HD:HasFDerivAt (fun y=>∑ i∈I,ψ i y) (∑ i∈I,fderiv ℝ (ψ i) x) x :=
    HasFDerivAt.fun_sum fun i _=>((hψ i).differentiable (by simp) x).hasFDerivAt
  unfold metricFlux coordD
  rw [HD.fderiv]
  have h (i:Fin n): (∑ a∈I,fderiv ℝ (ψ a) x) (coordinateVector i)=
      ∑ a∈I,fderiv ℝ (ψ a) x (coordinateVector i):=
    _root_.map_sum (ContinuousLinearMap.apply ℝ ℝ (coordinateVector i)) _ _
  simp_rw [h,Finset.sum_mul,Finset.mul_sum]
  calc
    _=∑ j:Fin n,∑ a∈I,∑ i:Fin n,
        fderiv ℝ u x (coordinateVector j)*(fderiv ℝ (ψ a) x (coordinateVector i)*A x i j):=by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _=_:=Finset.sum_comm

theorem contactChartRHS_finset_sum {u:E n→ℝ} {ι:Type*} (I:Finset ι) (ψ:ι→E n→ℝ) (L C₃:ℝ) :
    contactChartRHS X u (fun x=>∑ i∈I,ψ i x) L C₃=
      fun x=>∑ i∈I,contactChartRHS X u (ψ i) L C₃ x := by
  funext x
  simp only [contactChartRHS,Finset.sum_mul]

/-- True chartwise distribution on every compact test in the ambient
admissibility region; no globally Lipschitz representative of the
logarithm is needed. -/
theorem contactChartWeak_all (hM:Hypersurface M) (hM':Hypersurface M') (hn:0<n)
    (hv:ContinuousOn v M) (hBounds:∀ y∈M,0≤v y∧v y≤1)
    (hne:(Contacts.competitors M v).Nonempty) {C₃:ℝ} (hL:0<L) (hC:0≤C₃)
    (hSmooth:∀ (V:Set (E n)) (Y:E n→E (n+2)),Patch M V Y→
      ∀ b∈V,0<v (Y b)→ContDiffAt ℝ ∞ (v∘Y) b)
    (hLap:∀ (V:Set (E n)) (Y:E n→E (n+2)),Patch M V Y→
      ∀ b∈V,0<v (Y b)→ -C₃≤localLaplacian Y (v∘Y) b)
    (hX:Patch M' O X) (hWO:W⊆O)
    (hD:∀ a∈W,0<Contacts.distance M v L (X a))
    (hContacts:∀ x∈W,∃ y∈M,1/4<v y ∧
          Contacts.distance M v L (X x)=Contacts.cost v L (X x) y ∧ dist (X x) y≤1)
    {ψ:E n→ℝ} (hψ:ContDiff ℝ ∞ ψ) (hc:HasCompactSupport ψ)
    (hs:tsupport ψ⊆W) (hψ0:∀ x,0≤ψ x) :
    let u:=contactChartLog M v L X
    Integrable (metricFlux (chartMetricDensity X) ψ u) volume ∧
    Integrable (contactChartRHS X u ψ L C₃) volume ∧
    -(∫ x,metricFlux (chartMetricDensity X) ψ u x)≤
          ∫ x,contactChartRHS X u ψ L C₃ x := by
  let u:=contactChartLog M v L X
  let A:=chartMetricDensity X
  have hLocal (a:W):∃ r>0,∃ K:ℝ≥0,∃ g:E n→ℝ,LipschitzWith K g ∧ closedBall a.1 r⊆O ∧
      EqOn g u (closedBall a.1 r) ∧
      ∀ φ:E n→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
        tsupport φ⊆ball a.1 (r/2)→(∀ x,0≤φ x)→
        (∀ x∈tsupport φ,∃ y∈M,1/4<v y ∧
          Contacts.distance M v L (X x)=Contacts.cost v L (X x) y ∧ dist (X x) y≤1) →
        -(∫ x,metricFlux A φ g x)≤∫ x,contactChartRHS X g φ L C₃ x :=
    contactChartWeak hM hM' hn hv hBounds hne hL hC hSmooth hLap hX (hWO a.2) (hD _ a.2)
  choose r hr K g hg hBO hEq hRec using hLocal
  let U (a:W):Set (E n):=ball a.1 (r a/2)
  have hcover:tsupport ψ⊆⋃ a:W,U a:=by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hs hx⟩,?_⟩
    exact mem_ball_self (div_pos (hr _) (by norm_num))
  obtain ⟨I,φ,hφsum,hφ,hφ0⟩:=Limit.exists_finite_smooth_test_partition (U:=U)
    (fun _=>isOpen_ball) hψ hc hcover
  have hi (a:W):Integrable (metricFlux A (φ a) u) volume ∧
      Integrable (contactChartRHS X u (φ a) L C₃) volume ∧
      -(∫ x,metricFlux A (φ a) u x)≤∫ x,contactChartRHS X u (φ a) L C₃ x := by
    have hS:tsupport (φ a)⊆O := fun x hx=>hWO (hs ((hφ a).2.2 hx).2)
    have hLocalEq:∀ x∈tsupport (φ a),g a=ᶠ[𝓝 x]u:=by
      intro x hx
      have hxB:x∈ball a.1 (r a):=(ball_subset_ball (by linarith [hr a])) ((hφ a).2.2 hx).1
      have hN:∀ᶠ z in 𝓝 x,z∈ball a.1 (r a):=isOpen_ball.mem_nhds hxB
      exact hN.mono fun z hz=>hEq a (ball_subset_closedBall hz)
    rw [←metricFlux_local_eq hLocalEq,← contactChartRHS_local_eq hLocalEq L C₃]
    refine ⟨metricFlux_integrable hX.1
      (fun x hx i j=>chartMetricDensity_smoothAt hX hx i j)
      (hφ a).1 hS (hφ a).2.1 (hg a),?_,?_⟩
    · have hI:Integrable (fun x=>φ a x*Area.jacobian X x) volume:=
        (compactTest_mul_smooth hX.1 (hφ a).1 hS (fun x hx=>Green.smooth_jacobian hX hx)).continuous.integrable_of_hasCompactSupport (hφ a).2.1.mul_right
      have hE:=chart_contactEnergy_integrable (μ:=volume) hX (hφ a).1 hS (hφ a).2.1 (hg a)
      convert (hI.mul_const (1+2*L*C₃)).sub (hE.const_mul (Contacts.contactCoercivity n L)) using 1
      funext x
      unfold contactChartRHS
      change _=(φ a x*Area.jacobian X x)*(1+2*L*C₃)-Contacts.contactCoercivity n L*(φ a x*Area.jacobian X x*Contacts.contactGradientSq X x (g a))
      ring
    · exact hRec a (φ a) (hφ a).1 (hφ a).2.1 ((hφ a).2.2.trans inter_subset_left)
        (fun x=>hφ0 x (hψ0 x) a)
        (fun x hx=>hContacts x (hs ((hφ a).2.2 hx).2))
  have hF:metricFlux A ψ u=fun x=>∑ a∈I,metricFlux A (φ a) u x:=
    (congrArg (fun p=>metricFlux A p u) hφsum).trans (metricFlux_finset_sum I φ (fun a=>(hφ a).1))
  have hR:contactChartRHS X u ψ L C₃=fun x=>∑ a∈I,contactChartRHS X u (φ a) L C₃ x:=
    (congrArg (fun p=>contactChartRHS X u p L C₃) hφsum).trans (contactChartRHS_finset_sum I φ L C₃)
  change Integrable (metricFlux A ψ u) volume ∧ Integrable (contactChartRHS X u ψ L C₃) volume ∧ _
  rw [hF,hR]
  refine ⟨integrable_finsetSum _ (fun a _=>(hi a).1),
    integrable_finsetSum _ (fun a _=>(hi a).2.1),?_⟩
  rw [integral_finsetSum _ (fun a _=>(hi a).1),integral_finsetSum _ (fun a _=>(hi a).2.1),←Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun a _=>(hi a).2.2

end YauGap.Rotation
