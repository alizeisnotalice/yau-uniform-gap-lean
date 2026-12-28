module
public import YauGap.Limit.SelectedWiderContactRegion

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Contacts Normalization YauGap.Normal YauGap.Frequency

/-- For a real finite measure, the closed-radius density threshold has
closed graph. This uses actual right continuity of closed-ball mass
and geometric center displacement, not an assumed measurable radius. -/
theorem actual_density_threshold_closed {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    (μ:Measure X)[IsFiniteMeasure μ](n:ℕ)(σ:ℝ):
    IsClosed {q:X×ℝ|ENNReal.ofReal (σ*q.2^(n-1))≤μ (closedBall q.1 q.2)}:=by
  apply IsSeqClosed.isClosed
  intro u z hu hz
  have hR (R:ℝ)(hR:z.2<R):ENNReal.ofReal (σ*z.2^(n-1))≤μ (closedBall z.1 R):=by
    have h1:Tendsto (fun i=>(u i).1) atTop (𝓝 z.1):=continuous_fst.continuousAt.tendsto.comp hz
    have h2:Tendsto (fun i=>(u i).2) atTop (𝓝 z.2):=continuous_snd.continuousAt.tendsto.comp hz
    have hD:Tendsto (fun i=>dist (u i).1 z.1) atTop (𝓝 0):=by
      simpa only[dist_self] using h1.dist (tendsto_const_nhds : Tendsto (fun _ : ℕ => z.1) atTop (𝓝 z.1))
    have hT:Tendsto (fun i=>(u i).2+dist (u i).1 z.1) atTop (𝓝 z.2):=by
      simpa only[add_zero] using h2.add hD
    have hVal:Tendsto (fun i=>ENNReal.ofReal (σ*(u i).2^(n-1))) atTop (𝓝 (ENNReal.ofReal (σ*z.2^(n-1)))):=
      (ENNReal.continuous_ofReal.tendsto _).comp ((h2.pow _).const_mul _)
    apply le_of_tendsto hVal
    filter_upwards[hT.eventually_lt_const hR] with i hi
    exact (hu i).trans ((closedBall_mass_le_after_center_shift μ (u i).1 z.1 (u i).2).trans
      (measure_mono (closedBall_subset_closedBall hi.le)))
  apply ge_of_tendsto (tendsto_measure_closedBall_from_above μ z.1 z.2)
  have hMem:∀ᶠ R in 𝓝[Ioi z.2] z.2,R∈Ioi z.2:=self_mem_nhdsWithin
  exact hMem.mono fun R h=>hR R h

variable {n:ℕ}

/-- The true physical radius has closed sublevel sets on the compact
sphere. Positivity on this one fixed surface allows one compact interval
of critical radii; uncapped attainment follows from closed-ball mass. -/
theorem physicalDensityRadius_closed_sublevel {M:Set (E (n+2))}(hM:Hypersurface M)
    (hn:0<n)(κ:ℝ){σ δ:ℝ}(hσ:0<σ)(hδ:0<δ)(hδ₁:δ≤1)(t:ℝ):
    IsClosed {x∈unitSphere n|physicalDensityRadius M κ σ δ x≤t}:=by
  let μ:=ENNReal.ofReal κ • surfaceMeasure M
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  letI:IsFiniteMeasure μ:=⟨by
    change ENNReal.ofReal κ * surfaceMeasure M univ<⊤
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  obtain ⟨a,ha,hRadius⟩:=physicalDensityRadius_positive hM hn κ hσ hδ hδ₁
  by_cases h:δ≤t
  · have he:{x∈unitSphere n|physicalDensityRadius M κ σ δ x≤t}=unitSphere n:=by
      ext x
      exact ⟨fun hx=>hx.1,fun hx=>⟨hx,(hRadius x hx).2.trans h⟩⟩
    rw[he]
    exact (isCompact_unitSphere n).isClosed
  let F: Set (E (n+2)×ℝ):=(unitSphere n×ˢ Icc a t)∩{q|ENNReal.ofReal (σ*q.2^(n-1))≤μ (closedBall q.1 q.2)}
  have hF:IsCompact F:=
    ((isCompact_unitSphere n).prod isCompact_Icc).inter_right (actual_density_threshold_closed μ n σ)
  have he:{x∈unitSphere n|physicalDensityRadius M κ σ δ x≤t}=Prod.fst '' F:=by
    ext x
    constructor
    · intro hx
      let d:=physicalDensityRadius M κ σ δ x
      have hd:0<d:=ha.trans_le (hRadius x hx.1).1
      have ht:d≤t:=hx.2
      have hc:d<δ:=ht.trans_lt (lt_of_not_ge h)
      have hCrit:=densityRadius_critical_of_lt_cap (μ:=μ) (n:=n) hσ.le hδ.le hd hc
      exact ⟨(x,d),⟨⟨hx.1,(hRadius x hx.1).1,ht⟩,hCrit.2⟩,rfl⟩
    · rintro ⟨⟨z,r⟩,hz,rfl⟩
      have hzS:z∈unitSphere n:=hz.1.1
      have hr:0<r:=ha.trans_le hz.1.2.1
      exact ⟨hzS,(densityRadius_le_of_critical (μ:=μ) (n:=n) hδ.le
        ⟨hr,hz.2⟩).trans hz.1.2.2⟩
  rw[he]
  exact (hF.image continuous_fst).isClosed

/-- A global Borel extension of the exact physical density radius;
its value on the sphere is literally the original definition.
No off-sphere values are used in the oscillation argument. -/
def physicalSphereRadius (M:Set (E (n+2)))(κ σ δ:ℝ):E (n+2)→ℝ:=
  (unitSphere n).indicator (physicalDensityRadius M κ σ δ)

theorem physicalSphereRadius_eq {M:Set (E (n+2))}{κ σ δ:ℝ}{x:E (n+2)}(hx:x∈unitSphere n):
    physicalSphereRadius M κ σ δ x=physicalDensityRadius M κ σ δ x:=
  indicator_of_mem hx _

theorem physicalSphereRadius_measurable {M:Set (E (n+2))}(hM:Hypersurface M)
    (hn:0<n)(κ:ℝ){σ δ:ℝ}(hσ:0<σ)(hδ:0<δ)(hδ₁:δ≤1):
    Measurable (physicalSphereRadius M κ σ δ):=by
  apply measurable_of_Iic
  intro t
  have hC:MeasurableSet {x∈unitSphere n|physicalDensityRadius M κ σ δ x≤t}:=
    (physicalDensityRadius_closed_sublevel hM hn κ hσ hδ hδ₁ t).measurableSet
  by_cases ht:0≤t
  · have he:physicalSphereRadius M κ σ δ ⁻¹' Iic t=
      {x∈unitSphere n|physicalDensityRadius M κ σ δ x≤t}∪(unitSphere n)ᶜ:=by
      ext x
      by_cases hx:x∈unitSphere n
      · have hh:‖x‖=1:=hx
        simp [physicalSphereRadius_eq hx,hx,hh]
      · have hh:¬‖x‖=1:=hx
        simp [physicalSphereRadius,hx,hh,ht]
    rw[he]
    exact hC.union (isCompact_unitSphere n).measurableSet.compl
  · have he:physicalSphereRadius M κ σ δ ⁻¹' Iic t=
      {x∈unitSphere n|physicalDensityRadius M κ σ δ x≤t}:=by
      ext x
      by_cases hx:x∈unitSphere n
      · have hh:‖x‖=1:=hx
        simp [physicalSphereRadius_eq hx,hx,hh]
      · have hh:¬‖x‖=1:=hx
        simp [physicalSphereRadius,hx,hh,ht]
    rwa[he]

end YauGap.Limit
