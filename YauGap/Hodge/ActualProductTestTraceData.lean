module
public import YauGap.Hodge.ActualProductTestContinuousData
public import YauGap.Rotation.SurfaceDivergenceTraceBound
public import YauGap.Hodge.ActualProductTestSphereExtension

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap Real
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Fixed-surface scalar graph with the actual bulk derivative and an
independently identified true weak trace derivative d. -/
structure ActualProductTraceData (M:Set V) (f:V→ℝ) (d:V→V) extends ActualProductWeakCoefficientData M f where
  T:ℝ
  Tnonneg:0≤T
  trace_bound:∀j x,x∈M→‖surfaceGradient M (u j) x‖≤T
  trace_limit:∀ᵐ x∂surfaceMeasure M,Tendsto (fun j=>surfaceGradient M (u j) x) atTop (𝓝 (d x))

theorem actualProduct_surface_from_radial {M:Set V}(hM:Hypersurface M){f:V→ℝ}{x:V}
    (hx:x∈M)(hf:DifferentiableAt ℝ f x):
    surfaceGradient M f x=surfaceTangent M x (gradient (radialExtension f) x):=by
  rw[gradient_radialExtension_eq_sphereProjectedGradient (hM.2.2.1 x hx) hf]
  unfold surfaceGradient sphereProjectedGradient roundProjection
  rw[map_sub,map_smul,surfaceTangent_position_zero hM hx,smul_zero,sub_zero]

theorem actualProduct_surface_deriv_error {M:Set V}(hM:Hypersurface M){f g:V→ℝ}{x:V}
    (hx:x∈M)(hf:DifferentiableAt ℝ f x)(hg:DifferentiableAt ℝ g x):
    ‖surfaceGradient M f x-surfaceGradient M g x‖≤
      ‖gradient (radialExtension f) x-gradient (radialExtension g) x‖:=by
  rw[actualProduct_surface_from_radial hM hx hf,actualProduct_surface_from_radial hM hx hg,←map_sub]
  exact surfaceTangent_norm_le hM hx _

/-- Same exact smooth U approximants on volume and surface, including
the independently verified compact trace derivative. -/
theorem actualProduct_potential_trace_data {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {weight t D E₀:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hE:0≤E₀)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E₀/l^n)
    {G:V→ℝ}(hG:ContDiff ℝ 1 G):
    Nonempty (ActualProductTraceData M (wedgeActualPotential M weight t k G)
      (surfaceKernelTraceGradient M c weight t k G)):=by
  let F:=surfaceRegularizedPotential M weight t k G
  let U:=wedgeActualPotential M weight t k G
  have hF (j:ℕ):ContDiff ℝ 1 (F j):=surfaceRegularizedPotential_contDiff hM hw ht htπ hI hG j
  have hU:ContinuousOn U (unitSphere n):=wedgeActualPotential_continuousOn_sphere hM hn hw ht htπ hD hI hK hG
  have hUnif:=surfaceRegularizedPotential_uniform_sphere hM hn hw ht htπ hD hI hK hG
  obtain ⟨C,hC⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hU
  obtain ⟨N,hN⟩:=eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hUnif 1 zero_lt_one)
  obtain ⟨A,hAm,hAp,hA0,hA⟩:=actualProduct_regularized_potential_majorant hM hn hw ht htπ hD hE hI hK hKd hG
  obtain ⟨κ,hκ,hGrowth⟩:=surfaceDivergence_global_growth hM
  have hRow(x:V):∀s,0<s→s≤t→((surfaceMeasure M).restrict univ) (ball x s)≤ENNReal.ofReal (κ*s^n):=
    fun s hs _=>by rw[Measure.restrict_univ];exact hGrowth x s hs
  have hSupport:∀y∈M,y∉(univ:Set V)→G y=0∧surfaceGradient M G y=0:=by simp
  obtain ⟨T,hT,hTbd⟩:=surfaceRegularizedPotential_uniform_bound hM hn hc hw ht htπ hD hE hκ hI hK hKd hG
    MeasurableSet.univ hSupport (fun x _=>hRow x)
  choose g hGsm hGerr using fun j:ℕ=>actualProduct_C1_smooth_scalar (hF (j+N))
    (ε:=1/(j+1)) (by positivity)
  letI:IsFiniteMeasure (sphereVolume n):=finite_sphereVolume n
  let B:=max C 0+2
  let L(x:V):ℝ:=A x+2
  have hL:MemLp L 2 (sphereVolume n):=hAp.add (memLp_const 2)
  let hBase:ActualProductWeakCoefficientData M U:=by
    refine ⟨g,B,by dsimp[B];positivity,hGsm,?_,L,hL,?_,?_,?_⟩
    · intro j x hx
      have h1:‖F (j+N) x-U x‖≤1:=by
        have h:=hN (j+N) (by omega) x hx
        simpa only[dist_comm (U x) (F (j+N) x),dist_eq_norm] using (show dist (U x) (F (j+N) x)≤1 from h.le)
      have h2:‖g j x-F (j+N) x‖≤1:=(hGerr j x hx).1.trans (div_le_self (by norm_num) (by norm_num))
      have h3:‖g j x‖≤‖g j x-F (j+N) x‖+‖F (j+N) x-U x‖+‖U x‖:=by
        calc
          _=‖(g j x-F (j+N) x)+(F (j+N) x-U x)+U x‖:=by ring_nf
          _≤‖(g j x-F (j+N) x)+(F (j+N) x-U x)‖+‖U x‖:=norm_add_le _ _
          _≤_:=add_le_add (norm_add_le _ _) le_rfl
      exact h3.trans ((add_le_add (add_le_add h2 h1) ((hC x hx).trans (le_max_left C 0))).trans_eq (by dsimp[B];ring))
    · intro j
      filter_upwards[hA (j+N),(ae_restrict_mem (isCompact_unitSphere n).measurableSet:
        ∀ᵐ x∂sphereVolume n,x∈unitSphere n)] with x hx hxS
      have h:‖gradient (radialExtension (g j)) x‖≤
        ‖gradient (radialExtension (g j)) x-gradient (radialExtension (F (j+N))) x‖+
        ‖gradient (radialExtension (F (j+N))) x‖:=by
        simpa only[sub_add_cancel] using norm_add_le
          (gradient (radialExtension (g j)) x-gradient (radialExtension (F (j+N))) x)
          (gradient (radialExtension (F (j+N))) x)
      have h2:‖gradient (radialExtension (g j)) x-gradient (radialExtension (F (j+N))) x‖≤2:=
        (hGerr j x hxS).2.trans (by linarith [div_le_self (show 0≤(1:ℝ) by norm_num) (show 1≤(j:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) j])])
      exact h.trans (by dsimp[L];linarith)
    · intro x hx
      have hUL:Tendsto (fun j=>F (j+N) x) atTop (𝓝 (U x)):=
        (hUnif.tendsto_at hx).comp (tendsto_add_atTop_nat N)
      have hErr:Tendsto (fun j=>g j x-F (j+N) x) atTop (𝓝 0):=by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        exact squeeze_zero (fun _=>norm_nonneg _) (fun j=>(hGerr j x hx).1) actualProduct_inverse_tendsto_zero
      have h:=hErr.add hUL
      simpa only[sub_add_cancel,zero_add] using h
    · have hS:∀ᵐ x∂sphereVolume n,‖x‖=1:=ae_restrict_mem (isCompact_unitSphere n).measurableSet
      have hOff:∀ᵐ x∂sphereVolume n,x∉M:=ae_iff.2 (by simpa only[not_not,ofPred_mem_eq] using sphereVolume_interface_null hM)
      filter_upwards[hS,hOff] with x hx hxM
      have he:=actualProduct_regularized_radial_eventuallyEq hM (weight:=weight) (t:=t) (k:=k) G hx hxM
      have hUL:Tendsto (fun j=>gradient (radialExtension (F (j+N))) x) atTop
          (𝓝 (gradient (radialExtension U) x)):=
        (tendsto_const_nhds.congr' (he.mono fun _ h=>h.symm)).comp (tendsto_add_atTop_nat N)
      have hErr:Tendsto (fun j=>gradient (radialExtension (g j)) x-gradient (radialExtension (F (j+N))) x) atTop (𝓝 0):=by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        exact squeeze_zero (fun _=>norm_nonneg _) (fun j=>(hGerr j x hx).2)
          (by simpa only[mul_zero] using actualProduct_inverse_tendsto_zero.const_mul 2)
      have h:=hErr.add hUL
      simpa only[sub_add_cancel,zero_add] using h
  have hTerror(j:ℕ)(x:V)(hx:x∈M):
      ‖surfaceGradient M (g j) x-surfaceGradient M (F (j+N)) x‖≤2*(1/(j+1)):=
    (actualProduct_surface_deriv_error hM hx ((hGsm j).differentiable (by simp) _) ((hF (j+N)).differentiable_one _)).trans
      (hGerr j x (hM.2.2.1 _ hx)).2
  refine ⟨⟨hBase,T+2,by positivity,?_,?_⟩⟩
  · intro j x hx
    change ‖surfaceGradient M (g j) x‖≤T+2
    have h1:‖surfaceGradient M (g j) x‖≤‖surfaceGradient M (g j) x-surfaceGradient M (F (j+N)) x‖+
      ‖surfaceGradient M (F (j+N)) x‖:=by
        simpa only[sub_add_cancel] using (norm_add_le
          (surfaceGradient M (g j) x-surfaceGradient M (F (j+N)) x) (surfaceGradient M (F (j+N)) x))
    have h2:‖surfaceGradient M (g j) x-surfaceGradient M (F (j+N)) x‖≤2:=(hTerror j x hx).trans
      (by linarith [div_le_self (show 0≤(1:ℝ) by norm_num) (show 1≤(j:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) j])])
    exact h1.trans (by linarith [(hTbd (j+N) x hx).2])
  · filter_upwards[(ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)] with x hx
    change Tendsto (fun j=>surfaceGradient M (g j) x) atTop _
    have hUL:=(surfaceKernelTraceGradient_pointwise hM hn hc hw ht htπ hD hE hκ hI hK hKd hx hG
      MeasurableSet.univ hSupport (hRow x)).comp (tendsto_add_atTop_nat N)
    have hErr:Tendsto (fun j=>surfaceGradient M (g j) x-surfaceGradient M (F (j+N)) x) atTop (𝓝 0):=by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _=>norm_nonneg _) (fun j=>hTerror j x hx)
        (by simpa only[mul_zero] using actualProduct_inverse_tendsto_zero.const_mul 2)
    have h:=hErr.add hUL
    simpa only[Function.comp_def,F,sub_add_cancel,zero_add] using h

end YauGap.Hodge
