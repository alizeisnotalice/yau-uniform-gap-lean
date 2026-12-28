module
public import YauGap.Hodge.ActualProductTestLipTraceUniform
public import YauGap.Hodge.ActualProductTestTraceAffine

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap Real
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The true compact potential of a Lipschitz source, using the very
same regularized scalar for wall and sphere-volume approximation.
Its actual wall derivative is the canonical transported integrated
remainder, with the genuine intrinsic derivative of the source. -/
theorem actualProduct_lip_potential_trace_data {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {c:Round n→Bool}(hc:GlobalSides (wall M) c)
    {weight t D E₀:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤π/2)
    (hD:0≤D)(hE:0≤E₀)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E₀/l^n)
    {G:V→ℝ}(hG:Continuous G)(P:ActualProductScalarData M G):
    Nonempty (ActualProductTraceData M (wedgeActualPotential M weight t k G)
      (actualCompactLipTrace M c weight t k G (intrinsicTraceGradient M G))):=by
  let F:=surfaceRegularizedPotential M weight t k G
  let U:=wedgeActualPotential M weight t k G
  have hF (j:ℕ):ContDiff ℝ 1 (F j):=(actualProduct_regularized_continuous_charge hM hw ht htπ hI hG j).1
  have hU:ContinuousOn U (unitSphere n):=actualProduct_potential_continuous hM hn hw ht htπ hD hI hK hG
  have hUnif:=actualProduct_regularized_uniform_continuous hM hn hw ht htπ hD hI hK hG
  obtain ⟨C,hC⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn hU
  obtain ⟨N,hN⟩:=eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.mp hUnif 1 zero_lt_one)
  obtain ⟨A,hAm,hAp,hA0,hA⟩:=actualProduct_continuous_potential_majorant hM hn hw ht htπ hD hE hI hK hKd hG
  obtain ⟨T,hT,hTbd⟩:=actualProduct_lip_trace_uniform hM hn hc hw ht htπ hD hE hI hK hKd hG P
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
    exact h1.trans (by linarith [hTbd (j+N) x hx])
  · filter_upwards[(ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet)] with x hx
    change Tendsto (fun j=>surfaceGradient M (g j) x) atTop _
    have hUL:=(actualProduct_lip_trace_pointwise hM hn hc hw ht htπ hD hE hI hK hKd hG P hx).comp (tendsto_add_atTop_nat N)
    have hErr:Tendsto (fun j=>surfaceGradient M (g j) x-surfaceGradient M (F (j+N)) x) atTop (𝓝 0):=by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact squeeze_zero (fun _=>norm_nonneg _) (fun j=>hTerror j x hx)
        (by simpa only[mul_zero] using actualProduct_inverse_tendsto_zero.const_mul 2)
    have h:=hErr.add hUL
    simpa only[Function.comp_def,F,sub_add_cancel,zero_add] using h


end YauGap.Hodge
