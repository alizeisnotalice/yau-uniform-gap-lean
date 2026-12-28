module
public import YauGap.Rotation.IncrementSelectedMultiplierLip
public import YauGap.Rotation.IncrementAngularAMultiplier
public import YauGap.Rotation.IncrementAngularProfileMultiplier
public import YauGap.Rotation.IncrementAngularGeometry

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization YauGap.Resolvent YauGap.Spectral
namespace YauGap.Rotation

variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}{P:SelectedPhysicalData (n:=n) M hM}{hn:2≤n}

/-- Exact uniform derivative bound for actual profile multipliers. The
support is the true closed enlarged patch (not an ambient fictive
cutoff); radial derivatives off that patch vanish identically. -/
theorem angularIncrement_multiplier_derivative (T:ActualSelectedSamplingFrame P hn)
    (Φ:ℝ→ℝ){L:ℝ≥0}(hΦ:LipschitzWith L Φ)(hBound:∀t,|Φ t|≤1):
    ∃ C:ℝ,0<C∧∀i j,j∈T.F.I i→∀q∈unitSphere n,
      let ξ:=angularIncrementActualProfileMultiplier T.F i j Φ
      T.F.r i j*‖gradient (radialExtension ξ) q‖≤C ∧
      ∀d:ℝ,q∉angularIncrement_spatialS T d i j→gradient (radialExtension ξ) q=0:=by
  obtain ⟨hb,hLip⟩:=increment_profile_quotient_lip Φ hΦ hBound
  obtain ⟨C,hC,hActual⟩:=angularA_spatial_multiplier_lip T (fun t=>Φ t/max (1/4:ℝ) t)
    (by norm_num) hb hLip
  refine ⟨2*C,by positivity,?_⟩
  intro i j hj q hq ξ
  obtain ⟨hL,_,hSupp⟩:=hActual i j hj
  have hr:0<T.F.r i j:=(T.F.scale i j hj).1
  have hEq:ξ=fun x=>T.F.A i j x*(Φ (((P.filtered (show 0<n by omega)).B i).value x)/max (1/4:ℝ) (((P.filtered (show 0<n by omega)).B i).value x)):=by
    funext x;unfold ξ angularIncrementActualProfileMultiplier;ring
  have hD:∀y∈unitSphere n,|ξ y-ξ q|≤C/T.F.r i j*dist y q:=by
    intro y hy
    rw [hEq]
    have h:=hL.dist_le_mul y hy q hq
    rw [Real.dist_eq,Real.coe_toNNReal _ (div_nonneg hC.le hr.le)] at h
    exact h
  refine ⟨?_,?_⟩
  · have h:=actualSpatial_radial_gradient_bound hq ξ (div_nonneg hC.le hr.le) hD
    have hh:=mul_le_mul_of_nonneg_left h hr.le
    refine hh.trans_eq ?_
    field_simp [hr.ne'] <;> ring
  · intro d hOff
    have hq0:q≠0:=fun h=>by simp [h] at hq
    have hS:IsClosed (angularIncrement_spatialS T d i j):=isClosed_cthickening
    have hOffR:radialRetraction q∈(angularIncrement_spatialS T d i j)ᶜ:=by rw [radialRetraction_eq_self_of_norm_eq_one hq];exact hOff
    have hLoc:∀ᶠ y in 𝓝 q,radialRetraction y∈(angularIncrement_spatialS T d i j)ᶜ:=
      (contDiffAt_radialRetraction (k:=1) hq0).continuousAt.tendsto.eventually (hS.isOpen_compl.mem_nhds hOffR)
    have hLoc':radialExtension ξ=ᶠ[𝓝 q](fun _=>0):=by
      filter_upwards [hLoc,eventually_ne_nhds hq0] with y hy hy0
      have hyS:radialRetraction y∈unitSphere n:=norm_radialRetraction hy0
      have hyOff:radialRetraction y∉angularIncrement_spatialActive T i j:=fun h=>hy (self_subset_cthickening _ h)
      change ξ (radialRetraction y)=0
      rw [hEq]
      apply hSupp _ hyS
      intro hz
      apply hyOff
      refine ⟨hz.1,?_⟩
      intro hz0
      exact hz.2 (by unfold ActualSpatialCutoffFamily.A;rw[hz0];norm_num)
    unfold gradient
    rw [hLoc'.fderiv_eq]
    exact gradient_const q 0

end YauGap.Rotation
