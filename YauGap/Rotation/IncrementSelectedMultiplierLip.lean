module
public import YauGap.Rotation.IncrementSelectedNormalized
public import YauGap.Rotation.ProjectorVariableActualSpatialMultiplier

@[expose] public noncomputable section
open Filter Set Function Metric MeasureTheory Finset
open scoped Topology ContDiff InnerProductSpace MeasureTheory BigOperators ENNReal NNReal
open YauGap.Geometry YauGap.Hodge YauGap.Separation YauGap.Harmonic YauGap.Sampling YauGap.Limit YauGap.Normalization YauGap.Resolvent YauGap.Spectral
namespace YauGap.Rotation

/-- Bounded globally Lipschitz extension of the reciprocal on the
actual positive profile band. -/
theorem increment_clamped_inverse_lip:
    LipschitzWith (16:ℝ≥0) (fun x:ℝ=>(max (1/4:ℝ) x)⁻¹):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let X:=max (1/4:ℝ) x
  let Y:=max (1/4:ℝ) y
  have hX:0<X:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hY:0<Y:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hXY:(1/16:ℝ)≤X*Y:=by
    have h:=mul_le_mul (le_max_left (1/4:ℝ) x) (le_max_left (1/4:ℝ) y) (by norm_num) hX.le
    norm_num at h
    exact h
  have hLip:|Y-X|≤|y-x|:=by
    have h:=((LipschitzWith.id : LipschitzWith 1 (id:ℝ→ℝ)).max_const (1/4:ℝ)).dist_le_mul y x
    simpa [X,Y,Real.dist_eq,max_comm] using h
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_ofNat]
  change |X⁻¹-Y⁻¹|≤16*|x-y|
  rw [show X⁻¹-Y⁻¹=(Y-X)/(X*Y) by field_simp [hX.ne',hY.ne'] <;> ring,abs_div,abs_of_pos (mul_pos hX hY)]
  apply (div_le_iff₀ (mul_pos hX hY)).2
  rw [abs_sub_comm x y]
  have h:=mul_le_mul_of_nonneg_left hXY (show 0≤16*|y-x| by positivity)
  linarith [show 16 * |y-x| * (1/16:ℝ)=|y-x| by ring]

theorem increment_profile_quotient_lip (Φ:ℝ→ℝ){L:ℝ≥0}(hΦ:LipschitzWith L Φ)(hBound:∀t,|Φ t|≤1):
    (∀t,|Φ t/max (1/4:ℝ) t|≤4) ∧ LipschitzWith (16+4*L) (fun t=>Φ t/max (1/4:ℝ) t):=by
  have hInv(t:ℝ):|(max (1/4:ℝ) t)⁻¹|≤4:=by
    have h:0<max (1/4:ℝ) t:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    rw [abs_of_pos (inv_pos.mpr h)]
    apply (inv_le_comm₀ h (by norm_num:0<(4:ℝ))).2
    norm_num
  constructor
  · intro t
    rw [div_eq_mul_inv,abs_mul]
    exact (mul_le_mul (hBound t) (hInv t) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    let dx:ℝ:=(max (1/4:ℝ) x)⁻¹
    let dy:ℝ:=(max (1/4:ℝ) y)⁻¹
    change |Φ x*dx-Φ y*dy|≤_
    rw [show Φ x*dx-Φ y*dy=Φ x*(dx-dy)+(Φ x-Φ y)*dy by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have hD:|dx-dy|≤16*dist x y:=by
      simpa only [dx,dy,Real.dist_eq,NNReal.coe_ofNat] using increment_clamped_inverse_lip.dist_le_mul x y
    have hF:|Φ x-Φ y|≤(L:ℝ)*dist x y:=by simpa only [Real.dist_eq] using hΦ.dist_le_mul x y
    have h1:=mul_le_mul (hBound x) hD (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
    have h2:=mul_le_mul hF (hInv y) (abs_nonneg _) (by positivity : 0≤(L:ℝ)*dist x y)
    refine (add_le_add h1 h2).trans_eq ?_
    push_cast
    ring

variable {n:ℕ}{M:ℕ→Set (LocalAmbient n)}{hM:∀i,Hypersurface (M i)}{P:SelectedPhysicalData M hM}{hn:2≤n}

/-- Exact uniform derivative bound for actual profile multipliers. The
support is the true closed enlarged patch (not an ambient fictive
cutoff); radial derivatives off that patch vanish identically. -/
theorem increment_selected_multiplier_derivative (T:ActualSelectedSamplingFrame P hn)
    (Φ:ℝ→ℝ){L:ℝ≥0}(hΦ:LipschitzWith L Φ)(hBound:∀t,|Φ t|≤1):
    ∃ C:ℝ,0<C∧∀i j,j∈T.F.I i→∀q∈unitSphere n,
      let ξ:=incrementActualProfileMultiplier T.F i j Φ
      T.F.r i j*‖gradient (radialExtension ξ) q‖≤C ∧
      ∀d:ℝ,q∉projectorVariable_spatialS T d i j→gradient (radialExtension ξ) q=0:=by
  obtain ⟨hb,hLip⟩:=increment_profile_quotient_lip Φ hΦ hBound
  obtain ⟨C,hC,hActual⟩:=projectorVariable_spatial_multiplier_lip T (fun t=>Φ t/max (1/4:ℝ) t)
    (by norm_num) hb hLip
  refine ⟨2*C,by positivity,?_⟩
  intro i j hj q hq ξ
  obtain ⟨hL,_,hSupp⟩:=hActual i j hj
  have hr:0<T.F.r i j:=(T.F.scale i j hj).1
  have hEq:ξ=fun x=>T.F.chi i j x*(Φ (((P.filtered (show 0<n by omega)).B i).value x)/max (1/4:ℝ) (((P.filtered (show 0<n by omega)).B i).value x)):=by
    funext x;unfold ξ incrementActualProfileMultiplier;ring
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
    have hS:IsClosed (projectorVariable_spatialS T d i j):=isClosed_cthickening
    have hOffR:radialRetraction q∈(projectorVariable_spatialS T d i j)ᶜ:=by rw [radialRetraction_eq_self_of_norm_eq_one hq];exact hOff
    have hLoc:∀ᶠ y in 𝓝 q,radialRetraction y∈(projectorVariable_spatialS T d i j)ᶜ:=
      (contDiffAt_radialRetraction (k:=1) hq0).continuousAt.tendsto.eventually (hS.isOpen_compl.mem_nhds hOffR)
    have hLoc':radialExtension ξ=ᶠ[𝓝 q](fun _=>0):=by
      filter_upwards [hLoc,eventually_ne_nhds hq0] with y hy hy0
      have hyS:radialRetraction y∈unitSphere n:=norm_radialRetraction hy0
      have hyOff:radialRetraction y∉projectorVariable_spatialActive T i j:=fun h=>hy (self_subset_cthickening _ h)
      change ξ (radialRetraction y)=0
      rw [hEq];exact hSupp _ hyS hyOff
    unfold gradient
    rw [hLoc'.fderiv_eq]
    exact gradient_const q 0

end YauGap.Rotation
