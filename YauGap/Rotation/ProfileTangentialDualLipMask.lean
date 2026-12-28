module
public import YauGap.Rotation.ProfileTangentialDualSelectedGrowth
public import YauGap.Hodge.ActualProductTestEuclidean
public import YauGap.Hodge.ActualProductTestScalarData

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure Real
open scoped ContDiff ENNReal Topology InnerProductSpace NNReal Classical
namespace YauGap.Rotation
open Geometry Hodge YauGap.Sampling YauGap.Harmonic YauGap.Limit YauGap.Contacts
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Approximation for the *value* multiplier in the far dual test.
Unlike the intrinsic-gradient approximation, a global Lip extension
and positive ambient mollification preserve the true dimension-uniform
Lip bound. The cutoff is one on the original spherical support; its
geometry-dependent derivative multiplies only the arbitrarily small
zero-value error. -/
theorem profileLip_smooth_mask_approx (χ:V→ℝ){K:ℝ≥0}
    (hLip:LipschitzOnWith K χ (unitSphere n)){S:Set V}(hS:IsOpen S)
    (hSsupp:closure {x∈unitSphere n|χ x≠0}⊆S)
    {A:ℝ}(hA:0≤A)(hχ:∀x∈unitSphere n,|χ x|≤A)
    {ε:ℝ}(hε:0<ε):
    ∃ u:V→ℝ,ContDiff ℝ ∞ u∧tsupport u⊆S∧
      (∀x∈unitSphere n,|u x-χ x|≤ε)∧
      (∀x∈unitSphere n,|u x|≤A+1)∧
      (∀x∈unitSphere n,‖fderiv ℝ u x‖≤(K:ℝ)+1):=by
  let C:=closure {x∈unitSphere n|χ x≠0}
  have hC:IsClosed C:=isClosed_closure
  obtain ⟨O,hO,hCO,hOS⟩:=normal_exists_closure_subset hC hS hSsupp
  obtain ⟨ψ,hψ,hψR,hψS,hψOne⟩:=exists_contDiff_support_eq_eq_one_iff (n:=⊤) hO hC hCO
  have hψsupp:tsupport ψ⊆S:=by
    change closure (Function.support ψ)⊆S
    rw [hψS];exact hOS
  have hψ1(x:V)(hx:x∈unitSphere n)(hχ0:χ x≠0):ψ x=1:=(hψOne x).mp (subset_closure ⟨hx,hχ0⟩)
  obtain ⟨B,hB⟩:=(isCompact_unitSphere n).exists_bound_of_continuousOn (hψ.continuous_fderiv (by simp)).continuousOn
  let B₀:=max 0 B
  have hB₀:0≤B₀:=le_max_left _ _
  have hDψ(x:V)(hx:x∈unitSphere n):‖fderiv ℝ ψ x‖≤B₀:=(hB x hx).trans (le_max_right _ _)
  have hz(x:V)(hx:x∈unitSphere n):χ x•fderiv ℝ ψ x=0:=by
    by_cases hχ0:χ x=0
    · simp [hχ0]
    · have hm:IsLocalMax ψ x:=by
        apply Eventually.of_forall
        intro y
        rw [hψ1 x hx hχ0]
        exact (hψR (mem_range_self y)).2
      rw [hm.fderiv_eq_zero,smul_zero]
  obtain ⟨g,hg,hEq⟩:=hLip.extend_real
  let ε₀:=min ε (min 1 (1/(B₀+1)))
  have hε₀:0<ε₀:=lt_min hε (lt_min zero_lt_one (by positivity))
  have hLim:Tendsto (fun j:ℕ=>(K:ℝ)*(1/((j:ℝ)+1))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) : Tendsto (fun j:ℕ=>(1:ℝ)/((j:ℝ)+1)) atTop (𝓝 0)) |>.const_mul (K:ℝ)
  obtain ⟨j,hj⟩:=(hLim.eventually (Iio_mem_nhds hε₀)).exists
  let v:=contactCutoffMollify (volume:Measure V) 1 zero_lt_one j g
  have hv:ContDiff ℝ ∞ v:=contactCutoffMollify_smooth (μ:=volume) zero_lt_one j hg.continuous
  have hErr(x:V)(hx:x∈unitSphere n):|v x-χ x|≤ε₀:=by
    rw [hEq hx]
    exact (actualProduct_mollify_uniform_general (μ:=volume) zero_lt_one j hg x).trans hj.le
  have hDv(x:V):‖fderiv ℝ v x‖≤K:=actualProduct_mollify_derivative_bound (μ:=volume) zero_lt_one j hg x
  let u(x:V):ℝ:=ψ x*v x
  refine ⟨u,hψ.mul hv,?_,?_,?_,?_⟩
  · exact (closure_mono (support_mul_subset_left ψ v)).trans hψsupp
  · intro x hx
    have he:ψ x*χ x=χ x:=by by_cases hh:χ x=0 <;> simp [hh,hψ1 x hx]
    dsimp[u]
    rw [←he,←mul_sub,abs_mul]
    exact (mul_le_mul (by rw [abs_of_nonneg (hψR (mem_range_self x)).1];exact (hψR (mem_range_self x)).2)
      (hErr x hx) (abs_nonneg _) zero_le_one).trans (by dsimp[ε₀];simp)
  · intro x hx
    dsimp[u]
    rw [abs_mul,abs_of_nonneg (hψR (mem_range_self x)).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hψR (mem_range_self x)).2).trans ?_
    have hh:|v x|≤|v x-χ x|+|χ x|:=by
      convert abs_add_le (v x-χ x) (χ x) using 2 <;> ring
    have hε1:ε₀≤1:=(min_le_right _ _).trans (min_le_left _ _)
    linarith [hh,hErr x hx,hχ x hx]
  · intro x hx
    have hu:‖fderiv ℝ u x‖≤‖ψ x•fderiv ℝ v x‖+‖(v x-χ x)•fderiv ℝ ψ x‖:=by
      have he:fderiv ℝ u x=ψ x•fderiv ℝ v x+(v x-χ x)•fderiv ℝ ψ x:=by
        unfold u
        rw [fderiv_fun_mul ((hψ.differentiable (by simp)) x) ((hv.differentiable (by simp)) x),sub_smul,hz x hx,sub_zero]
      rw [he]
      exact norm_add_le _ _
    refine hu.trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hψR (mem_range_self x)).1]
    have h1:ψ x*‖fderiv ℝ v x‖≤K:= (mul_le_of_le_one_left (norm_nonneg _) (hψR (mem_range_self x)).2).trans (hDv x)
    have h2:|v x-χ x| * ‖fderiv ℝ ψ x‖≤1:=by
      have he:ε₀≤1/(B₀+1):=(min_le_right _ _).trans (min_le_right _ _)
      refine (mul_le_mul ((hErr x hx).trans he) (hDψ x hx) (norm_nonneg _) (by positivity)).trans ?_
      have hpos:0<B₀+1:=by positivity
      rw [div_mul_eq_mul_div]
      exact (div_le_one hpos).2 (by linarith)
    linarith

end YauGap.Rotation
