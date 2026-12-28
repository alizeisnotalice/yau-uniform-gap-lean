module
public import YauGap.Limit.ActualPositiveFamilyFinite
public import YauGap.Limit.ActualLocalFilterBounds
public import YauGap.Sampling.LocalPhysicalGradientFromValues

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling YauGap.Normal YauGap.Frequency

/-- Full finite family local estimates after the actual positive
three-power gradient receiver. Every member of the fixed original
power range shares one physical comparison radius and one δ.
Combines the actual §4.2 value and gradient theorems, not an
independent gradient postulate. -/
theorem actual_positive_family_finite_local (n:ℕ)(hn:2≤n):
    ∃τ θ C:ℝ,0<τ∧τ≤1/16∧0<θ∧θ≤1/16∧0<C∧
      ∀ {M:Set (E (n+2))} {c:Round n→Bool}(hM:Hypersurface M)(hc:GlobalSides (wall M) c)
        {κ σ δ₀:ℝ}(hκ:0<κ)(hσ:0<σ)(hδ₀:0<δ₀)(hδ₁:δ₀≤1)
        (K:SmoothPhysicalTrace n)(hK:∀q∈M,0≤K.value q)
        (p:sphere (0:E (n+2)) 1),
      let d:=physicalDensityRadius M κ σ δ₀ p.val
      let R:=τ*d
      let μ:=ENNReal.ofReal σ⁻¹ • (ENNReal.ofReal κ•surfaceMeasure M)
      let δ:=(localNormalizedTrace μ p.val R univ).toReal
      let Z:=positivePowerChamber hM hc (show 0<n by omega) (div_pos hσ hκ) K
      δ≤2*Real.exp ((n:ℝ)/4)*2^n*2^n∧
      ∀j∈Finset.Icc (n+6) (2*(n+8)),
        positivePowerLocalBound hM hc (show 0<n by omega) (div_pos hσ hκ) K j p.val d (θ*d) C∧
        ∀y∈ball p.val (θ*d)∩unitSphere n,δ*(Z (j-1)).value y≤C*(Z j).value p.val:=by
  obtain ⟨τ,A,hτ,hτ16,hA,hValues⟩:=actual_positive_family_finite_values n hn
  let B:=2*Real.exp ((n:ℝ)/4)*2^n*2^n
  have hB:0≤B:=by dsimp[B];positivity
  obtain ⟨G,hG,hGrad⟩:=localPhysical_gradient_from_values n hn B hB
  let θ:=τ/(16*2^(n+1)*2*8)
  have hθ:0<θ:=by dsimp[θ];positivity
  have hθτ:θ≤τ:=div_le_self hτ.le (by have hh:1≤(2:ℝ)^(n+1):=one_le_pow₀ (by norm_num);nlinarith : 1≤(16:ℝ)*2^(n+1)*2*8)
  let C:=max A (G*A/(8*θ))
  have hC:0<C:=hA.trans_le (le_max_left _ _)
  refine ⟨τ,θ,C,hτ,hτ16,hθ,hθτ.trans hτ16,hC,?_⟩
  intro M c hM hc κ σ δ₀ hκ hσ hδ₀ hδ₁ K hK p d R μ δ Z
  have hValues':=hValues hM hc hκ hσ hδ₀ hδ₁ K hK p
  have hChain:=positivePowerChamber_chain hM hc (show 0<n by omega) hκ hσ K hK
  have hδ:δ≤B:=hValues'.1
  obtain ⟨a,ha,hd'⟩:=physicalDensityRadius_positive hM (show 0<n by omega) κ hσ hδ₀ hδ₁
  have hd:0<d:=ha.trans_le (hd' p.val (mem_sphere_zero_iff_norm.mp p.property)).1
  have hd1:d≤1:=(hd' p.val (mem_sphere_zero_iff_norm.mp p.property)).2.trans hδ₁
  have hR:0<R:=mul_pos hτ hd
  have hR1:R≤1:=by change τ*d≤1;nlinarith[mul_le_mul_of_nonneg_right hτ16 hd.le]
  let a:=ENNReal.ofReal σ⁻¹*ENNReal.ofReal κ
  have ha:a≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hμ:μ=a•surfaceMeasure M:=by dsimp[μ,a];rw[smul_smul]
  let q:=localNestedRadius R (n+1)
  let r:=q/2
  have hr:r=8*θ*d:=by dsimp[r,q,localNestedRadius,θ,R];ring
  have hBsub:ball p.val (θ*d)∩unitSphere n⊆localSphereCapSet p.val q:=by
    intro x hx
    exact ⟨ball_subset_ball (show θ*d≤q from by dsimp[r] at hr;nlinarith[mul_nonneg hθ.le hd.le]) hx.1,hx.2⟩
  have hRsub:ball p.val (θ*d)∩unitSphere n⊆localSphereCapSet p.val (r/8):=by
    rw[hr]
    intro x hx
    exact ⟨ball_subset_ball (show θ*d≤8*θ*d/8 by ring_nf;exact le_rfl) hx.1,hx.2⟩
  refine ⟨hδ,?_⟩
  intro j hj
  have hV:0≤A*(Z j).value p.val:=mul_nonneg hA.le (hChain.2.2.1 j p.val
    (mem_sphere_zero_iff_norm.mp p.property))
  have h0 (y:E (n+2))(hy:y∈localSphereCapSet p.val q):0≤(Z (j-2)).value y∧
      δ^2*(Z (j-2)).value y≤A*(Z j).value p.val:=
    ⟨hChain.2.2.1 (j-2) y hy.2,(hValues'.2 j hj y hy).2.2⟩
  have h1 (y:E (n+2))(hy:y∈localSphereCapSet p.val q):0≤(Z (j-1)).value y∧
      δ*(Z (j-1)).value y≤A*(Z j).value p.val:=
    ⟨hChain.2.2.1 (j-1) y hy.2,(hValues'.2 j hj y hy).2.1⟩
  have h2 (y:E (n+2))(hy:y∈localSphereCapSet p.val q):0≤(Z j).value y∧
      (Z j).value y≤A*(Z j).value p.val:=
    ⟨hChain.2.2.1 j y hy.2,(hValues'.2 j hj y hy).1⟩
  have hj2:2≤j:=by have he:=(Finset.mem_Icc.mp hj).1;omega
  have hE1:=hChain.2.2.2 (j-2) univ
  have hE2:=hChain.2.2.2 (j-1) univ
  rw[show j-2+1=j-1 by omega,smul_smul] at hE1
  rw[Nat.sub_add_cancel (show 1≤j by omega),smul_smul] at hE2
  have hδ':(localNormalizedTrace (a•surfaceMeasure M) p.val R univ).toReal≤B:=hμ ▸ hδ
  have H0:∀y∈localSphereCapSet p.val q,0≤(Z (j-2)).value y∧
    ((localNormalizedTrace (a•surfaceMeasure M) p.val R univ).toReal)^2*(Z (j-2)).value y≤A*(Z j).value p.val:=by
    rw[←hμ];exact h0
  have H1:∀y∈localSphereCapSet p.val q,0≤(Z (j-1)).value y∧
    ((localNormalizedTrace (a•surfaceMeasure M) p.val R univ).toReal)*(Z (j-1)).value y≤A*(Z j).value p.val:=by
    rw[←hμ];exact h1
  have hG' := hGrad hM hc a ha p hR hR1 (Z (j-2)).chambers (Z (j-1)).chambers (Z j).chambers
    (Z (j-2)).smooth (Z (j-1)).smooth (Z j).smooth (Z (j-1)).same_trace (Z j).same_trace
    (hChain.2.1 (j-2)) (hChain.2.1 (j-1)) (hChain.2.1 j) univ (subset_univ _)
    hE1 hE2 _ hV hδ' H0 H1 h2
  refine ⟨⟨?_ ,?_⟩,?_⟩
  · intro y hy
    exact ((h2 y (hBsub hy)).2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hChain.2.2.1 j p.val (mem_sphere_zero_iff_norm.mp p.property)))
  · intro s y hy hyr
    have hy' := hRsub ⟨hyr,mem_sphere_zero_iff_norm.mp (region_subset M c s hy).1⟩
    have he:r*‖roundGradient ((Z j).chambers s) y‖≤G*(A*(Z j).value p.val):=hG' s y hy hy'
    rw[hr] at he
    have hθ8:0<8*θ:=by positivity
    have he':d*‖roundGradient ((Z j).chambers s) y‖≤(G*A/(8*θ))*(Z j).value p.val:=by
      rw[div_mul_eq_mul_div]
      apply (le_div_iff₀ hθ8).2
      linarith only [show (d*‖roundGradient ((Z j).chambers s) y‖)*(8*θ)=(8*θ*d)*‖roundGradient ((Z j).chambers s) y‖ by ring,
        he,show G*(A*(Z j).value p.val)=G*A*(Z j).value p.val by ring]
    exact he'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (hChain.2.2.1 j p.val (mem_sphere_zero_iff_norm.mp p.property)))
  · intro y hy
    exact ((h1 y (hBsub hy)).2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hChain.2.2.1 j p.val (mem_sphere_zero_iff_norm.mp p.property)))

end YauGap.Limit
