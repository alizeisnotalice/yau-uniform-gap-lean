module

public import YauGap.Hodge.GraphPolarization

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function Set
open YauGap.Resolvent YauGap.Normal

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (E (n+2))}

/-- The actual scalar residual on the unmodified trace is bounded by the
three genuine centered defects and the two nonnegative graph mismatch
defects. This is the polarized Reilly step at the closed-graph level. -/
theorem graph_residual_bound (hM : Hypersurface M) (hn : 0<n)
    {s : ℝ} (hs : 0<s) (Q T : graphClosure hM) (hQ : Q.val.fst ∈ centered hM) :
    let k := graphFullP hM hn hs Q
    let j := graphFullR hM hn hs Q
    let U := graphFullP hM hn hs T
    let D := graphFullR hM hn hs T
    |graphThreshold M j.val T.val| ≤
      Real.sqrt (graphThreshold M j.val j.val*graphThreshold M D.val D.val)+
      Real.sqrt (graphThreshold M k.val k.val*graphThreshold M D.val D.val)+
      2*Real.sqrt (graphThreshold M k.val j.val*graphThreshold M U.val D.val) := by
  let k := graphFullP hM hn hs Q
  let j := graphFullR hM hn hs Q
  let U := graphFullP hM hn hs T
  let D := graphFullR hM hn hs T
  obtain ⟨hD,hDD,hUD⟩ := graphFullR_centered_cross hM hn hs T
  obtain ⟨hj,hjj,hkj⟩ := graphFullR_centered_cross hM hn hs Q
  have hk : k.val.fst ∈ centered hM := by
    obtain ⟨u,d,hS,hu,hd,huc,hdc,_,_,_⟩ := exists_graph_filtered_centered hM hn hs Q hQ
    rw [graphFullP_spec,← hu]
    exact huc
  have hkk := graphThreshold_centered_nonneg hM hn k hk
  have hJD := graphThreshold_centered_sq_le hM hn j D hj hD
  have hKD := graphThreshold_centered_sq_le hM hn k D hk hD
  have hPol := graph_normal_cross_polarized_sq_le hM hn hs Q T
  change (graphThreshold M k.val D.val+graphThreshold M U.val j.val)^2 ≤
    4*graphThreshold M k.val j.val*graphThreshold M U.val D.val at hPol
  have h1 : |graphThreshold M j.val D.val|≤Real.sqrt (graphThreshold M j.val j.val*graphThreshold M D.val D.val) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt (mul_nonneg hjj hDD)]
    exact hJD
  have h2 : |graphThreshold M k.val D.val|≤Real.sqrt (graphThreshold M k.val k.val*graphThreshold M D.val D.val) := by
    apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [sq_abs,Real.sq_sqrt (mul_nonneg hkk hDD)]
    exact hKD
  have h3 : |graphThreshold M k.val D.val+graphThreshold M U.val j.val|≤
      2*Real.sqrt (graphThreshold M k.val j.val*graphThreshold M U.val D.val) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,Real.sq_sqrt (mul_nonneg hkj hUD)]
    nlinarith only [hPol]
  have hS : U+D=T := by
    change U+(T-U)=T
    abel
  have hEq : graphThreshold M j.val T.val=
    (graphThreshold M k.val D.val+graphThreshold M U.val j.val)-graphThreshold M k.val D.val+
      graphThreshold M j.val D.val := by
    rw [← hS]
    change graphThreshold M j.val (U.val+D.val)=_
    rw [graphThreshold_add_right,graphThreshold_comm j.val U.val]
    ring
  change |graphThreshold M j.val T.val| ≤
    Real.sqrt (graphThreshold M j.val j.val*graphThreshold M D.val D.val)+
    Real.sqrt (graphThreshold M k.val k.val*graphThreshold M D.val D.val)+
    2*Real.sqrt (graphThreshold M k.val j.val*graphThreshold M U.val D.val)
  rw [hEq]
  calc
    _ ≤ |graphThreshold M k.val D.val+graphThreshold M U.val j.val-graphThreshold M k.val D.val|+
        |graphThreshold M j.val D.val| := abs_add_le _ _
    _ ≤ (|graphThreshold M k.val D.val+graphThreshold M U.val j.val|+
        |graphThreshold M k.val D.val|)+|graphThreshold M j.val D.val| :=
      by
        apply add_le_add _ le_rfl
        simpa only [sub_zero,zero_sub,abs_neg] using (abs_sub_le (graphThreshold M k.val D.val+graphThreshold M U.val j.val) 0 (graphThreshold M k.val D.val))
    _ ≤ _ := by linarith only [h1,h2,h3]

end YauGap.Hodge
