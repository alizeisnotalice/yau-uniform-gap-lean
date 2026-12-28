module

public import YauGap.Hodge.PenaltyStress

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Metric Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Separation YauGap.Resolvent YauGap.Normal

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)}

/-- Quantitative boundedness of both actual normal graph mismatch defects,
with no assumption that the scalar Hodge potential is smooth. -/
theorem graph_mismatch_penalty_budget (hM : Hypersurface M) (hn : 0<n)
    {s : ℝ} (hs : 0<s) (p : sphereMeanZeroSpace n) (T : graphClosure hM)
    (htrace : T.val.fst=sphereJetTrace hM p)
    (α η : VectorL2 M) (hα : T.val.snd+η=α) (z : OneFormJetL2 n)
    (hmismatch : |⟪(graphFullR hM hn hs T).val.snd,η⟫_ℝ|≤
      (Real.sqrt (2*s*graphThreshold M (graphFullP hM hn hs T).val
          (graphFullR hM hn hs T).val)+(n:ℝ)*s*‖sphereGradientVolume n p‖)*‖z‖) :
    let U := graphFullP hM hn hs T
    let D := graphFullR hM hn hs T
    graphThreshold M U.val D.val + graphThreshold M D.val D.val ≤
      2*(‖α‖*Real.sqrt ((n:ℝ)/2*(s*‖sphereGradientVolume n p‖^2/2))+
           (n:ℝ)*s*‖sphereGradientVolume n p‖*‖z‖)+
      (‖α‖+Real.sqrt (2*s)*‖z‖)^2 := by
  let U := graphFullP hM hn hs T
  let D := graphFullR hM hn hs T
  let J := graphThreshold M U.val D.val+graphThreshold M D.val D.val
  obtain ⟨_,hDD,hUD⟩ := graphFullR_centered_cross hM hn hs T
  have hJ : 0≤J := add_nonneg hUD hDD
  have hSplit : U+D=T := by
    change U+(T-U)=T
    abel
  have hSf : U.val.fst+D.val.fst=T.val.fst := congrArg (fun x : graphClosure hM => x.val.fst) hSplit
  have hSs : U.val.snd+D.val.snd=T.val.snd := congrArg (fun x : graphClosure hM => x.val.snd) hSplit
  have hsc := full_cross hM hs T.val.fst
  rw [← graphFullP_spec hM hn hs T,← graphFullR_spec hM hn hs T] at hsc
  have hsc' : 0≤⟪T.val.fst,D.val.fst⟫_ℝ := by
    rw [← hSf,inner_add_left,real_inner_self_eq_norm_sq]
    exact add_nonneg hsc (sq_nonneg _)
  have hpen := normalPenalty_of_sphereJet hM hs p
  change 2*‖fullR hM s (sphereJetTrace hM p)‖^2+
    s*‖sphereGradientVolume n (spherePoissonJet hM (fullFlux hM s (sphereJetTrace hM p)))‖^2 ≤
    s*‖sphereGradientVolume n p‖^2 at hpen
  rw [← htrace,← graphFullR_spec hM hn hs T] at hpen
  have hD : ‖D.val.fst‖^2 ≤ s*‖sphereGradientVolume n p‖^2/2 := by
    nlinarith only [hpen,mul_nonneg hs.le (sq_nonneg ‖sphereGradientVolume n
      (spherePoissonJet hM (fullFlux hM s T.val.fst))‖)]
  let L := (n:ℝ)/2*(s*‖sphereGradientVolume n p‖^2/2)
  have hL : 0≤L := by dsimp [L]; positivity
  have hDD' : ‖D.val.snd‖^2≤J+L := by
    change 0≤graphThreshold M D.val D.val at hDD
    change 0≤graphThreshold M U.val D.val at hUD
    unfold graphThreshold at hDD hUD
    dsimp [J,L,graphThreshold]
    simp only [real_inner_self_eq_norm_sq]
    have hh := mul_le_mul_of_nonneg_left hD (show 0≤(n:ℝ)/2 by positivity)
    nlinarith only [hUD,hh]
  have hD' : ‖D.val.snd‖≤Real.sqrt J+Real.sqrt L := by
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    nlinarith only [hDD',Real.sq_sqrt hJ,Real.sq_sqrt hL,
      mul_nonneg (Real.sqrt_nonneg J) (Real.sqrt_nonneg L)]
  have hJT : J=graphThreshold M T.val D.val := by
    dsimp [J,graphThreshold]
    rw [← hSf,← hSs,inner_add_left,inner_add_left]
    ring
  have hJbound : J≤‖α‖*‖D.val.snd‖+|⟪D.val.snd,η⟫_ℝ| := by
    rw [hJT,graphThreshold,← add_sub_cancel_right T.val.snd η,hα,inner_sub_left]
    have h1 := real_inner_le_norm α D.val.snd
    have h2 := neg_le_abs ⟪η,D.val.snd⟫_ℝ
    have he : ⟪η,D.val.snd⟫_ℝ=⟪D.val.snd,η⟫_ℝ := real_inner_comm _ _
    rw [he] at h2 ⊢
    nlinarith only [h1,h2,mul_nonneg (show 0≤(n:ℝ)/2 by positivity) hsc']
  change |⟪D.val.snd,η⟫_ℝ|≤(Real.sqrt (2*s*graphThreshold M U.val D.val)+(n:ℝ)*s*‖sphereGradientVolume n p‖)*‖z‖ at hmismatch
  have hsqrt : Real.sqrt (2*s*graphThreshold M U.val D.val) ≤ Real.sqrt (2*s)*Real.sqrt J := by
    rw [← Real.sqrt_mul (by positivity : 0≤2*s)]
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp [J]
    linarith
  have hb₁ := mul_le_mul_of_nonneg_left hD' (norm_nonneg α)
  have hb₂ := mul_le_mul_of_nonneg_right hsqrt (norm_nonneg z)
  let K := ‖α‖+Real.sqrt (2*s)*‖z‖
  let C := ‖α‖*Real.sqrt L+(n:ℝ)*s*‖sphereGradientVolume n p‖*‖z‖
  have hh : J≤C+K*Real.sqrt J := by
    dsimp [C,K]
    nlinarith only [hJbound,hb₁,hb₂,hmismatch]
  change J≤2*C+K^2
  nlinarith only [hh,sq_nonneg (Real.sqrt J-K),Real.sq_sqrt hJ]

end YauGap.Hodge
