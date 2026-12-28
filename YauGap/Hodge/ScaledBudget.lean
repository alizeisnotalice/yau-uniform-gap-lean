module

public import YauGap.Hodge.ResidualGraph
public import YauGap.Hodge.TraceAllLimits

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace Topology
open Filter Function Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Resolvent YauGap.Normal

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)}

/-- The penalty estimate in actual physical units: surface density κ,
ambient energy weight σ, and graph resolvent parameter σ/κ are distinct. -/
theorem graph_mismatch_scaled_budget (hM : Hypersurface M) (hn : 0<n)
    {κ σ : ℝ} (hκ : 0<κ) (hσ : 0<σ) (p : sphereMeanZeroSpace n)
    (T : graphClosure hM) (htrace : T.val.fst=sphereJetTrace hM p)
    (α η : VectorL2 M) (hα : T.val.snd+η=α) (z : OneFormJetL2 n)
    (hmismatch :
      let s := σ/κ
      let hs : 0<s := div_pos hσ hκ
      |⟪(graphFullR hM hn hs T).val.snd,η⟫_ℝ|≤
      (Real.sqrt (2*s*graphThreshold M (graphFullP hM hn hs T).val
          (graphFullR hM hn hs T).val)+(n:ℝ)*s*‖sphereGradientVolume n p‖)*‖z‖) :
      let s := σ/κ
      let hs : 0<s := div_pos hσ hκ
      let U := graphFullP hM hn hs T
      let D := graphFullR hM hn hs T
      κ*(graphThreshold M U.val D.val+graphThreshold M D.val D.val)≤
      3*κ*‖α‖^2+((n:ℝ)/4+n)*σ*‖sphereGradientVolume n p‖^2+
      ((n:ℝ)+4)*σ*‖z‖^2 := by
  let s := σ/κ
  have hs : 0<s := div_pos hσ hκ
  let U := graphFullP hM hn hs T
  let D := graphFullR hM hn hs T
  let J := graphThreshold M U.val D.val+graphThreshold M D.val D.val
  let A := ‖α‖
  let P := ‖sphereGradientVolume n p‖
  let Z := ‖z‖
  let L := (n:ℝ)/2*(s*P^2/2)
  have hL : 0≤L := by dsimp [L,s,P]; positivity
  have h := graph_mismatch_penalty_budget hM hn hs p T htrace α η hα z hmismatch
  change J≤2*(A*Real.sqrt L+(n:ℝ)*s*P*Z)+(A+Real.sqrt (2*s)*Z)^2 at h
  have h1 : 2*A*Real.sqrt L≤A^2+L := by nlinarith only [sq_nonneg (A-Real.sqrt L),Real.sq_sqrt hL]
  have h2 : 2*(n:ℝ)*s*P*Z≤(n:ℝ)*s*(P^2+Z^2) := by
    have hh := mul_nonneg (show 0≤(n:ℝ)*s by positivity) (sq_nonneg (P-Z))
    nlinarith only [hh]
  have h3 : (A+Real.sqrt (2*s)*Z)^2≤2*A^2+4*s*Z^2 := by
    have hs' := Real.sq_sqrt (show 0≤2*s by positivity)
    have hs'' := congrArg (fun w : ℝ => w*Z^2) hs'
    nlinarith only [sq_nonneg (A-Real.sqrt (2*s)*Z),hs'']
  have hJ : J≤3*A^2+((n:ℝ)/4+n)*s*P^2+((n:ℝ)+4)*s*Z^2 := by
    dsimp [L] at h1
    nlinarith only [h,h1,h2,h3]
  have he : κ*s=σ := by dsimp [s]; field_simp
  have hJ' := mul_le_mul_of_nonneg_left hJ hκ.le
  change κ*J≤3*κ*A^2+((n:ℝ)/4+n)*σ*P^2+((n:ℝ)+4)*σ*Z^2
  have hh₁ := congrArg (fun w : ℝ => ((n:ℝ)/4+n)*w*P^2) he
  have hh₂ := congrArg (fun w : ℝ => ((n:ℝ)+4)*w*Z^2) he
  nlinarith only [hJ',hh₁,hh₂]

/-- Physical residual bound with precisely the scaled surface threshold
forms. This avoids requiring any control of the unscaled area. -/
theorem graph_residual_scaled_bound (hM : Hypersurface M) (hn : 0<n)
    {κ σ : ℝ} (hκ : 0<κ) (hσ : 0<σ) (Q T : graphClosure hM)
    (hQ : Q.val.fst ∈ centered hM) :
    let s := σ/κ
    let hs : 0<s := div_pos hσ hκ
    let k := graphFullP hM hn hs Q
    let j := graphFullR hM hn hs Q
    let U := graphFullP hM hn hs T
    let D := graphFullR hM hn hs T
    |κ*graphThreshold M j.val T.val| ≤
      Real.sqrt ((κ*graphThreshold M j.val j.val)*(κ*graphThreshold M D.val D.val))+
      Real.sqrt ((κ*graphThreshold M k.val k.val)*(κ*graphThreshold M D.val D.val))+
      2*Real.sqrt ((κ*graphThreshold M k.val j.val)*(κ*graphThreshold M U.val D.val)) := by
  let s := σ/κ
  have hs : 0<s := div_pos hσ hκ
  let k := graphFullP hM hn hs Q
  let j := graphFullR hM hn hs Q
  let U := graphFullP hM hn hs T
  let D := graphFullR hM hn hs T
  have h := graph_residual_bound hM hn hs Q T hQ
  have h' := mul_le_mul_of_nonneg_left h hκ.le
  have hsqrt (a b : ℝ) : Real.sqrt ((κ*a)*(κ*b))=κ*Real.sqrt (a*b) := by
    rw [show κ*a*(κ*b)=κ^2*(a*b) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hκ.le]
  change |κ*graphThreshold M j.val T.val| ≤ _
  rw [abs_mul,abs_of_pos hκ,hsqrt,hsqrt,hsqrt]
  nlinarith only [h']

end YauGap.Hodge
