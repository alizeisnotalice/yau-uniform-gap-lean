module
public import YauGap.Rotation.ExponentialSmoothSurface
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

/-- Two genuine local smooth extensions missing opposite poles glue to
a globally smooth ambient extension. The transition is identically zero
near the omitted point, not merely zero at that point. -/
theorem sphereTwoPole_smooth_extension {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f:S→H} (h:∀y:S,∃F:V→H,ContDiffOn ℝ ∞ F ({-(y:V)}ᶜ) ∧
      ∀x:S,(x:V)≠-(y:V)→F x=f x):
    ∃ F:V→H,ContDiff ℝ ∞ F ∧ ∀x:S,F x=f x:=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let y:S:=⟨b 0,mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 0)⟩
  let y':S:=⟨-(y:V),mem_sphere_zero_iff_norm.mpr (by rw [norm_neg];exact mem_sphere_zero_iff_norm.mp y.property)⟩
  obtain ⟨F,hF,hF0⟩:=h y
  obtain ⟨G,hG,hG0⟩:=h y'
  let χ(x:V):ℝ:=Real.smoothTransition (⟪(y:V),x⟫_ℝ+1/2)
  have hχ:ContDiff ℝ ∞ χ:=Real.smoothTransition.contDiff.comp
    ((contDiff_const.inner ℝ contDiff_id).add contDiff_const)
  have hy:‖(y:V)‖=1:=mem_sphere_zero_iff_norm.mp y.property
  have h0:⟪(y:V),-(y:V)⟫_ℝ+1/2<0:=by
    rw [inner_neg_right,real_inner_self_eq_norm_sq,hy];norm_num
  have h1:1<⟪(y:V),(y:V)⟫_ℝ+1/2:=by
    rw [real_inner_self_eq_norm_sq,hy];norm_num
  let U(x:V):H:=χ x • F x
  let W(x:V):H:=(1-χ x) • G x
  have hU:ContDiff ℝ ∞ U:=by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx:x=-(y:V)
    · subst x
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : V=>(0:H)) (-(y:V))).congr_of_eventuallyEq
      have hC:Continuous (fun x:V=>⟪(y:V),x⟫_ℝ+1/2):=(continuous_const.inner continuous_id).add continuous_const
      filter_upwards [hC.continuousAt.tendsto (Iio_mem_nhds h0)] with z hz
      change Real.smoothTransition (⟪(y:V),z⟫_ℝ+1/2) • F z = (0:H)
      rw [Real.smoothTransition.zero_of_nonpos hz.le,zero_smul]
    · exact hχ.contDiffAt.smul ((hF x hx).contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx))
  have hy'eq:(y':V)=-(y:V):=rfl
  have hW:ContDiff ℝ ∞ W:=by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx:x=(y:V)
    · subst x
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : V=>(0:H)) (y:V)).congr_of_eventuallyEq
      have hC:Continuous (fun x:V=>⟪(y:V),x⟫_ℝ+1/2):=(continuous_const.inner continuous_id).add continuous_const
      filter_upwards [hC.continuousAt.tendsto (Ioi_mem_nhds h1)] with z hz
      change (1-Real.smoothTransition (⟪(y:V),z⟫_ℝ+1/2)) • G z=(0:H)
      rw [Real.smoothTransition.one_of_one_le hz.le,sub_self,zero_smul]
    · have hx':x≠-(y':V):=by rw [hy'eq,neg_neg];exact hx
      exact (contDiffAt_const.sub hχ.contDiffAt).smul ((hG x hx').contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds hx'))
  refine ⟨fun x=>U x+W x,hU.add hW,?_⟩
  intro x
  have hUF: U x=χ x • f x:=by
    by_cases hx:(x:V)=-(y:V)
    · dsimp [U]
      have he:χ (x:V)=0:=by
        change Real.smoothTransition (⟪(y:V),(x:V)⟫_ℝ+1/2)=0
        rw [hx,Real.smoothTransition.zero_of_nonpos h0.le]
      rw [he,zero_smul,zero_smul]
    · exact congrArg (fun z=>χ x • z) (hF0 x hx)
  have hWG: W x=(1-χ x) • f x:=by
    by_cases hx:(x:V)=(y:V)
    · dsimp [W]
      have he:χ (x:V)=1:=by
        change Real.smoothTransition (⟪(y:V),(x:V)⟫_ℝ+1/2)=1
        rw [hx,Real.smoothTransition.one_of_one_le h1.le]
      rw [he,sub_self,zero_smul,zero_smul]
    · exact congrArg (fun z=>(1-χ x) • z) (hG0 x (by rw [hy'eq,neg_neg];exact hx))
  change U x+W x=f x
  rw [hUF,hWG,←add_smul,show χ (x:V)+(1-χ (x:V))=1 by ring,one_smul]

end YauGap.Rotation
