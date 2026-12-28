module
public import YauGap.Rotation.ExponentialTensorReceiverPair
public import YauGap.Rotation.ExponentialSmoothActions
public import YauGap.Rotation.ExponentialGreenAverageContinuity

@[expose] public noncomputable section
open Set Metric Filter MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation

variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V

theorem sphereTangentProjection_smooth:
    ContDiff ℝ ∞ (sphereTangentProjection (n:=n)):=by
  let L:V→L[ℝ](V→L[ℝ] B):=InnerProductSpace.rankOne ℝ
  have hA:ContDiff ℝ ∞ L:=ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=V) (F:=V→L[ℝ] B) (n:=∞) L
  exact contDiff_const.sub (hA.clm_apply contDiff_id)

theorem covariantDerivative_contDiffAt_nonzero {W:V→V}(hW:ContDiff ℝ ∞ W){q:V}(hq:q≠0):
    ContDiffAt ℝ ∞ (covariantDerivative W) q:=by
  have hR:=contDiffAt_radialTangentField hq hW.contDiffAt
  change ContDiffAt ℝ ∞ (fun q=>sphereTangentProjection q*fderiv ℝ (radialTangentField W) q) q
  exact sphereTangentProjection_smooth.contDiffAt.mul (hR.fderiv_right (by simp : (∞:ℕ∞ω)+1≤∞))

theorem covariantDerivative_smooth_extension {W:V→V}(hW:ContDiff ℝ ∞ W):
    ∃ H:V→B,ContDiff ℝ ∞ H∧∀x:S,H x=covariantDerivative W x:=by
  let χ(q:V):ℝ:=Real.smoothTransition (2*‖q‖^2-1)
  have hN:ContDiff ℝ ∞ (fun q:V=>‖q‖^2):=by
    simp_rw [←real_inner_self_eq_norm_sq]
    exact contDiff_id.inner ℝ contDiff_id
  have hχ:ContDiff ℝ ∞ χ:=Real.smoothTransition.contDiff.comp ((contDiff_const.mul hN).sub contDiff_const)
  let H(q:V):B:=χ q • covariantDerivative W q
  refine ⟨H,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq:q=0
    · subst q
      apply (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : V=>(0:B)) 0).congr_of_eventuallyEq
      have hF:Continuous (fun q:V=>2*‖q‖^2-1):=(continuous_const.mul hN.continuous).sub continuous_const
      have h0:2*‖(0:V)‖^2-1<0:=by norm_num
      filter_upwards [hF.continuousAt.tendsto (Iio_mem_nhds h0)] with z hz
      change Real.smoothTransition (2*‖z‖^2-1) • covariantDerivative W z=0
      rw [Real.smoothTransition.zero_of_nonpos hz.le]
      exact zero_smul ℝ (covariantDerivative W z)
    · exact hχ.contDiffAt.smul (covariantDerivative_contDiffAt_nonzero hW hq)
  · intro x
    have hx:‖(x:V)‖=1:=mem_sphere_zero_iff_norm.mp x.property
    change Real.smoothTransition (2*‖(x:V)‖^2-1) • covariantDerivative W x=covariantDerivative W x
    rw [hx]
    norm_num [Real.smoothTransition.one_of_one_le]

theorem covariantCoordinates_injective:
    Function.Injective (covariantCoordinates (n:=n)):=by
  intro A B' he
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have h(i j:Fin (n+2)):⟪e i,A (e j)⟫_ℝ=⟪e i,B' (e j)⟫_ℝ:=
    congrArg (fun z=>z (i,j)) he
  have hB(j:Fin (n+2)):A (e j)=B' (e j):=by
    apply e.repr.injective
    ext i
    rw [e.repr_apply_apply,e.repr_apply_apply]
    exact h i j
  apply ContinuousLinearMap.ext
  intro z
  calc
    A z=A (∑i,⟪e i,z⟫_ℝ • e i):=congrArg A (e.sum_repr' z).symm
    _=B' (∑i,⟪e i,z⟫_ℝ • e i):=by
      simp only [_root_.map_sum,map_smul,hB]
    _=B' z:=congrArg B' (e.sum_repr' z)

theorem continuous_sphere_bounded {H:Type*}[NormedAddCommGroup H]
    {f:S→H}(hf:Continuous f):∃A:ℝ,0≤A∧∀x:S,‖f x‖≤A:=by
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨A,hA⟩:=isCompact_univ.bddAbove_image (f:=fun x:S=>‖f x‖) hf.norm.continuousOn
  exact ⟨max 0 A,le_max_left _ _,fun x=>(hA (mem_image_of_mem _ (mem_univ _))).trans (le_max_right _ _)⟩

theorem continuous_tensor_zero_of_energy {T:S→B}(hT:Continuous T)
    (he:∫ x:S,‖covariantCoordinates (T x)‖^2∂ρ=0):∀x:S,T x=0:=by
  have hC:Continuous (fun x:S=>‖covariantCoordinates (T x)‖^2):=(covariantCoordinates_continuous.comp hT).norm.pow _
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  letI:=sphereProbability_openPos n
  have hI:Integrable (fun x:S=>‖covariantCoordinates (T x)‖^2) ρ:=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hAe:∀ᵐ x:S ∂ρ,‖covariantCoordinates (T x)‖^2=0:=(integral_eq_zero_iff_of_nonneg (fun _=>sq_nonneg _) hI).mp he
  have hEq:EqOn (fun x:S=>‖covariantCoordinates (T x)‖^2) (fun _=>0) univ:=
    eqOn_open_of_ae_eq (ae_restrict_of_ae hAe) isOpen_univ hC.continuousOn continuousOn_const
  intro x
  apply covariantCoordinates_injective
  have h0:‖covariantCoordinates (T x)‖^2=0:=hEq (mem_univ _)
  have h1:covariantCoordinates (T x)=0:=norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
  rw [h1]
  change 0=covariantCoordinatesCLM (0:B)
  rw [map_zero]

end YauGap.Rotation
