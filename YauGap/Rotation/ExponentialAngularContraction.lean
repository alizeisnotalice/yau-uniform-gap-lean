module
public import YauGap.Rotation.ExponentialAngularSurfacePair
public import YauGap.Rotation.ExponentialPhysicalWeak
public import YauGap.Rotation.ExponentialSmoothTests

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)

def chargeTensor (f:S→ℝ)(N:S→V)(x:S):B:=
  f x • InnerProductSpace.rankOne ℝ (N x) (N x)
def chargeTraceComplement (g:S→ℝ)(N:S→V)(x:S):B:=
  g x • (sphereTangentProjection (x:V)-InnerProductSpace.rankOne ℝ (N x) (N x))

theorem chargeTensor_measurable {f:S→ℝ}{N:S→V}(hf:Measurable f)(hN:Measurable N):
    Measurable (chargeTensor f N):=
  hf.smul ((show Continuous (fun z:V=>InnerProductSpace.rankOne ℝ z z) from
    (InnerProductSpace.rankOne ℝ : V→L[ℝ](V→L[ℝ] B)).continuous.clm_apply continuous_id).measurable.comp hN)

theorem chargeTraceComplement_measurable {g:S→ℝ}{N:S→V}(hg:Measurable g)(hN:Measurable N):
    Measurable (chargeTraceComplement g N):=
  hg.smul ((sphereTangentProjection_smooth (n:=n)).continuous.measurable.comp measurable_subtypeVal |>.sub
    ((show Continuous (fun z:V=>InnerProductSpace.rankOne ℝ z z) from
      (InnerProductSpace.rankOne ℝ : V→L[ℝ](V→L[ℝ] B)).continuous.clm_apply continuous_id).measurable.comp hN))

theorem chargeTensor_bound {f:S→ℝ}{N:S→V}{C:ℝ}(hf:∀x,‖f x‖≤C)(hN:∀x,‖N x‖=1):
    ∀x,‖chargeTensor f N x‖≤C:=by
  intro x
  rw [chargeTensor,norm_smul,InnerProductSpace.norm_rankOne,hN,one_mul,mul_one]
  exact hf x

theorem chargeTraceComplement_bound {g:S→ℝ}{N:S→V}{C:ℝ}(hg:∀x,‖g x‖≤C)(hN:∀x,‖N x‖=1):
    ∀x,‖chargeTraceComplement g N x‖≤3*C:=by
  intro x
  have hq:‖(x:V)‖=1:=mem_sphere_zero_iff_norm.mp x.property
  have hP:sphereTangentProjection (x:V)=(1:B)-InnerProductSpace.rankOne ℝ (x:V) (x:V):=by
    ext z
    rw [sphereTangentProjection_apply]
    rfl
  have hU:‖sphereTangentProjection (x:V)‖≤2:=by
    rw [hP]
    refine (norm_sub_le _ _).trans ?_
    rw [InnerProductSpace.norm_rankOne,hq,one_mul]
    change ‖ContinuousLinearMap.id ℝ V‖+1≤2
    linarith [ContinuousLinearMap.norm_id_le (𝕜:=ℝ) (E:=V)]
  rw [chargeTraceComplement,norm_smul]
  rw [mul_comm (3:ℝ) C]
  refine mul_le_mul (hg x) ((norm_sub_le _ _).trans ?_) (norm_nonneg _) ((norm_nonneg _).trans (hg x))
  rw [InnerProductSpace.norm_rankOne,hN,one_mul]
  linarith

theorem smoothTensorAction_rankOne (U:G)(z:V)(b:ℝ):
    smoothTensorAction (stabilizerValue 0 U) (b • InnerProductSpace.rankOne ℝ z z)=
      b • InnerProductSpace.rankOne ℝ (stabilizerValue 0 U z) (stabilizerValue 0 U z):=by
  rw [smoothTensorAction_unitary]
  let e:=Unitary.linearIsometryEquiv U.1
  apply ContinuousLinearMap.ext
  intro u
  change e (b • (⟪z,e.symm u⟫_ℝ • z))=b • (⟪e z,u⟫_ℝ • e z)
  rw [map_smul,map_smul]
  congr 2
  conv_rhs=>rw [←e.apply_symm_apply u,e.inner_map_map]

/-- Exact signed angular integral for arbitrary finite source and receiver
measures. The actual singular-measure tensor receiver is paired with the
trace-complement of the same physical rank-one charges. -/
theorem angularPairCharge_smoothed {a:S}{w:V}(hw:‖w‖=1)(haw:⟪(a:V),w⟫_ℝ=0)
    (m m':Measure S)[IsFiniteMeasure m][IsFiniteMeasure m']
    (ν:Measure (orthogonalStabilizer (a:V)))[IsProbabilityMeasure ν]
    {D:B→ℝ}(hD:Continuous D){f g:S→ℝ}{N N':S→V}(hf:Measurable f)(hg:Measurable g)
    (hN:Measurable N)(hN':Measurable N'){C:ℝ}(hC:0≤C)
    (hfB:∀x,‖f x‖≤C)(hgB:∀x,‖g x‖≤C)
    (hNu:∀x,‖N x‖=1)(hN'u:∀x,‖N' x‖=1)(hNt:∀ᵐ x:S∂m,⟪(x:V),N x⟫_ℝ=0):
    (∫x:S,⟪covariantCoordinates (chargeTraceComplement g N' x),
       covariantCoordinates (smoothSurfaceReceiver ν w m D smoothTensorAction (chargeTensor f N) x)⟫_ℝ∂m')=
      ∫p:AngularPairDomain a,D (stabilizerValue 0 (gaugeRotation a w p.1.1 p.1.2 p.2))*
        angularPairCharge (a:=a) w f g N N' p∂(m.prod m').prod ν:=by
  rw [surface_tensor_pair_double m m' ν hD (chargeTensor_measurable hf hN)
    (chargeTraceComplement_measurable hg hN') (C:=3*C)
    (fun x=>(chargeTensor_bound hfB hNu x).trans (by linarith)) (chargeTraceComplement_bound hgB hN'u)]
  apply integral_congr_ae
  have hTan:∀ᵐ p:AngularPairDomain a∂(m.prod m').prod ν,⟪(p.1.1:V),N p.1.1⟫_ℝ=0:=
    (quasiMeasurePreserving_fst.comp quasiMeasurePreserving_fst).ae hNt
  filter_upwards [hTan] with p hp
  let U:=gaugeRotation a w p.1.1 p.1.2 p.2
  rw [chargeTensor,smoothTensorAction_rankOne,chargeTraceComplement,angularPairCharge]
  change D _*⟪covariantCoordinatesCLM (g p.1.2 • _),covariantCoordinatesCLM (f p.1.1 • _)⟫_ℝ=_
  rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_right]
  simp only [covariantCoordinatesCLM_apply]
  rw [angularRankOne_contraction p.1.2 (gaugeRotation_transported_tangent hw haw _ _ _ hp)
    ((ContinuousLinearMap.norm_map_of_mem_unitary U.1.property _).trans (hNu _))]
  ring

end YauGap.Rotation
