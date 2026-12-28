module
public import YauGap.Rotation.IncrementWeakPoissonTensorScale
public import YauGap.Rotation.ExponentialSmoothTests
public import YauGap.Hodge.ProductTest

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit
open scoped Topology ContDiff InnerProductSpace BigOperators
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "B" => V→L[ℝ]V
set_option maxHeartbeats 2000000

def incrementRankTest (b:V→ℝ)(e v:V)(q:V):B:=
  b q • InnerProductSpace.rankOne ℝ (sphereTangentProjection q v) (sphereTangentProjection q e)

theorem incrementRankTest_smooth {b:V→ℝ}(hb:ContDiff ℝ ∞ b)(e v:V):
    ContDiff ℝ ∞ (incrementRankTest b e v):=by
  let L:V→L[ℝ](V→L[ℝ]B):=InnerProductSpace.rankOne ℝ
  have hA:ContDiff ℝ ∞ L:=ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=V) (F:=V→L[ℝ]B) (n:=∞) L
  have hL:ContDiff ℝ ∞ (fun x:V=>L (sphereTangentProjection x v)):=by
    simpa only [Function.comp_def] using hA.comp (sphereTangentProjection_smooth.clm_apply (contDiff_const (c:=v)))
  exact hb.smul (hL.clm_apply (sphereTangentProjection_smooth.clm_apply (contDiff_const (c:=e))))

theorem incrementRankTest_tangent (b:V→ℝ)(e v:V)(q:V)(hq:‖q‖=1)(u:V):
    ⟪q,incrementRankTest b e v q u⟫_ℝ=0:=by
  have hT:⟪q,sphereTangentProjection q v⟫_ℝ=0:=by
    rw [sphereTangentProjection_apply,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hq,one_pow,mul_one,sub_self]
  change ⟪q,b q • (InnerProductSpace.rankOne ℝ (sphereTangentProjection q v) (sphereTangentProjection q e) u)⟫_ℝ=0
  rw [InnerProductSpace.rankOne_apply,real_inner_smul_right,real_inner_smul_right,hT,mul_zero,mul_zero]

theorem incrementRankTest_product_jet {b:V→ℝ}{Y:V→V}
    (hb:ContDiff ℝ ∞ b)(hY:ContDiff ℝ ∞ Y){q:V}(hq:‖q‖=1):
    ‖oneFormJetRep (fun y=>b y•Y y) q‖^2≤
      2*(b q^2+‖roundGradient b q‖^2)*‖oneFormJetRep Y q‖^2:=by
  rw [oneFormJetRep_norm_sq,oneFormJetRep_norm_sq,radialTangentField_smul]
  change ‖radialExtension b q • radialTangentField Y q‖^2+_≤_
  rw [radialExtension,Function.comp_apply,radialRetraction_eq_self_of_norm_eq_one hq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have hD:=covariantEnergy_smul_le_roundGradient hq (hb.differentiable (by simp) q) (hY.contDiffAt.of_le (by simp))
  have hE:=tensorNormSquared_nonneg (covariantDerivative Y q)
  change 0≤covariantEnergy Y q at hE
  refine (add_le_add_right hD _).trans ?_
  nlinarith only [mul_nonneg (sq_nonneg (b q)) (sq_nonneg ‖radialTangentField Y q‖),
    mul_nonneg (sq_nonneg ‖roundGradient b q‖) hE]

/-- Only dimension and the fixed ambient orthonormal coordinates enter.
The actual base projected rank-one polynomial jets are bounded on the
compact unit sphere, and the pointwise product estimate retains
only the scalar spherical H1 energy. -/
theorem incrementRankTest_basis_H1 (n:ℕ):
    ∃ C:ℝ,0<C∧∀ i j:Fin (n+2),∀ b:LocalAmbient n→ℝ,ContDiff ℝ ∞ b→
      incrementTensorH1Sq (incrementRankTest b ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) j))≤
        C*((∫q,b q^2∂sphereVolume n)+(∫q,‖roundGradient b q‖^2∂sphereVolume n)):=by
  let Y(i j k:Fin (n+2))(q:LocalAmbient n):=
    InnerProductSpace.rankOne ℝ (sphereTangentProjection q ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) j)) (sphereTangentProjection q ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i)) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) k)
  have hY(i j k:Fin (n+2)):ContDiff ℝ ∞ (Y i j k):=by
    have h:= (incrementRankTest_smooth (contDiff_const (c:=(1:ℝ))) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) i) ((EuclideanSpace.basisFun (Fin (n+2)) ℝ) j)).clm_apply (contDiff_const (c:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ) k))
    simpa only [incrementRankTest,one_smul] using h
  have hB (i j k:Fin (n+2)):∃ a:ℝ,∀q∈sphere (0:LocalAmbient n) 1,‖oneFormJetRep (Y i j k) q‖^2≤a:=by
    obtain ⟨a,ha⟩:=(isCompact_sphere (0:LocalAmbient n) 1).bddAbove_image
      (f:=fun q=>‖oneFormJetRep (Y i j k) q‖^2) ((continuousOn_oneFormJetRep (hY i j k)).norm.pow 2)
    exact ⟨a,fun q hq=>ha (mem_image_of_mem _ hq)⟩
  choose A hA using hB
  let K:=1+∑i:Fin (n+2),∑j:Fin (n+2),∑k:Fin (n+2),|A i j k|
  have hK:0<K:=by
    unfold K
    have h:=Finset.sum_nonneg (s:=Finset.univ) (f:=fun i:Fin (n+2)=>∑j:Fin (n+2),∑k:Fin (n+2),|A i j k|) fun i _=>
      Finset.sum_nonneg fun j _=>Finset.sum_nonneg fun k _=>abs_nonneg _
    linarith
  have hKbound(i j k:Fin (n+2)):A i j k≤K:=by
    have h₁:=Finset.single_le_sum (f:=fun k:Fin (n+2)=>|A i j k|) (fun _ _=>abs_nonneg _) (Finset.mem_univ k)
    have h₂:=Finset.single_le_sum (f:=fun j:Fin (n+2)=>∑k:Fin (n+2),|A i j k|) (fun _ _=>Finset.sum_nonneg fun _ _=>abs_nonneg _) (Finset.mem_univ j)
    have h₃:=Finset.single_le_sum (f:=fun i:Fin (n+2)=>∑j:Fin (n+2),∑k:Fin (n+2),|A i j k|)
      (fun _ _=>Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>abs_nonneg _) (Finset.mem_univ i)
    unfold K
    linarith only [le_abs_self (A i j k),h₁,h₂,h₃]
  refine ⟨(n+2:ℝ)*2*K,by positivity,?_⟩
  intro i j b hb
  have hbI:Integrable (fun q=>b q^2) (sphereVolume n):=(sphere_memLp_of_continuousOn hb.continuous.continuousOn).integrable_sq
  have hG:ContinuousOn (roundGradient b) (sphere (0:LocalAmbient n) 1):=by
    intro q hq
    exact (contDiffAt_sphereProjectedGradient_of_contDiffAt hb.contDiffAt).continuousAt.continuousWithinAt
  have hgI:Integrable (fun q=>‖roundGradient b q‖^2) (sphereVolume n):=(sphere_memLp_of_continuousOn hG).integrable_norm_pow (by decide)
  have hS:∀ᵐ q∂sphereVolume n,q∈sphere (0:LocalAmbient n) 1:=by
    rw [sphereVolume_eq_hausdorff_restrict]
    exact ae_restrict_mem isClosed_sphere.measurableSet
  unfold incrementTensorH1Sq
  calc
    _≤∑k:Fin (n+2),2*K*((∫q,b q^2∂sphereVolume n)+(∫q,‖roundGradient b q‖^2∂sphereVolume n)):=by
      apply Finset.sum_le_sum
      intro k _
      change (∫q,‖oneFormJetRep (fun y=>b y•Y i j k y) q‖^2∂sphereVolume n)≤_
      calc
        _≤∫q,2*K*(b q^2+‖roundGradient b q‖^2)∂sphereVolume n:=by
          apply integral_mono_ae ((memLp_oneFormJetRep (hb.smul (hY i j k))).integrable_norm_pow (by decide))
            ((hbI.add hgI).const_mul _)
          filter_upwards [hS] with q hq
          refine (incrementRankTest_product_jet hb (hY i j k) (mem_sphere_zero_iff_norm.mp hq)).trans ?_
          have h:=mul_le_mul_of_nonneg_left ((hA i j k q hq).trans (hKbound i j k))
            (show 0≤2*(b q^2+‖roundGradient b q‖^2) by positivity)
          exact h.trans_eq (by simp only [Pi.add_apply]; ring)
        _=_:=by rw [integral_const_mul,integral_add hbI hgI]
    _=_:=by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]; ring

end YauGap.Rotation
