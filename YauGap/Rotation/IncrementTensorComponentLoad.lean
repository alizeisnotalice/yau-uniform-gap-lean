module
public import YauGap.Rotation.IncrementScalarMixedBudget

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "H" => CovariantTensor n
local notation "I" => Fin (n+2)×Fin (n+2)
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 2000000

def incrementTensorCoeff (i:I):H→L[ℝ]ℝ:=PiLp.proj (𝕜:=ℝ) 2 (fun _ :I=>ℝ) i

theorem incrementTensorCoeff_apply (i:I)(A:H):incrementTensorCoeff i A=A i:=rfl

theorem incrementTensorCoeff_norm_le (i:I)(A:H):‖incrementTensorCoeff i A‖≤‖A‖:=PiLp.norm_apply_le A i

/-- Each genuine ambient tensor coefficient of a rotation load admits the
scalar inverse, with mean and value/gradient/Hessian budgets uniform
over all unit tests and all small rotations. -/
theorem increment_tensor_component_load (hn:0<n):
    ∃ C:ℝ,0<C∧∀ (e:OrthonormalBasis (Fin (n+2)) ℝ V)(u:stabilizerCoordinates e (0:V)),
      ‖u‖≤Real.pi→∀ {A:V→H}(hA:ContDiff ℝ ∞ A),
      (∀L:H→L[ℝ]ℝ,roundRestrict (L∘A) (L.continuous.comp hA.continuous)∈powerSpan (zonalLinear n).range)→
      ∀ i:I,
      let U:=stabilizerExp e (0:V) u
      let G₀(x:V):ℝ:=A x i-(incrementTensorAction U⁻¹ (A (stabilizerValue 0 U x))) i
      let E:=∫x,‖A x‖^2∂sphereVolume n
      ∃ (b:SmoothSphereTests n)(c:ℝ),
        (∀ x:S,roundLaplacian b.val x=G₀ x-c) ∧
        (∫x,b.val x∂sphereVolume n)=0 ∧
        (∫x,‖roundGradient b.val x‖^2∂sphereVolume n)≤C*‖u‖^2*E ∧
        (∫x,(b.val x)^2∂sphereVolume n)≤C*‖u‖^2*E ∧
        ‖oneFormJetL2 (gradient b.val) (smooth_gradient_contDiff b.property)‖^2≤4*E ∧
        |c|≤C*‖u‖*Real.sqrt E:=by
  obtain ⟨B,hB,hDev⟩:=incrementTensorAction_deviation (n:=n)
  obtain ⟨D,hD,hInv⟩:=increment_mixed_load_budget (n:=n) hn
  let C:=D*(1+B)^2+W⁻¹*Real.sqrt W*B+1
  have hC:0<C:=by dsimp[C];positivity
  refine ⟨C,hC,?_⟩
  intro e u hu A hA hPoly i
  dsimp only
  let U:=stabilizerExp e (0:V) u
  let a:V→ℝ:=incrementTensorCoeff i∘A
  let a':V→ℝ:=(incrementTensorCoeff i).comp (incrementTensorAction U⁻¹)∘A
  let E:=∫x,‖A x‖^2∂sphereVolume n
  have ha:ContDiff ℝ ∞ a:=(incrementTensorCoeff i).contDiff.comp hA
  have ha':ContDiff ℝ ∞ a':=((incrementTensorCoeff i).comp (incrementTensorAction U⁻¹)).contDiff.comp hA
  have hE:0≤E:=integral_nonneg fun _=>sq_nonneg _
  have hAint:Integrable (fun x:V=>‖A x‖^2) (sphereVolume n):=increment_smooth_integrable (hA.continuous.norm.pow 2)
  have h1:(∫x,‖a x‖^2∂sphereVolume n)≤E:=
    integral_mono (increment_smooth_integrable (ha.continuous.norm.pow 2)) hAint
      (fun x=>pow_le_pow_left₀ (norm_nonneg _) (incrementTensorCoeff_norm_le i (A x)) 2)
  have h2:(∫x,‖a' x‖^2∂sphereVolume n)≤E:=by
    apply integral_mono (increment_smooth_integrable (ha'.continuous.norm.pow 2)) hAint
    intro x
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    change ‖incrementTensorCoeff i (incrementTensorAction U⁻¹ (A x))‖≤_
    exact (incrementTensorCoeff_norm_le _ _).trans_eq (incrementTensorAction_norm _ _)
  have h3:(∫x,‖a x-a' x‖^2∂sphereVolume n)≤B^2*‖(-u)‖^2*E:=by
    have hp(x:V):‖a x-a' x‖≤B*‖(-u)‖*‖A x‖:=by
      change ‖incrementTensorCoeff i (A x)-incrementTensorCoeff i (incrementTensorAction U⁻¹ (A x))‖≤_
      rw [←map_sub,show A x-incrementTensorAction U⁻¹ (A x)=-(incrementTensorAction U⁻¹ (A x)-A x) by abel,map_neg,norm_neg]
      refine (incrementTensorCoeff_norm_le _ _).trans ?_
      rw [show U⁻¹=stabilizerExp e (0:V) (-u) from (stabilizerExp_neg e u).symm]
      exact hDev e (-u) (by simpa only [norm_neg] using hu) (A x)
    have hP:(∫x,‖a x-a' x‖^2∂sphereVolume n)≤∫x,(B^2*‖(-u)‖^2)*‖A x‖^2∂sphereVolume n:=by
      apply integral_mono (increment_smooth_integrable ((ha.sub ha').continuous.norm.pow 2)) (hAint.const_mul _)
      intro x
      refine (pow_le_pow_left₀ (norm_nonneg _) (hp x) 2).trans_eq ?_
      ring
    rw [integral_const_mul] at hP
    exact hP
  obtain ⟨b,hb,hmean,hgrad,hval,hjet,hc⟩:=hInv e (-u) ha ha' (hPoly _) (hPoly _) E B hE hB h1 h2 h3
  let U':=stabilizerExp e (0:V) (-u)
  let K(x:V):ℝ:=a x-a' (stabilizerValue 0 U'⁻¹ x)
  have hK:ContDiff ℝ ∞ K:=ha.sub (ha'.comp (stabilizerValue 0 U'⁻¹).contDiff)
  let c:=roundAverage n (roundRestrict K hK.continuous)
  have hKID:U'⁻¹=U:=by dsimp[U',U];rw [stabilizerExp_neg,inv_inv]
  refine ⟨b,c,?_,hmean,?_,?_,hjet,?_⟩
  · intro x
    have h:=hb x
    change roundLaplacian b.val x=K x-c at h
    rw [h]
    dsimp only[K];rw [hKID]
    rfl
  · rw [norm_neg] at hgrad
    change (∫x,‖roundGradient b.val x‖^2∂sphereVolume n)≤C*‖u‖^2*E
    refine hgrad.trans ?_
    change D*(1+B)^2*‖u‖^2*E≤C*‖u‖^2*E
    have hDC:D*(1+B)^2≤C:=by
      dsimp[C]
      have h0:0≤W⁻¹*Real.sqrt W*B:=by positivity
      linarith only [h0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC (sq_nonneg _)) hE
  · rw [norm_neg] at hval
    change (∫x,(b.val x)^2∂sphereVolume n)≤C*‖u‖^2*E
    refine hval.trans ?_
    change D*(1+B)^2*‖u‖^2*E≤C*‖u‖^2*E
    have hDC:D*(1+B)^2≤C:=by
      dsimp[C]
      have h0:0≤W⁻¹*Real.sqrt W*B:=by positivity
      linarith only [h0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC (sq_nonneg _)) hE
  · rw [norm_neg] at hc
    change |c|≤C*‖u‖*Real.sqrt E
    refine hc.trans ?_
    change W⁻¹*Real.sqrt W*B*‖u‖*Real.sqrt E≤C*‖u‖*Real.sqrt E
    have hDC:W⁻¹*Real.sqrt W*B≤C:=by
      dsimp[C]
      have h0:0≤D*(1+B)^2:=by positivity
      linarith only [h0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDC (norm_nonneg _)) (Real.sqrt_nonneg _)

end YauGap.Rotation
