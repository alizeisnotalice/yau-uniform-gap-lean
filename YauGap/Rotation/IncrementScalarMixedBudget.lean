module
public import YauGap.Rotation.IncrementTensorActionBudget

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit
open scoped Topology ContDiff InnerProductSpace
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "G" => orthogonalStabilizer (0:V)
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 2000000

theorem increment_smooth_integrable
    {f:V→ℝ}(hf:Continuous f):Integrable f (sphereVolume n):=by
  rw [sphereVolume_eq_hausdorff_restrict]
  exact integrableOn_unitSphere_of_continuousAt fun _ _=>hf.continuousAt

theorem increment_smooth_memLp {E:Type}[NormedAddCommGroup E]
    {f:V→E}(hf:Continuous f):MemLp f 2 (sphereVolume n):=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    (increment_smooth_integrable (hf.norm.pow 2))

theorem increment_scalar_rotation_integral (U:G){f:V→ℝ}(hf:Continuous f):
    (∫x,f (stabilizerValue 0 U x)∂sphereVolume n)=∫x,f x∂sphereVolume n:=by
  have h:=increment_scalar_pullback_pair U⁻¹ hf ((show Continuous (fun _ : V => (1:ℝ)) from continuous_const))
  have hA:=increment_smooth_integrable hf
  have hB:Integrable (fun x:V=>f (stabilizerValue 0 U x)) (sphereVolume n):=increment_smooth_integrable (hf.comp (stabilizerValue 0 U).continuous)
  simp only [inv_inv,mul_one,sub_self,mul_zero,integral_zero] at h
  rw [integral_sub hA hB,sub_eq_zero] at h
  exact h.symm

theorem increment_centered_scalar_sq {f:V→ℝ}(hf:Continuous f):
    let c:=roundAverage n (roundRestrict f hf)
    (∫x,(f x-c)^2∂sphereVolume n)≤∫x,(f x)^2∂sphereVolume n:=by
  letI:=finite_sphereVolume n
  dsimp only
  let c:=roundAverage n (roundRestrict f hf)
  have hMean:(∫x,f x∂sphereVolume n)=c*W:=by
    dsimp [c];rw [roundAverage_apply,integral_roundRestrict,div_mul_cancel₀ _ (roundVolume_mass_pos n).ne']
  have hW:(sphereVolume n).real univ=W:=by simp only [Measure.real,roundVolume_univ]
  have hEq:(fun x:V=>(f x-c)^2)=fun x=>(f x)^2-2*c*f x+c^2:=by funext x;ring
  have hF:Integrable (fun x:V=>(f x)^2) (sphereVolume n):=increment_smooth_integrable (hf.pow 2)
  have hfc:Integrable (fun x:V=>2*c*f x) (sphereVolume n):=(increment_smooth_integrable hf).const_mul _
  have hfc':Integrable (fun x:V=>(f x)^2-2*c*f x) (sphereVolume n):=hF.sub hfc
  have hc:Integrable (fun _:V=>c^2) (sphereVolume n):=integrable_const _
  rw [hEq,integral_add hfc' hc,integral_sub hF hfc,integral_const_mul,integral_const,
    smul_eq_mul,hMean,hW]
  nlinarith only [mul_nonneg (sq_nonneg c) (roundVolume_mass_pos n).le]

/-- Bounds for an actual centered mixed load. The constant is its true
volume mean, not an arbitrary chosen correction. -/
theorem increment_mixed_load_budget (hn:0<n):
    ∃ C:ℝ,0<C∧∀ (e:OrthonormalBasis (Fin (n+2)) ℝ V)(u:stabilizerCoordinates e (0:V))
      {a a':V→ℝ}(ha:ContDiff ℝ ∞ a)(ha':ContDiff ℝ ∞ a'),
      roundRestrict a ha.continuous∈powerSpan (zonalLinear n).range→
      roundRestrict a' ha'.continuous∈powerSpan (zonalLinear n).range→
      ∀ E B:ℝ,0≤E→0≤B→
      (∫x,‖a x‖^2∂sphereVolume n)≤E→
      (∫x,‖a' x‖^2∂sphereVolume n)≤E→
      (∫x,‖a x-a' x‖^2∂sphereVolume n)≤B^2*‖u‖^2*E→
      let U:=stabilizerExp e (0:V) u
      let G₀(x:V):ℝ:=a x-a' (stabilizerValue 0 U⁻¹ x)
      let hG₀:ContDiff ℝ ∞ G₀:=ha.sub (ha'.comp (stabilizerValue 0 U⁻¹).contDiff)
      let c:=roundAverage n (roundRestrict G₀ hG₀.continuous)
      ∃ b:SmoothSphereTests n,
        (∀ x:S,roundLaplacian b.val x=G₀ x-c) ∧
        (∫x,b.val x∂sphereVolume n)=0∧
        (∫x,‖roundGradient b.val x‖^2∂sphereVolume n)≤C*(1+B)^2*‖u‖^2*E∧
        (∫x,(b.val x)^2∂sphereVolume n)≤C*(1+B)^2*‖u‖^2*E∧
        ‖oneFormJetL2 (gradient b.val) (smooth_gradient_contDiff b.property)‖^2≤4*E ∧
        |c|≤W⁻¹*Real.sqrt W*B*‖u‖*Real.sqrt E:=by
  obtain ⟨C₀,P,hC₀,hP,hInv⟩:=increment_mixed_load_inverse (n:=n) hn
  let C:= (1+C₀)*(1+Real.sqrt P)^2
  have hCs:0<C:=by dsimp [C];positivity
  refine ⟨C,hCs,?_⟩
  intro e u a a' ha ha' hPoly hPoly' E B hE hB hA hA' hD
  dsimp only
  let U:=stabilizerExp e (0:V) u
  let I:=stabilizerValue (0:V) U⁻¹
  let G₀(x:V):ℝ:=a x-a' (I x)
  have hG:ContDiff ℝ ∞ G₀:=ha.sub (ha'.comp I.contDiff)
  let c:=roundAverage n (roundRestrict G₀ hG.continuous)
  let A:=‖u‖*Real.sqrt (∫x,‖a x‖^2∂sphereVolume n)+
    Real.sqrt P*Real.sqrt (∫x,‖a x-a' x‖^2∂sphereVolume n)
  have hA0:0≤A:=by dsimp[A];positivity
  have hA1:Real.sqrt (∫x,‖a x-a' x‖^2∂sphereVolume n)≤B*‖u‖*Real.sqrt E:=by
    refine (Real.sqrt_le_sqrt hD).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _)),Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hB,Real.sqrt_sq (norm_nonneg _)]
  have hA2:A≤(1+Real.sqrt P)*(1+B)*‖u‖*Real.sqrt E:=by
    dsimp[A]
    have h:=add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA) (norm_nonneg u))
      (mul_le_mul_of_nonneg_left hA1 (Real.sqrt_nonneg P))
    refine h.trans ?_
    have he: (1+Real.sqrt P)*(1+B)*‖u‖*Real.sqrt E-
        (‖u‖*Real.sqrt E+Real.sqrt P*(B*‖u‖*Real.sqrt E)) =
        (B+Real.sqrt P)*‖u‖*Real.sqrt E:=by ring
    apply sub_nonneg.mp
    change 0≤(1+Real.sqrt P)*(1+B)*‖u‖*Real.sqrt E-
        (‖u‖*Real.sqrt E+Real.sqrt P*(B*‖u‖*Real.sqrt E))
    rw [he]
    positivity
  have hA3:A^2≤(1+Real.sqrt P)^2*(1+B)^2*‖u‖^2*E:=by
    refine (pow_le_pow_left₀ hA0 hA2 2).trans_eq ?_
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hE]
  have hSq(f:V→ℝ): (fun x=>‖f x‖^2)=fun x=>(f x)^2:=by funext x;rw [Real.norm_eq_abs,sq_abs]
  have hArot:(∫x,(a' (I x))^2∂sphereVolume n)≤E:=by
    change (∫x,(a' (stabilizerValue 0 U⁻¹ x))^2∂sphereVolume n)≤E
    rw [increment_scalar_rotation_volume_sq U⁻¹ ha'.continuous,←hSq a']
    exact hA'
  have hGsq:(∫x,(G₀ x)^2∂sphereVolume n)≤4*E:=by
    have hP:(∫x,(G₀ x)^2∂sphereVolume n)≤
        ∫x,2*((a x)^2+(a' (I x))^2)∂sphereVolume n:=
      integral_mono (increment_smooth_integrable (hG.continuous.pow 2))
        (( (increment_smooth_integrable (ha.continuous.pow 2)).add
          (increment_smooth_integrable ((ha'.continuous.comp I.continuous).pow 2))).const_mul 2)
        (fun x=>by dsimp [G₀];nlinarith only [sq_nonneg (a x+a' (I x))])
    have h1:Integrable (fun x:V=>(a x)^2) (sphereVolume n):=increment_smooth_integrable (ha.continuous.pow 2)
    have h2:Integrable (fun x:V=>(a' (I x))^2) (sphereVolume n):=increment_smooth_integrable ((ha'.continuous.comp I.continuous).pow 2)
    rw [integral_const_mul,integral_add h1 h2,←hSq a] at hP
    linarith only [hP,hA,hArot]
  have hLs:(∫x,(G₀ x-c)^2∂sphereVolume n)≤4*E:=
    (increment_centered_scalar_sq hG.continuous).trans hGsq
  obtain ⟨b,hb,hb0,hGrad,hVal,hJet⟩:=hInv e u ha ha' hPoly hPoly'
  change (∫x,‖roundGradient b.val x‖^2∂sphereVolume n)≤A^2 at hGrad
  change (∫x,(b.val x)^2∂sphereVolume n)≤C₀*A^2 at hVal
  have hMeanEq:c=W⁻¹*(∫x,a x-a' x∂sphereVolume n):=by
    dsimp[c];rw [roundAverage_apply,integral_roundRestrict,div_eq_mul_inv,mul_comm]
    change W⁻¹*(∫x,a x-a' (I x)∂sphereVolume n)=_
    have h1:Integrable (fun x:V=>a' (I x)) (sphereVolume n):=increment_smooth_integrable (ha'.continuous.comp I.continuous)
    rw [integral_sub (increment_smooth_integrable ha.continuous) h1,integral_sub (increment_smooth_integrable ha.continuous) (increment_smooth_integrable ha'.continuous)]
    congr 2
    exact increment_scalar_rotation_integral U⁻¹ ha'.continuous
  have hW:(sphereVolume n).real univ=W:=by simp only [Measure.real,roundVolume_univ]
  letI:=finite_sphereVolume n
  have hCS:=abs_integral_inner_le_sq (increment_smooth_memLp (ha.continuous.sub ha'.continuous))
    (increment_smooth_memLp ((show Continuous (fun _ : V => (1:ℝ)) from continuous_const)))
  simp only [Real.inner_apply,mul_one,norm_one,one_pow,integral_const,smul_eq_mul,mul_one,hW] at hCS
  have hMean:|c|≤W⁻¹*Real.sqrt W*B*‖u‖*Real.sqrt E:=by
    rw [hMeanEq,abs_mul,abs_of_nonneg (inv_nonneg.mpr (roundVolume_mass_pos n).le)]
    change W⁻¹*|∫x:V,(a-a') x∂sphereVolume n|≤_
    calc
      _≤W⁻¹*(Real.sqrt (∫x:V,‖(a-a') x‖^2∂sphereVolume n)*Real.sqrt W):=
        mul_le_mul_of_nonneg_left hCS (inv_nonneg.mpr (roundVolume_mass_pos n).le)
      _≤W⁻¹*((B*‖u‖*Real.sqrt E)*Real.sqrt W):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA1 (Real.sqrt_nonneg W))
          (inv_nonneg.mpr (roundVolume_mass_pos n).le)
      _=_:=by ring
  refine ⟨b,hb,hb0,hGrad.trans (hA3.trans ?_),hVal.trans ?_,hJet.trans hLs,hMean⟩
  · change (1+Real.sqrt P)^2*(1+B)^2*‖u‖^2*E≤C*(1+B)^2*‖u‖^2*E
    dsimp only [C]
    have h0:0≤(1+Real.sqrt P)^2*(1+B)^2*‖u‖^2*E:=by positivity
    calc
      _=1*((1+Real.sqrt P)^2*(1+B)^2*‖u‖^2*E):=by ring
      _≤(1+C₀)*((1+Real.sqrt P)^2*(1+B)^2*‖u‖^2*E):=
        mul_le_mul_of_nonneg_right (by linarith only [hC₀]) h0
      _=_:=by ring
  · refine (mul_le_mul_of_nonneg_left hA3 hC₀.le).trans ?_
    change C₀*((1+Real.sqrt P)^2*(1+B)^2*‖u‖^2*E)≤C*(1+B)^2*‖u‖^2*E
    dsimp only [C]
    have h0:0≤(1+Real.sqrt P)^2*(1+B)^2*‖u‖^2*E:=by positivity
    calc
      _=C₀*((1+Real.sqrt P)^2*(1+B)^2*‖u‖^2*E):=by ring
      _≤(1+C₀)*((1+Real.sqrt P)^2*(1+B)^2*‖u‖^2*E):=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) h0
      _=_:=by ring

end YauGap.Rotation
