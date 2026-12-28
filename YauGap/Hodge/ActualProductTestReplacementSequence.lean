module
public import YauGap.Hodge.ActualProductTestReplacementFixed

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
  YauGap.Resolvent YauGap.Normal YauGap.Frequency YauGap.Normalization YauGap.Intrinsic YauGap.Spectral
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The two replacement limits really follow from the same selected
normal packet and the actual uniform cutoff/compact potential bounds.
The exceptional-band energy, not a hypothetical uniform global bound
on all trace gradients, supplies the vanishing weighted factor. -/
theorem actualProduct_selected_replacement {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:0<n)
    (ι:ℕ→Type*)[∀i,Fintype (ι i)]
    (a χ:∀i,ι i→V→ℝ)(A:∀i k,ActualProductWeakCoefficientData (M (P.k i)) (a i k))
    (K:∀i,ι i→ℝ≥0)(hχ:∀i k,LipschitzOnWith (K i k) (χ i k) (unitSphere n))
    (φ:∀i,ι i→ℝ→ℝ)(hφ:∀i k,ContDiff ℝ ∞ (φ i k))
    {C L W₀:ℝ}(hC:0≤C)(hL:0≤L)(hW₀:0≤W₀)(N:ℕ)
    (hRange:∀i k x,0≤χ i k x∧χ i k x≤1)
    (hOverlap:∀i,∀x∈M (P.k i),((univ:Finset (ι i)).filter (fun k=>χ i k x≠0)).card≤N)
    (hBand:∀i,∀x∈M (P.k i),∀k,χ i k x≠0→(P.filtered hn).f i x∈Icc (1/4:ℝ) 4)
    (ha:∀i,∀x∈M (P.k i),∀k,χ i k x≠0→|a i k x|≤C)
    (hP:∀i k (v u:ℝ),|deriv (φ i k) v-deriv (φ i k) u|≤L*min 1 |v-u|)
    (hQ:∀i k (v u:ℝ),|deriv (deriv (φ i k)) v-deriv (deriv (φ i k)) u|≤L*min 1 |v-u|)
    (hV:∀i k u,|deriv (deriv (φ i k)) u|≤L)
    (hCutGrad:∀ᶠ i in atTop,∑k,∫x,‖intrinsicTraceGradient (M (P.k i)) (χ i k) x‖^2∂(P.filtered hn).area i≤W₀)
    (hCutVal:∀ᶠ i in atTop,∑k,∫x,(χ i k x)^2∂(P.filtered hn).area i≤W₀)
    (hY:∀ᶠ i in atTop,
      ∫x,‖actualProductTrace (M (P.k i)) (a i) (fun k y=>χ i k y*deriv (φ i k) (((P.filtered hn).A i).value y)) x‖^2∂(P.filtered hn).area i≤W₀):
    let Q:=P.filtered hn
    let bf(i:ℕ)(k:ι i)(x:V):=χ i k x*deriv (φ i k) (Q.f i x)
    let bw(i:ℕ)(k:ι i)(x:V):=χ i k x*deriv (φ i k) ((Q.A i).value x)
    Tendsto (fun i=>(∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,actualProductTrace (Q.M i) (a i) (bf i) x⟫_ℝ∂Q.area i)-
        (∫x,⟪surfaceGradient (Q.M i) (Q.a i) x,actualProductTrace (Q.M i) (a i) (bw i) x⟫_ℝ∂Q.area i))
      atTop (𝓝 0)∧
    Tendsto (fun i=>(∫x,Q.f i x*actualProductScalarSum (a i) (bf i) x∂Q.area i)-
        (∫x,Q.f i x*actualProductScalarSum (a i) (bw i) x∂Q.area i)) atTop (𝓝 0):=by
  classical
  dsimp only
  let Q:=P.filtered hn
  let bf(i:ℕ)(k:ι i)(x:V):=χ i k x*deriv (φ i k) (Q.f i x)
  let bw(i:ℕ)(k:ι i)(x:V):=χ i k x*deriv (φ i k) ((Q.A i).value x)
  let S(i:ℕ):Set V:={x|Q.f i x∈Icc (1/4:ℝ) 4}
  let F(i:ℕ):V→ℝ:=(S i).indicator (fun x=>‖surfaceGradient (Q.M i) (Q.f i) x‖)
  let U(i:ℕ)(x:V):ℝ:=|Q.f i x-Q.a i x|
  let J(i:ℕ)(x:V):ℝ:=‖surfaceGradient (Q.M i) (Q.f i) x-surfaceGradient (Q.M i) (Q.a i) x‖
  let W(i:ℕ)(x:V):ℝ:=F i x*actualProduct_differenceWeight (Q.a i) (Q.f i) x
  let B(i:ℕ)(x:V):ℝ:=∑k,‖intrinsicTraceGradient (Q.M i) (χ i k) x‖
  let T(i:ℕ)(x:V):ℝ:=∑k,χ i k x
  let Y(i:ℕ)(x:V):ℝ:=‖actualProductTrace (Q.M i) (a i) (bw i) x‖
  let e(g:ℕ→V→ℝ)(i:ℕ):ℝ:=Real.sqrt (∫x,g i x^2∂Q.area i)
  have epos(g:ℕ→V→ℝ)(i:ℕ):0≤e g i:=Real.sqrt_nonneg _
  have hS(i:ℕ):MeasurableSet (S i):=(Q.hf i).continuous.measurable isClosed_Icc.measurableSet
  have hFE(i:ℕ):(∫x,F i x^2∂Q.area i)=∫x in S i,‖surfaceGradient (Q.M i) (Q.f i) x‖^2∂Q.area i:=by
    rw[←integral_indicator (hS i)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈S i <;> simp[F,hx]
  have hWE(i:ℕ):(∫x,W i x^2∂Q.area i)=∫x in S i,‖surfaceGradient (Q.M i) (Q.f i) x‖^2*(actualProduct_differenceWeight (Q.a i) (Q.f i) x)^2∂Q.area i:=by
    rw[←integral_indicator (hS i)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx:x∈S i <;> simp[F,W,hx,mul_pow]
  obtain ⟨G,hG,hGF⟩:=selectedF_intrinsic_bands P hn
  have hFbd(i:ℕ):e F i≤Real.sqrt G:=Real.sqrt_le_sqrt ((hFE i).le.trans (hGF i).2)
  have hWt:Tendsto (e W) atTop (𝓝 0):=by
    have he:=actualProduct_selected_weighted_band P hn
    rw[show (0:ℝ)=Real.sqrt 0 by simp]
    apply (Real.continuous_sqrt.continuousAt.tendsto.comp he).congr
    intro i
    unfold e
    rw[hWE]
    rfl
  have hd:=actualProduct_selected_difference P hn
  have hUt:Tendsto (e U) atTop (𝓝 0):=by
    rw[show (0:ℝ)=Real.sqrt 0 by simp]
    apply (Real.continuous_sqrt.continuousAt.tendsto.comp hd.1).congr
    intro i
    change Real.sqrt (∫x,(Q.a i x-Q.f i x)^2∂Q.area i)=Real.sqrt (∫x,U i x^2∂Q.area i)
    unfold U
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards with x
    rw[sq_abs]
    ring
  have hJt:Tendsto (e J) atTop (𝓝 0):=by
    rw[show (0:ℝ)=Real.sqrt 0 by simp]
    apply (Real.continuous_sqrt.continuousAt.tendsto.comp hd.2).congr
    intro i
    change Real.sqrt (∫x,‖surfaceGradient (Q.M i) (Q.a i) x-surfaceGradient (Q.M i) (Q.f i) x‖^2∂Q.area i)=Real.sqrt (∫x,J i x^2∂Q.area i)
    unfold J
    apply congrArg Real.sqrt
    apply integral_congr_ae
    filter_upwards with x
    rw[norm_sub_rev]
  have hFix(i:ℕ):=
    actualProduct_profile_replacement_fixed (Q.hM i) (Q.hc i) (Q.hf i) (Q.ha i) (Q.A i)
      (a i) (χ i) (A i) (K i) (hχ i) (φ i) (hφ i) hC hL (P.hκ i).le N
      (hRange i) (hOverlap i) (hBand i) (ha i) (hP i) (hQ i) (hV i)
  have hBound:∀ᶠ i in atTop,e B i≤Real.sqrt ((N:ℝ)*W₀)∧e T i≤Real.sqrt ((N:ℝ)*W₀)∧e Y i≤Real.sqrt W₀:=by
    filter_upwards[hCutGrad,hCutVal,hY] with i hCG hCV hY'
    exact ⟨Real.sqrt_le_sqrt ((hFix i).2.2.1.trans (mul_le_mul_of_nonneg_left hCG (Nat.cast_nonneg N))),
      Real.sqrt_le_sqrt ((hFix i).2.2.2.trans (mul_le_mul_of_nonneg_left hCV (Nat.cast_nonneg N))),Real.sqrt_le_sqrt hY'⟩
  let E(i:ℕ):ℝ:=C*L*(e W i*Real.sqrt ((N:ℝ)*W₀)+(N:ℝ)*(e W i*Real.sqrt G)+(N:ℝ)*(Real.sqrt G*e J i))+e J i*Real.sqrt W₀
  let D(i:ℕ):ℝ:=(4*C*L)*(e U i*Real.sqrt ((N:ℝ)*W₀))
  have hEt:Tendsto E atTop (𝓝 0):=by
    have he:=((((hWt.mul_const (Real.sqrt ((N:ℝ)*W₀))).add ((hWt.mul_const (Real.sqrt G)).const_mul (N:ℝ))).add
      ((hJt.const_mul (Real.sqrt G)).const_mul (N:ℝ))).const_mul (C*L)).add (hJt.mul_const (Real.sqrt W₀))
    simpa only[E,zero_mul,mul_zero,zero_add] using he
  have hDt:Tendsto D atTop (𝓝 0):=by
    simpa only[D,zero_mul,mul_zero] using ((hUt.mul_const (Real.sqrt ((N:ℝ)*W₀))).const_mul (4*C*L))
  constructor
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ hEt
    filter_upwards[hBound] with i hi
    rw[Real.norm_eq_abs]
    refine (hFix i).1.trans ?_
    change C*L*(e W i*e B i+(N:ℝ)*(e W i*e F i)+(N:ℝ)*(e F i*e J i))+e J i*e Y i≤E i
    exact add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi.1 (epos W i))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hFbd i) (epos W i)) (Nat.cast_nonneg N)))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hFbd i) (epos J i)) (Nat.cast_nonneg N)))
      (mul_nonneg hC hL)) (mul_le_mul_of_nonneg_left hi.2.2 (epos J i))
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ hDt
    filter_upwards[hBound] with i hi
    rw[Real.norm_eq_abs]
    exact (hFix i).2.1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hi.2.1 (epos U i)) (by positivity))

end YauGap.Hodge
