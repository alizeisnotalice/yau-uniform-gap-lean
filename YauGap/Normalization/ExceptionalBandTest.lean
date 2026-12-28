module

public import YauGap.Normalization.ExceptionalBandPair

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace
open YauGap.Intrinsic YauGap.Resolvent YauGap.Hodge

namespace YauGap.Normalization

variable {n : ℕ} {M : Set (E (n+2))}

def exceptionalPrimitiveCut (φ:ℝ→ℝ) (R:ℝ) (x:ℝ) := φ x*exceptionalBump R x

theorem exceptionalPrimitiveCut_deriv {φ:ℝ→ℝ} (hφ:ContDiff ℝ ∞ φ) (R x:ℝ) :
    deriv (exceptionalPrimitiveCut φ R) x =
      deriv φ x*exceptionalBump R x+φ x*deriv (exceptionalBump R) x := by
  exact (((hφ.differentiable (by simp) x).hasDerivAt.mul
    ((exceptionalBump_smooth R).differentiable (by simp) x).hasDerivAt).deriv)

theorem exceptionalPrimitiveCut_deriv_zero {φ:ℝ→ℝ} (hφ:ContDiff ℝ ∞ φ)
    (hzero:∀x,|x|≤1/8→φ x=0) {R x:ℝ} (hR:0<R) :
    (|x| < 1/8 ∨ 2*R < |x|)→deriv (exceptionalPrimitiveCut φ R) x=0 := by
  intro h
  rcases h with h|h
  · have hE : exceptionalPrimitiveCut φ R =ᶠ[𝓝 x] (fun _=>0) := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with y hy
      unfold exceptionalPrimitiveCut
      rw [hzero y hy.le,zero_mul]
    rw [hE.deriv_eq,deriv_const]
  · rw [exceptionalPrimitiveCut_deriv hφ,exceptionalBump_zero hR h.le,
      exceptionalBump_deriv_zero_outer hR h,mul_zero,mul_zero,add_zero]

/-- One fixed large radius and one fixed difference threshold. All
quantities are the actual integrals with the same physical area. The final
term isolates the cutoff derivative to the high band before taking limits. -/
theorem exceptional_band_fixed_estimate (hn:0<n) (hM:Hypersurface M)
    {κ:ℝ} (hκ:0<κ) {f d:E (n+2)→ℝ}
    (hf:ContDiff ℝ ∞ f) (hd:ContDiff ℝ ∞ d)
    (hmean:(∫ x,f x ∂areaProbability M)=0)
    {ε R η B D:ℝ} (hε:0<ε) (hR:4<R) (hη:0<η) (hB:0≤B) (hD:0≤D)
    (hbump:∀x:ℝ,|deriv amplitudeBump x|≤D)
    {φ:ℝ→ℝ} (hφ:ContDiff ℝ ∞ φ)
    (hφB:∀x,|φ x|≤B) (hzero:∀x,|x|≤1/8→φ x=0)
    (hder:∀x,0≤deriv φ x ∧ deriv φ x≤1)
    (hband:∀x,1/4 ≤ |x|→|x|≤4→1≤deriv φ x) :
    let μ := exceptionalArea M κ
    let E := ∫ x in {x | 1/8 ≤ |f x| ∧ |f x| ≤ 2*R},‖surfaceGradient M f x‖^2 ∂μ
    let J := ∫ x in {x | R ≤ |f x| ∧ |f x| ≤ 2*R},‖surfaceGradient M f x‖^2 ∂μ
    let U := ∫ x,(d x)^2 ∂μ
    let V := ∫ x,‖surfaceGradient M d x‖^2 ∂μ
    let L := D/(ε/2)
    let A := 1+B*(D/R)
    (∫ x in {x | 1/4≤f x ∧ f x≤4 ∧ ε < |d x|},‖surfaceGradient M f x‖^2 ∂μ)≤
      Real.sqrt (centeredIntrinsicDefect M μ ((n:ℝ)/2) f*(2*A^2*E+2*(B*L)^2*V))+
      ((n:ℝ)/2)*(2*R*B*(4/ε^2)*U)+(B*L)*(η*E+V/η)+(B*D/R)*J := by
  let μ := exceptionalArea M κ
  let S := {x | 1/8 ≤ |f x| ∧ |f x| ≤ 2*R}
  let T := {x | R ≤ |f x| ∧ |f x| ≤ 2*R}
  let X := {x | 1/4≤f x ∧ f x≤4 ∧ ε < |d x|}
  let E := ∫ x in S,‖surfaceGradient M f x‖^2 ∂μ
  let J := ∫ x in T,‖surfaceGradient M f x‖^2 ∂μ
  let U := ∫ x,(d x)^2 ∂μ
  let V := ∫ x,‖surfaceGradient M d x‖^2 ∂μ
  let L := D/(ε/2)
  let A := 1+B*(D/R)
  let F := exceptionalPrimitiveCut φ R
  let ζ := exceptionalCutoff ε
  let g x := ζ (d x)*F (f x)
  let p := surfaceGradient M f
  let v := surfaceGradient M d
  let b x := exceptionalBump R (f x)
  let db x := deriv (exceptionalBump R) (f x)
  let P x := ζ (d x)*deriv φ (f x)*b x*‖p x‖^2
  let N x := ζ (d x)*φ (f x)*db x*‖p x‖^2
  let W x := F (f x)*deriv ζ (d x)*⟪p x,v x⟫_ℝ
  have hRp : 0<R := by linarith
  have hL : 0≤L := by dsimp [L];positivity
  have hA : 0≤A := by dsimp [A];positivity
  have hF : ContDiff ℝ ∞ F := hφ.mul (exceptionalBump_smooth _)
  have hζ : ContDiff ℝ ∞ ζ := exceptionalCutoff_smooth _
  have hg : ContDiff ℝ ∞ g := (hζ.comp hd).mul (hF.comp hf)
  have hS : MeasurableSet S := (measurableSet_le measurable_const hf.continuous.abs.measurable).inter
    (measurableSet_le hf.continuous.abs.measurable measurable_const)
  have hT : MeasurableSet T := (measurableSet_le measurable_const hf.continuous.abs.measurable).inter
    (measurableSet_le hf.continuous.abs.measurable measurable_const)
  have hX : MeasurableSet X := (measurableSet_le measurable_const hf.continuous.measurable).inter
    ((measurableSet_le hf.continuous.measurable measurable_const).inter
      (measurableSet_lt measurable_const hd.continuous.abs.measurable))
  have hpCont := continuousOn_surfaceGradient hM.2.2.2.1 (hf.of_le (by simp))
  have hvCont := continuousOn_surfaceGradient hM.2.2.2.1 (hd.of_le (by simp))
  have hpI : Integrable (fun x=>‖p x‖^2) μ := exceptional_integrable hM (hpCont.norm.pow 2) κ
  have hvI : Integrable (fun x=>‖v x‖^2) μ := exceptional_integrable hM (hvCont.norm.pow 2) κ
  have hU : Integrable (fun x=>(d x)^2) μ := exceptional_integrable hM (hd.continuous.pow 2).continuousOn κ
  have hFbound (x:ℝ) : |F x|≤B := by
    unfold F exceptionalPrimitiveCut
    rw [abs_mul,abs_of_nonneg (exceptionalBump_range R x).1]
    exact (mul_le_mul_of_nonneg_left (exceptionalBump_range R x).2 (abs_nonneg _)).trans_eq (mul_one _) |>.trans (hφB _)
  have hFzero (x:YauGap.E (n+2)) (hx:x∉S) : F (f x)=0 := by
    have hh : |f x|<1/8 ∨ 2*R < |f x| := by
      by_cases h : (1/8:ℝ)≤|f x|
      · exact Or.inr (lt_of_not_ge (fun hh=>hx ⟨h,hh⟩))
      · exact Or.inl (lt_of_not_ge h)
    rcases hh with hh|hh
    · unfold F exceptionalPrimitiveCut;rw [hzero _ hh.le,zero_mul]
    · unfold F exceptionalPrimitiveCut;rw [exceptionalBump_zero hRp hh.le,mul_zero]
  have hFderiv (y:ℝ) : |deriv F y|≤A := by
    rw [exceptionalPrimitiveCut_deriv hφ]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (hder y).1,abs_of_nonneg (exceptionalBump_range R y).1]
    have h₁ := mul_le_mul (hder y).2 (exceptionalBump_range R y).2 (exceptionalBump_range R y).1 zero_le_one
    have h₂ := mul_le_mul (hφB y) (exceptionalBump_deriv_bound hbump hRp y) (abs_nonneg _) hB
    dsimp [A];linarith
  have hFderivzero (x:YauGap.E (n+2)) (hx:x∉S) : deriv F (f x)=0 := by
    exact exceptionalPrimitiveCut_deriv_zero hφ hzero hRp (by
      by_cases h : (1/8:ℝ)≤|f x|
      · exact Or.inr (lt_of_not_ge (fun hh=>hx ⟨h,hh⟩))
      · exact Or.inl (lt_of_not_ge h))
  have hz (x:ℝ) : 0≤ζ x ∧ ζ x≤1 := exceptionalCutoff_range ε x
  have hzd (x:ℝ) : |deriv ζ x|≤L := exceptionalCutoff_deriv_bound hbump hε x
  have hPnon (x:YauGap.E (n+2)) : 0≤P x := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (hz _).1 (hder _).1) (exceptionalBump_range R _).1) (sq_nonneg _)
  have hPInt : Integrable P μ := by
    apply exceptional_integrable hM _ κ
    exact (((hζ.continuous.comp hd.continuous).mul
      ((hφ.continuous_deriv (by simp)).comp hf.continuous)).mul
      ((exceptionalBump_smooth R).continuous.comp hf.continuous)).continuousOn.mul (hpCont.norm.pow 2)
  have hNInt : Integrable N μ := by
    apply exceptional_integrable hM _ κ
    exact (((hζ.continuous.comp hd.continuous).mul (hφ.continuous.comp hf.continuous)).mul
      (((exceptionalBump_smooth R).continuous_deriv (by simp)).comp hf.continuous)).continuousOn.mul (hpCont.norm.pow 2)
  have hWInt : Integrable W μ := by
    apply exceptional_integrable hM _ κ
    exact ((hF.continuous.comp hf.continuous).mul ((hζ.continuous_deriv (by simp)).comp hd.continuous)).continuousOn.mul
      (hpCont.inner hvCont)
  have hExc : (∫ x in X,‖p x‖^2 ∂μ)≤∫ x,P x ∂μ := by
    rw [←integral_indicator hX]
    apply integral_mono (hpI.indicator hX) hPInt
    intro x
    by_cases hx:x∈X
    · have hx' : 1/4≤f x ∧ f x≤4 ∧ ε < |d x| := hx
      have hfpos : 0≤f x := by linarith [hx'.1]
      have ha : 1≤deriv φ (f x) := hband _ (by rw [abs_of_nonneg hfpos];exact hx'.1) (by rw [abs_of_nonneg hfpos];exact hx'.2.1)
      have hEq : ζ (d x)=1 := exceptionalCutoff_one hε hx'.2.2.le
      have hBump : b x=1 := exceptionalBump_one hRp (by rw [abs_of_nonneg hfpos];linarith [hx'.2.1])
      rw [indicator_of_mem hx]
      dsimp only [P]
      rw [hEq,hBump,one_mul,mul_one]
      exact le_mul_of_one_le_left (sq_nonneg _) ha
    · rw [indicator_of_notMem hx];exact hPnon x
  have hNbd : |∫ x,N x ∂μ|≤(B*D/R)*J := by
    have hdom := (hpI.const_mul (B*D/R)).indicator hT
    have h := norm_integral_le_of_norm_le (f:=N) hdom (ae_of_all μ (fun x=>by
      rw [Real.norm_eq_abs]
      by_cases hx:x∈T
      · rw [indicator_of_mem hx]
        have hAbs : |N x|=ζ (d x)*|φ (f x)| * |db x| *‖p x‖^2 := by
          dsimp only [N]
          simp only [abs_mul,abs_of_nonneg (hz (d x)).1,abs_of_nonneg (sq_nonneg ‖p x‖)]
        rw [hAbs]
        change ζ (d x)*|φ (f x)| * |db x| *‖p x‖^2≤(B*D/R)*‖p x‖^2
        have h1 := mul_le_mul (hz (d x)).2 (hφB (f x)) (abs_nonneg _) zero_le_one
        have h2 := mul_le_mul h1 (exceptionalBump_deriv_bound hbump hRp (f x)) (abs_nonneg _) (by positivity : 0≤1*B)
        exact (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq (by ring)
      · have hx' : |f x|<R ∨ 2*R < |f x| := by
          by_cases h : R≤|f x|
          · exact Or.inr (lt_of_not_ge (fun hh=>hx ⟨h,hh⟩))
          · exact Or.inl (lt_of_not_ge h)
        rw [indicator_of_notMem hx]
        have he : db x=0 := hx'.elim (exceptionalBump_deriv_zero_inner hRp) (exceptionalBump_deriv_zero_outer hRp)
        simp [N,he]))
    simpa only [Real.norm_eq_abs,integral_indicator hT,integral_const_mul] using h
  have hWbd : |∫ x,W x ∂μ|≤(B*L)*(η*E+V/η) := by
    let dom x := (B*L)*(η*S.indicator (fun y=>‖p y‖^2) x+‖v x‖^2/η)
    have hdom : Integrable dom μ := (((hpI.indicator hS).const_mul η).add (hvI.div_const η)).const_mul (B*L)
    have h := norm_integral_le_of_norm_le (f:=W) hdom (ae_of_all μ (fun x=>by
      rw [Real.norm_eq_abs]
      by_cases hx:x∈S
      · dsimp only [W,dom]
        rw [indicator_of_mem hx,abs_mul,abs_mul]
        have h1 := mul_le_mul (hFbound (f x)) (hzd (d x)) (abs_nonneg _) hB
        have h2 := mul_le_mul h1 (abs_real_inner_le_norm (p x) (v x)) (abs_nonneg _) (mul_nonneg hB hL)
        have hY : ‖p x‖*‖v x‖≤η*‖p x‖^2+‖v x‖^2/η := by
          have hh : ‖p x‖*‖v x‖≤(η^2*‖p x‖^2+‖v x‖^2)/η := by
            apply (le_div_iff₀ hη).mpr
            nlinarith [sq_nonneg (η*‖p x‖-‖v x‖),
              mul_nonneg hη.le (mul_nonneg (norm_nonneg (p x)) (norm_nonneg (v x)))]
          exact hh.trans_eq (by field_simp <;> ring)
        exact h2.trans (mul_le_mul_of_nonneg_left hY (mul_nonneg hB hL))
      · dsimp only [W,dom]
        rw [hFzero x hx,zero_mul,zero_mul,abs_zero,indicator_of_notMem hx]
        positivity))
    rw [Real.norm_eq_abs] at h
    unfold dom at h
    rw [integral_const_mul,integral_add ((hpI.indicator hS).const_mul η) (hvI.div_const η),
      integral_const_mul,integral_div,integral_indicator hS] at h
    exact h
  have hgEnergy : (∫ x,‖surfaceGradient M g x‖^2 ∂μ)≤2*A^2*E+2*(B*L)^2*V := by
    let dom x := (2*A^2)*S.indicator (fun y=>‖p y‖^2) x+(2*(B*L)^2)*‖v x‖^2
    have hdom : Integrable dom μ := ((hpI.indicator hS).const_mul _).add (hvI.const_mul _)
    have hgI := exceptional_integrable hM ((continuousOn_surfaceGradient hM.2.2.2.1 (hg.of_le (by simp))).norm.pow 2) κ
    have hh := integral_mono hgI hdom (fun x=>by
      change ‖surfaceGradient M (fun y=>ζ (d y)*F (f y)) x‖^2≤dom x
      rw [exceptional_test_gradient hf hd hF hζ]
      change ‖(ζ (d x)*deriv F (f x))•p x+(F (f x)*deriv ζ (d x))•v x‖^2≤dom x
      have h1 : ‖(F (f x)*deriv ζ (d x))•v x‖≤(B*L)*‖v x‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hFbound _) (hzd _) (abs_nonneg _) hB) (norm_nonneg _)
      by_cases hx:x∈S
      · have h2 : ‖(ζ (d x)*deriv F (f x))•p x‖≤A*‖p x‖ := by
          rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hz _).1]
          exact mul_le_mul_of_nonneg_right ((mul_le_mul (hz _).2 (hFderiv _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) (norm_nonneg _)
        have hnrm := (norm_add_le _ _).trans (add_le_add h2 h1)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hnrm 2
        dsimp only [dom];rw [indicator_of_mem hx]
        nlinarith only [hsq,sq_nonneg (A*‖p x‖-(B*L)*‖v x‖)]
      · dsimp only [dom]
        rw [indicator_of_notMem hx,hFderivzero x hx, mul_zero,zero_smul,zero_add]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith only [hsq,sq_nonneg ((B*L)*‖v x‖)])
    unfold dom at hh
    rw [integral_add ((hpI.indicator hS).const_mul _) (hvI.const_mul _),integral_const_mul,
      integral_const_mul,integral_indicator hS] at hh
    exact hh
  have hgMass : |∫ x,f x*g x ∂μ|≤2*R*B*(4/ε^2)*U := by
    have hdom := hU.const_mul (2*R*B*(4/ε^2))
    have h := norm_integral_le_of_norm_le (f:=fun x=>f x*g x) hdom (ae_of_all μ (fun x=>by
      rw [Real.norm_eq_abs]
      by_cases hx:x∈S
      · have hx' : 1/8 ≤ |f x| ∧ |f x| ≤ 2*R := hx
        dsimp only [g]
        rw [abs_mul,abs_mul,abs_of_nonneg (hz _).1]
        have h1 := mul_le_mul (exceptionalCutoff_le_square hε (d x)) (hFbound (f x)) (abs_nonneg _) (by positivity : 0≤(4/ε^2)*(d x)^2)
        exact (mul_le_mul hx'.2 h1 (mul_nonneg (hz _).1 (abs_nonneg _)) (by positivity : 0≤2*R)).trans_eq (by ring)
      · rw [show g x=0 by simp [g,hFzero x hx],mul_zero,abs_zero]
        positivity))
    simpa only [Real.norm_eq_abs,integral_const_mul] using h
  have hPair : (∫ x,⟪p x,surfaceGradient M g x⟫_ℝ ∂μ)=
      (∫ x,P x ∂μ)+(∫ x,N x ∂μ)+(∫ x,W x ∂μ) := by
    rw [←integral_add hPInt hNInt]
    change _=(∫ x,(P+N) x ∂μ)+(∫ x,W x ∂μ)
    rw [←integral_add (hPInt.add hNInt) hWInt]
    apply integral_congr_ae
    filter_upwards [] with x
    change ⟪p x,surfaceGradient M (fun y=>ζ (d y)*F (f y)) x⟫_ℝ=_
    rw [exceptional_test_gradient hf hd hF hζ,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,exceptionalPrimitiveCut_deriv hφ]
    dsimp [P,N,W,b,db,p,v]
    ring
  have hr := exceptional_residual_sq_le hM hn hκ hf hg hmean
  let df := centeredIntrinsicDefect M μ ((n:ℝ)/2) f
  have hdf : 0≤df := by
    dsimp [df,μ]
    rw [←exceptional_area_eq_selected hM hκ]
    exact centeredIntrinsicDefect_selectedMeasure_nonneg hM hn (Real.sqrt_pos.mpr (mul_pos hκ (area_pos hM))) (by norm_num) hf
  have hr' := hr.trans (mul_le_mul_of_nonneg_left hgEnergy hdf)
  have hRhs : 0≤df*(2*A^2*E+2*(B*L)^2*V) := (sq_nonneg _).trans hr'
  have hAbs : |(∫ x,⟪p x,surfaceGradient M g x⟫_ℝ ∂μ)-((n:ℝ)/2)*(∫ x,f x*g x ∂μ)|≤
      Real.sqrt (df*(2*A^2*E+2*(B*L)^2*V)) := by
    rw [←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hr'
  have h := (le_abs_self _).trans hAbs
  rw [hPair] at h
  have hNlow := (neg_abs_le (∫ x,N x ∂μ)).trans' (neg_le_neg hNbd)
  have hWlow := (neg_abs_le (∫ x,W x ∂μ)).trans' (neg_le_neg hWbd)
  have hMass := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hgMass) (show 0≤(n:ℝ)/2 by positivity)
  change (∫ x in X,‖p x‖^2 ∂μ)≤ Real.sqrt (df*(2*A^2*E+2*(B*L)^2*V))+
      ((n:ℝ)/2)*(2*R*B*(4/ε^2)*U)+(B*L)*(η*E+V/η)+(B*D/R)*J
  linarith only [hExc,h,hNlow,hWlow,hMass]

end YauGap.Normalization
