module

public import YauGap.Sampling.LocalGreenDerivativeValue
public import YauGap.Sampling.LocalGreenDerivativeDifference
public import YauGap.Sampling.LocalGreenDerivativeCritical
public import YauGap.Sampling.LocalGreenDerivativeIntegral

/-! # Literal local logarithmic modulus of the actual spherical Green potential -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Rotation

variable {n : ℕ}

def localGreenValue (n : ℕ) (p y : E (n+2)) : ℝ :=
  sphericalGlobalGreenRadial (E (n+2)) n (localGreenAngle p y)

def localGreenValueConst (n : ℕ) : ℝ :=
  ((Real.pi/2)^n/(sphericalRadialAreaRatio (E (n+2)) n*((n:ℝ)-1)))*
    (2:ℝ)^((n:ℝ)-1)

def localGreenDiffConst (n : ℕ) : ℝ :=
  (Real.pi/2)*(4:ℝ)^n/sphericalRadialAreaRatio (E (n+2)) n

theorem localGreenValue_measurable (p : E (n+2)) : Measurable (localGreenValue n p) :=
  (sphericalGlobalGreen_measurable n).comp
    (Real.continuous_arccos.comp (continuous_id.inner (𝕜:=ℝ) continuous_const)).measurable

theorem localGreenValueConst_pos (hn : 2≤n) : 0<localGreenValueConst n := by
  have hω : 0<sphericalRadialAreaRatio (E (n+2)) n:=sphericalRadialAreaRatio_pos n
  have hn' : 1<(n:ℝ):=by exact_mod_cast (show 1<n by omega)
  unfold localGreenValueConst
  positivity

theorem localGreenDiffConst_pos (n : ℕ) : 0<localGreenDiffConst n := by
  have hω : 0<sphericalRadialAreaRatio (E (n+2)) n:=sphericalRadialAreaRatio_pos n
  unfold localGreenDiffConst
  positivity

/-- The actual kernel, including its chosen diagonal value zero, is
dominated by the measurable inverse-power row on any near cap. -/
theorem localGreen_value_row_bound (hn : 2≤n) {p y : E (n+2)}
    (hp : ‖p‖=1) (hy : ‖y‖=1) {R : ℝ} (hr : dist y p<2*R)
    (hr1 : dist y p≤1) :
    ENNReal.ofReal |localGreenValue n p y|≤
      ENNReal.ofReal (localGreenValueConst n)*localInversePower ((n:ℝ)-1) R p y := by
  by_cases h : dist y p=0
  · have he : y=p:=dist_eq_zero.mp h
    subst y
    have ha : localGreenAngle p p=0 := by simp [localGreenAngle,real_inner_self_eq_norm_sq,hp]
    unfold localGreenValue
    rw [ha,sphericalGlobalGreenRadial,greenFluxPrimitive,if_neg (by simp),abs_zero,ENNReal.ofReal_zero]
    exact zero_le
  · have hr0 : 0<dist y p:=lt_of_le_of_ne dist_nonneg (Ne.symm h)
    have hV:=localGreen_value_size n hn (EuclideanSpace.basisFun (Fin (n+2)) ℝ)
      hp hy (by rwa [dist_comm]) (by rwa [dist_comm])
    rw [dist_comm p y] at hV
    have hy' : (p,y)∈{z:E (n+2)×E (n+2) | 0<dist z.2 z.1∧dist z.2 z.1<2*R}:=⟨hr0,hr⟩
    rw [localInversePower,indicator_of_mem hy',←ENNReal.ofReal_mul (localGreenValueConst_pos hn).le]
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [localGreenValue,localGreenValueConst,show 1-(n:ℝ)=-((n:ℝ)-1) by ring] using hV)

def localGreenPotential (n : ℕ) (η : Measure (E (n+2))) (S : Set (E (n+2))) (charge : E (n+2)→ℝ) (p : E (n+2)) : ℝ :=
  ∫ y in S,charge y*localGreenValue n p y∂η

/-- Actual locally supported potential of a bounded charge is integrable
even at points on the surface, by the first-order row bound. -/
theorem localGreenPotential_integrable (hn : 2≤n) (η : Measure (E (n+2)))
    (S : Set (E (n+2))) (hS : MeasurableSet S)
    {p : E (n+2)} (hp : ‖p‖=1) {R K B : ℝ} (hR : 0<R) (hR1 : R≤1)
    (hK : 0≤K) (hB : 0≤B)
    (hSp : ∀y∈S,‖y‖=1∧dist y p<R)
    (hGrowth : ∀ s:ℝ,0<s→s≤R→η (closedBall p s)≤ENNReal.ofReal (K*s^n))
    (charge : E (n+2)→ℝ) (hm : Measurable charge) (hCharge : ∀y∈S,|charge y|≤B) :
    IntegrableOn (fun y=>charge y*localGreenValue n p y) S η := by
  let ν:=η.restrict S
  let C:=localGreenValueConst n
  have hC : 0<C:=localGreenValueConst_pos hn
  have hPd : ∀ᵐ y∂ν,ENNReal.ofReal ‖charge y*localGreenValue n p y‖≤
      ENNReal.ofReal (B*C)*localInversePower ((n:ℝ)-1) (R/2) p y := by
    filter_upwards [ae_restrict_mem (μ:=η) hS] with y hy
    have hV := localGreen_value_row_bound hn hp (hSp y hy).1
      (by linarith [(hSp y hy).2] : dist y p<2*(R/2))
      ((hSp y hy).2.le.trans hR1)
    rw [Real.norm_eq_abs,abs_mul,ENNReal.ofReal_mul (abs_nonneg _),ENNReal.ofReal_mul hB,mul_assoc]
    gcongr; exact hCharge y hy
  have hMeas : AEStronglyMeasurable (fun y=>charge y*localGreenValue n p y) ν :=
    (hm.mul (localGreenValue_measurable p)).aestronglyMeasurable
  refine ⟨hMeas, (hasFiniteIntegral_iff_norm _).mpr ?_⟩
  have hGr (s : ℝ) (hs : 0<s) (hsR : s≤2*(R/2)) :
      η (ball p s)≤ENNReal.ofReal (K*s^n):=
    (measure_mono ball_subset_closedBall).trans (hGrowth s hs (by linarith))
  have hRow := localInversePower_firstOrder_bound η n (by omega) p hK (half_pos hR) hGr
  calc
    _≤∫⁻ y,ENNReal.ofReal (B*C)*localInversePower ((n:ℝ)-1) (R/2) p y∂ν :=
      lintegral_mono_ae hPd
    _=ENNReal.ofReal (B*C)*(∫⁻ y,localInversePower ((n:ℝ)-1) (R/2) p y∂ν) :=
      lintegral_const_mul _ ((measurable_localInversePower _ _).comp (measurable_const.prodMk measurable_id))
    _≤ENNReal.ofReal (B*C)*(∫⁻ y,localInversePower ((n:ℝ)-1) (R/2) p y∂η) :=
      by gcongr; exact Measure.restrict_le_self
    _≤ENNReal.ofReal (B*C)*ENNReal.ofReal (K*2^n*2*(R/2)):=by gcongr
    _<∞:=ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Genuine scalar log modulus: near sources are bounded by two first-order
potential rows; far source differences use the critical layer-cake row.
Only the actual local growth, true scalar Green function and bounded
charge are used, without a bound on total area or sheet count. -/
theorem localGreenPotential_log_modulus (hn : 2≤n) :
    ∃ C : ℝ,0<C ∧ ∀ (η:Measure (E (n+2))) (S:Set (E (n+2))) (hS:MeasurableSet S)
      (x z:E (n+2)) (hx:‖x‖=1) (hz:‖z‖=1)
      {R K B:ℝ},0<R→R≤1→0≤K→0≤B→
      0<dist x z→3*dist x z≤R→
      (∀ y∈S,‖y‖=1∧dist y x<R∧dist y z<R)→
      (∀p∈({x,z}:Set (E (n+2))),∀s:ℝ,0<s→s≤R→η (closedBall p s)≤ENNReal.ofReal (K*s^n))→
      ∀charge:E (n+2)→ℝ,Measurable charge→(∀y∈S,|charge y|≤B)→
      |localGreenPotential n η S charge x-localGreenPotential n η S charge z|≤
        C*K*B*dist x z*(1+Real.log (R/dist x z)) := by
  let Cv:=localGreenValueConst n
  let Cd:=localGreenDiffConst n
  have hCv : 0<Cv:=localGreenValueConst_pos hn
  have hCd : 0<Cd:=localGreenDiffConst_pos n
  let C := 6*Cv*2^n+Cd*((n:ℝ)+1)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro η S hS x z hx hz R K B hR hR1 hK hB hd hdR hSp hGrowth charge hm hCharge
  let d:=dist x z
  let ν:=η.restrict S
  let J : E (n+2)→ℝ≥0∞ :=
    {y | 2*d≤dist y x∧dist y x≤R}.indicator (fun y=>ENNReal.ofReal (dist y x^(-(n:ℝ))))
  let I₁ := localInversePower ((n:ℝ)-1) (3*d/2) x
  let I₂ := localInversePower ((n:ℝ)-1) (3*d/2) z
  have hxG := hGrowth x (by simp)
  have hzG := hGrowth z (by simp)
  have hIx := localGreenPotential_integrable hn η S hS hx hR hR1 hK hB
    (fun y hy=>⟨(hSp y hy).1,(hSp y hy).2.1⟩) hxG charge hm hCharge
  have hIz := localGreenPotential_integrable hn η S hS hz hR hR1 hK hB
    (fun y hy=>⟨(hSp y hy).1,(hSp y hy).2.2⟩) hzG charge hm hCharge
  let f y := charge y*(localGreenValue n x y-localGreenValue n z y)
  have hF : ∀ᵐ y∂ν, ENNReal.ofReal ‖f y‖≤
      ENNReal.ofReal (B*Cv)*(I₁ y+I₂ y)+ENNReal.ofReal (B*Cd*d)*J y := by
    filter_upwards [ae_restrict_mem (μ:=η) hS] with y hy
    have hY:=hSp y hy
    by_cases hNear : dist y x<2*d ∨ dist y z<2*d
    · have hN₁ : dist y x<3*d:=by
        rcases hNear with h|h
        · linarith
        · linarith [dist_triangle y z x,dist_comm z x]
      have hN₂ : dist y z<3*d:=by
        rcases hNear with h|h
        · linarith [dist_triangle y x z]
        · linarith
      have hV₁ := localGreen_value_row_bound hn hx hY.1 (R:=3*d/2)
        (by linarith) (hY.2.1.le.trans hR1)
      have hV₂ := localGreen_value_row_bound hn hz hY.1 (R:=3*d/2)
        (by linarith) (hY.2.2.le.trans hR1)
      rw [Real.norm_eq_abs,show f y=charge y*(localGreenValue n x y-localGreenValue n z y) from rfl,
        abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]
      have hTr := ENNReal.ofReal_le_ofReal (abs_sub (localGreenValue n x y) (localGreenValue n z y))
      rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at hTr
      have hTr' := hTr.trans (add_le_add hV₁ hV₂)
      change _≤_
      calc
        _≤ENNReal.ofReal B*(ENNReal.ofReal Cv*I₁ y+ENNReal.ofReal Cv*I₂ y) :=
          by gcongr; exact hCharge y hy
        _=ENNReal.ofReal (B*Cv)*(I₁ y+I₂ y):=by rw [←mul_add,←mul_assoc,←ENNReal.ofReal_mul hB]
        _≤_:=le_add_of_nonneg_right zero_le
    · have hFar₁ : 2*d≤dist y x := le_of_not_gt (fun h=>hNear (Or.inl h))
      have hFar₂ : 2*d≤dist y z := le_of_not_gt (fun h=>hNear (Or.inr h))
      have hr : 0<dist x y:=by rw [dist_comm]; linarith
      have hV:=localGreen_value_difference n (EuclideanSpace.basisFun (Fin (n+2)) ℝ) hx hz hY.1
        hr (by rw [dist_comm]; exact hY.2.1.le.trans hR1)
        (by rw [dist_comm]; exact hY.2.2.le.trans hR1)
        (by rw [dist_comm x y]; linarith)
      have hJ : y∈{y:E (n+2) | 2*d≤dist y x∧dist y x≤R}:=⟨hFar₁,hY.2.1.le⟩
      have hVa : |localGreenValue n x y-localGreenValue n z y|≤(Cd*d)*(dist y x)^(-(n:ℝ)) := by
        rw [Real.rpow_neg dist_nonneg,Real.rpow_natCast,←div_eq_mul_inv]
        exact (by simpa only [localGreenValue,Cd,localGreenDiffConst,d,dist_comm x y] using hV)
      have he : |f y|≤(B*Cd*d)*(dist y x)^(-(n:ℝ)) := by
        dsimp [f]
        rw [abs_mul]
        exact (mul_le_mul (hCharge y hy) hVa (abs_nonneg _) hB).trans_eq (by ring)
      rw [Real.norm_eq_abs]
      apply (ENNReal.ofReal_le_ofReal he).trans
      dsimp only [J]
      rw [indicator_of_mem hJ,←ENNReal.ofReal_mul (by positivity : 0≤B*Cd*d)]
      exact le_add_of_nonneg_left zero_le
  have hJm : Measurable J := by
    have hM : Measurable (fun y:E (n+2)=>ENNReal.ofReal (dist y x^(-(n:ℝ)))) := by
      have he : (fun y:E (n+2)=>dist y x^(-(n:ℝ)))=(fun y=>(dist y x^n)⁻¹) := by
        funext y; rw [Real.rpow_neg dist_nonneg,Real.rpow_natCast]
      have he' : (fun y:E (n+2)=>ENNReal.ofReal (dist y x^(-(n:ℝ)))) = (fun y=>ENNReal.ofReal (dist y x^n)⁻¹) := congrArg (fun g : E (n+2) → ℝ => ENNReal.ofReal ∘ g) he
      rw [he']
      exact (((measurable_id.dist measurable_const).pow_const _).inv).ennreal_ofReal
    exact hM.indicator ((measurableSet_le measurable_const (measurable_id.dist measurable_const)).inter
      (measurableSet_le (measurable_id.dist measurable_const) measurable_const))
  have hI₁m : Measurable I₁:=(measurable_localInversePower _ _).comp (measurable_const.prodMk measurable_id)
  have hI₂m : Measurable I₂:=(measurable_localInversePower _ _).comp (measurable_const.prodMk measurable_id)
  have hRow₁ := localInversePower_firstOrder_bound η n (by omega : 1≤n) x hK
    (by positivity : 0<3*d/2) (fun s hs hsR=>(measure_mono ball_subset_closedBall).trans
      (hxG s hs (by linarith)))
  have hRow₂ := localInversePower_firstOrder_bound η n (by omega : 1≤n) z hK
    (by positivity : 0<3*d/2) (fun s hs hsR=>(measure_mono ball_subset_closedBall).trans
      (hzG s hs (by linarith)))
  have hRowJ : (∫⁻ y,J y∂η)≤ENNReal.ofReal (K*(1+(n:ℝ)*Real.log (R/(2*d)))) := by
    dsimp only [J]
    have hSet : MeasurableSet {y:E (n+2) | 2*d≤dist y x∧dist y x≤R} :=
      (measurableSet_le measurable_const (measurable_id.dist measurable_const)).inter
        (measurableSet_le (measurable_id.dist measurable_const) measurable_const)
    rw [lintegral_indicator hSet]
    exact localGreen_critical_row η n (by omega) x (by positivity) (by linarith) hK hxG
  have hLog : 0≤Real.log (R/d):=Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have hLog' : 0≤Real.log (R/(2*d)):=Real.log_nonneg
    ((le_div_iff₀ (by positivity : 0<2*d)).mpr (by linarith))
  have hLogLe : Real.log (R/(2*d))≤Real.log (R/d) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hR.le hd (by linarith))
  let N:=B*Cv*(K*2^n*2*(3*d/2)+K*2^n*2*(3*d/2))+
    B*Cd*d*(K*(1+(n:ℝ)*Real.log (R/(2*d))))
  have hN : 0≤N:=by dsimp [N];positivity
  have hL : (∫⁻ y,ENNReal.ofReal ‖f y‖∂ν)≤ENNReal.ofReal N := by
    calc
      _≤∫⁻ y,ENNReal.ofReal (B*Cv)*(I₁ y+I₂ y)+ENNReal.ofReal (B*Cd*d)*J y∂ν :=
        lintegral_mono_ae hF
      _≤∫⁻ y,ENNReal.ofReal (B*Cv)*(I₁ y+I₂ y)+ENNReal.ofReal (B*Cd*d)*J y∂η :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _=ENNReal.ofReal (B*Cv)*((∫⁻ y,I₁ y∂η)+(∫⁻ y,I₂ y∂η))+
          ENNReal.ofReal (B*Cd*d)*(∫⁻ y,J y∂η) := by
        have hM : Measurable (fun y=>ENNReal.ofReal (B*Cv)*(I₁ y+I₂ y)) :=
          measurable_const.mul (hI₁m.add hI₂m)
        rw [lintegral_add_left hM]
        rw [lintegral_const_mul _ (show Measurable (fun y=>I₁ y+I₂ y) from hI₁m.add hI₂m)]
        rw [lintegral_add_left hI₁m,lintegral_const_mul _ hJm]
      _≤_ := by
        have h₁ := add_le_add hRow₁ hRow₂
        have h₂ : ENNReal.ofReal (B*Cv)*((∫⁻ y,I₁ y∂η)+(∫⁻ y,I₂ y∂η))+
            ENNReal.ofReal (B*Cd*d)*(∫⁻ y,J y∂η) ≤
            ENNReal.ofReal (B*Cv)*(ENNReal.ofReal (K*2^n*2*(3*d/2))+ENNReal.ofReal (K*2^n*2*(3*d/2)))+
              ENNReal.ofReal (B*Cd*d)*ENNReal.ofReal (K*(1+(n:ℝ)*Real.log (R/(2*d)))) := by
          gcongr
        refine h₂.trans_eq ?_
        rw [←ENNReal.ofReal_add (by positivity : 0≤K*2^n*2*(3*d/2)) (by positivity),
          ←ENNReal.ofReal_mul (mul_nonneg hB hCv.le),←ENNReal.ofReal_mul (by positivity : 0≤B*Cd*d),
          ←ENNReal.ofReal_add (by positivity) (by positivity)]
  have hDiff : |localGreenPotential n η S charge x-localGreenPotential n η S charge z|≤N := by
    unfold localGreenPotential
    rw [←integral_sub hIx hIz]
    have hEq : (fun y=>charge y*localGreenValue n x y-charge y*localGreenValue n z y)=f := by
      funext y;dsimp [f];ring
    rw [hEq,←Real.norm_eq_abs]
    exact (norm_integral_le_lintegral_norm f).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hL).trans_eq (ENNReal.toReal_ofReal hN))
  have hNear : 6*Cv*2^n*K*B*d≤6*Cv*2^n*K*B*d*(1+Real.log (R/d)) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have hFar : 1+(n:ℝ)*Real.log (R/(2*d))≤((n:ℝ)+1)*(1+Real.log (R/d)) := by
    nlinarith [mul_le_mul_of_nonneg_left hLogLe (Nat.cast_nonneg n : 0≤(n:ℝ))]
  have hFinal : N≤C*K*B*d*(1+Real.log (R/d)) := by
    dsimp only [N,C]
    have h := mul_le_mul_of_nonneg_left hFar (show 0≤B*Cd*d*K by positivity)
    linarith only [hNear,h]
  exact hDiff.trans hFinal

end YauGap.Sampling
