module

public import YauGap.Sampling.LocalGreenLocalValueModulus

/-! # Conformal primary volume-source Lipschitz estimate: dimension n+1 -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

namespace YauGap.Sampling

variable {n : ℕ}

/-- The actual primary kernel with a bounded charge against (n+1)-growth
has local modulus C K B R d, rather than a logarithmic loss. -/
theorem localChordPotential_volume_lipschitz (hn : 2≤n) :
    ∃ C : ℝ,0<C ∧ ∀ (η:Measure (E (n+2))) (S:Set (E (n+2))) (hS:MeasurableSet S)
      (x z:E (n+2)) (hx:‖x‖=1) (hz:‖z‖=1)
      {R K B:ℝ},0<R→R≤1→0≤K→0≤B→
      0<dist x z→3*dist x z≤R→
      (∀ y∈S,‖y‖=1∧dist y x<R∧dist y z<R)→
      (∀p∈({x,z}:Set (E (n+2))),∀s:ℝ,0<s→s≤R→η (closedBall p s)≤ENNReal.ofReal (K*s^(n+1)))→
      ∀charge:E (n+2)→ℝ,Measurable charge→(∀y∈S,|charge y|≤B)→
      |localChordPotential n η S charge x-localChordPotential n η S charge z|≤
        C*K*B*dist x z*R := by
  let Cv:=localChordValueConst n
  let Cd:=localChordDiffConst n
  have hCv : 0<Cv:=localChordValueConst_pos hn
  have hCd : 0<Cd:=localChordDiffConst_pos hn
  let C := 2*Cv*2^(n+1)+Cd*2^(n+1)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro η S hS x z hx hz R K B hR hR1 hK hB hd hdR hSp hGrowth charge hm hCharge
  let d:=dist x z
  let ν:=η.restrict S
  let J : E (n+2)→ℝ≥0∞ :=
    {y | 2*d≤dist y x∧dist y x<R}.indicator (fun y=>ENNReal.ofReal (dist y x^(-(n:ℝ))))
  let I₁ := localInversePower ((n:ℝ)-1) (3*d/2) x
  let I₂ := localInversePower ((n:ℝ)-1) (3*d/2) z
  have hxG := hGrowth x (by simp)
  have hzG := hGrowth z (by simp)
  have hxG' (s:ℝ) (hs:0<s) (hsR:s≤R) : η (closedBall x s)≤ENNReal.ofReal (K*s^n):=by
    refine (hxG s hs hsR).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [pow_succ,←mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (hsR.trans hR1)
  have hzG' (s:ℝ) (hs:0<s) (hsR:s≤R) : η (closedBall z s)≤ENNReal.ofReal (K*s^n):=by
    refine (hzG s hs hsR).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [pow_succ,←mul_assoc]
    exact mul_le_of_le_one_right (by positivity) (hsR.trans hR1)
  have hIx := localChordPotential_integrable hn η S hS hx hR hR1 hK hB
    (fun y hy=>⟨(hSp y hy).1,(hSp y hy).2.1⟩) hxG' charge hm hCharge
  have hIz := localChordPotential_integrable hn η S hS hz hR hR1 hK hB
    (fun y hy=>⟨(hSp y hy).1,(hSp y hy).2.2⟩) hzG' charge hm hCharge
  let f y := charge y*(localChordValue n x y-localChordValue n z y)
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
      have hV₁ := localChord_value_row_bound hn hx hY.1 (R:=3*d/2)
        (by linarith) (hY.2.1.le.trans hR1)
      have hV₂ := localChord_value_row_bound hn hz hY.1 (R:=3*d/2)
        (by linarith) (hY.2.2.le.trans hR1)
      rw [Real.norm_eq_abs,show f y=charge y*(localChordValue n x y-localChordValue n z y) from rfl,
        abs_mul,ENNReal.ofReal_mul (abs_nonneg _)]
      have hTr := ENNReal.ofReal_le_ofReal (abs_sub (localChordValue n x y) (localChordValue n z y))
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
      have hV:=localChord_value_difference n hn (x:=x) (z:=z) (y:=y) hr (by rw [dist_comm x y]; linarith)
      have hJ : y∈{y:E (n+2) | 2*d≤dist y x∧dist y x<R}:=⟨hFar₁,hY.2.1⟩
      have hVa : |localChordValue n x y-localChordValue n z y|≤(Cd*d)*(dist y x)^(-(n:ℝ)) := by
        rw [Real.rpow_neg dist_nonneg,Real.rpow_natCast,←div_eq_mul_inv]
        exact (by simpa only [Cd,d,dist_comm x y] using hV)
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
      (measurableSet_lt (measurable_id.dist measurable_const) measurable_const))
  have hI₁m : Measurable I₁:=(measurable_localInversePower _ _).comp (measurable_const.prodMk measurable_id)
  have hI₂m : Measurable I₂:=(measurable_localInversePower _ _).comp (measurable_const.prodMk measurable_id)
  let U := K*2^(n+1)*3*d^2
  let W := K*2^(n+1)*R
  have hRow₁ : (∫⁻ y,I₁ y∂η)≤ENNReal.ofReal U := by
    have h := localInversePower_center_explicit η (n+1) (a:=(n:ℝ)-1) (R:=3*d/2)
      (by have := (show (2:ℝ)≤n by exact_mod_cast hn);linarith)
      (by push_cast;linarith) (by positivity) hK x
      (fun s hs hsR=>(measure_mono ball_subset_closedBall).trans (hxG s hs (by linarith)))
    refine h.trans_eq ?_
    rw [show ((n+1:ℕ):ℝ)-((n:ℝ)-1)=2 by push_cast;ring,Real.rpow_two]
    congr 1
    dsimp [U]
    ring
  have hRow₂ : (∫⁻ y,I₂ y∂η)≤ENNReal.ofReal U := by
    have h := localInversePower_center_explicit η (n+1) (a:=(n:ℝ)-1) (R:=3*d/2)
      (by have := (show (2:ℝ)≤n by exact_mod_cast hn);linarith)
      (by push_cast;linarith) (by positivity) hK z
      (fun s hs hsR=>(measure_mono ball_subset_closedBall).trans (hzG s hs (by linarith)))
    refine h.trans_eq ?_
    rw [show ((n+1:ℕ):ℝ)-((n:ℝ)-1)=2 by push_cast;ring,Real.rpow_two]
    congr 1
    dsimp [U]
    ring
  have hRowJ : (∫⁻ y,J y∂η)≤ENNReal.ofReal W := by
    have h := localInversePower_firstOrder_bound η (n+1) (by omega) x hK (half_pos hR)
      (fun s hs hsR=>(measure_mono ball_subset_closedBall).trans (hxG s hs (by linarith)))
    have hEq : ((n+1:ℕ):ℝ)-1=(n:ℝ):=by push_cast;ring
    rw [hEq] at h
    have hPoint (y:E (n+2)) : J y≤localInversePower (n:ℝ) (R/2) x y := by
      dsimp only [J]
      by_cases hy:y∈{y:E (n+2) | 2*d≤dist y x∧dist y x<R}
      · rw [indicator_of_mem hy,localInversePower,indicator_of_mem
          (show (x,y)∈{z:E (n+2)×E (n+2) | 0<dist z.2 z.1∧dist z.2 z.1<2*(R/2)} from
            ⟨by linarith [hy.1],by linarith [hy.2]⟩)]
      · rw [indicator_of_notMem hy];exact zero_le
    refine (lintegral_mono hPoint).trans (h.trans_eq ?_)
    congr 1
    dsimp [W];ring
  let N:=B*Cv*(U+U)+B*Cd*d*W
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
            ENNReal.ofReal (B*Cv)*(ENNReal.ofReal U+ENNReal.ofReal U)+
              ENNReal.ofReal (B*Cd*d)*ENNReal.ofReal W := by
          gcongr
        refine h₂.trans_eq ?_
        rw [←ENNReal.ofReal_add (by dsimp [U];positivity) (by dsimp [U];positivity),
          ←ENNReal.ofReal_mul (mul_nonneg hB hCv.le),←ENNReal.ofReal_mul (by positivity : 0≤B*Cd*d),
          ←ENNReal.ofReal_add (by positivity) (by positivity)]
  have hDiff : |localChordPotential n η S charge x-localChordPotential n η S charge z|≤N := by
    unfold localChordPotential
    rw [←integral_sub hIx hIz]
    have hEq : (fun y=>charge y*localChordValue n x y-charge y*localChordValue n z y)=f := by
      funext y;dsimp [f];ring
    rw [hEq,←Real.norm_eq_abs]
    exact (norm_integral_le_lintegral_norm f).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hL).trans_eq (ENNReal.toReal_ofReal hN))
  have hFinal : N≤C*K*B*d*R := by
    dsimp only [N,C,U,W]
    have hdR' : 3*d≤R := hdR
    have h := mul_le_mul_of_nonneg_left hdR' (show 0≤2*Cv*2^(n+1)*K*B*d by positivity)
    nlinarith only [h]
  exact hDiff.trans hFinal

end YauGap.Sampling
