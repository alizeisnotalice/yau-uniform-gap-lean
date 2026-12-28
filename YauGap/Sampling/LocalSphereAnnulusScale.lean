module

public import YauGap.Sampling.LocalSphereCompactBounds

@[expose] public section

namespace YauGap.Sampling

open Filter Set
open scoped ContDiff Topology

theorem local_expNegInvGlue_hasDerivAt {x : ℝ} (hx : 0<x) :
    HasDerivAt expNegInvGlue ((x⁻¹)^2*expNegInvGlue x) x := by
  have h := ((hasDerivAt_inv hx.ne').neg).exp
  have hE : expNegInvGlue=ᶠ[𝓝 x] (fun y=>Real.exp (-y⁻¹)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [expNegInvGlue,hy.not_ge]
  apply h.congr_of_eventuallyEq hE |> HasDerivAt.congr_deriv
  rw [show expNegInvGlue x=Real.exp (-x⁻¹) from hE.eq_of_nhds]
  simp only [Pi.neg_apply]
  ring

theorem local_smoothTransition_deriv_pos {x : ℝ} (hx : x∈Ioo 0 1) :
    0<deriv Real.smoothTransition x := by
  let f:=expNegInvGlue x
  let g:=expNegInvGlue (1-x)
  let F:=fun t=>expNegInvGlue t
  let G:=fun t=>expNegInvGlue (1-t)
  have hF : HasDerivAt F ((x⁻¹)^2*f) x := local_expNegInvGlue_hasDerivAt hx.1
  have hG : HasDerivAt G (-( (1-x)⁻¹)^2*g) x := by
    have h := (local_expNegInvGlue_hasDerivAt (sub_pos.mpr hx.2)).comp x ((hasDerivAt_id x).const_sub 1)
    change HasDerivAt G _ x at h
    convert h using 1
    ring
  have hD := hF.div (hF.add hG) (Real.smoothTransition.pos_denom x).ne'
  change HasDerivAt Real.smoothTransition _ x at hD
  rw [hD.deriv]
  change 0<((x⁻¹)^2*f*(f+g)-f*((x⁻¹)^2*f+(-( (1-x)⁻¹)^2*g)))/(f+g)^2
  have hp : 0<f := expNegInvGlue.pos_of_pos hx.1
  have hg : 0<g := expNegInvGlue.pos_of_pos (sub_pos.mpr hx.2)
  have hpx : 0<(x⁻¹)^2 := pow_pos (inv_pos.mpr hx.1) _
  have hpy : 0<((1-x)⁻¹)^2 := pow_pos (inv_pos.mpr (sub_pos.mpr hx.2)) _
  apply div_pos _ (sq_pos_of_pos (add_pos hp hg))
  rw [show (x⁻¹)^2*f*(f+g)-f*((x⁻¹)^2*f+(-( (1-x)⁻¹)^2*g))=
    f*g*((x⁻¹)^2+((1-x)⁻¹)^2) by ring]
  positivity

theorem local_smoothTransition_deriv_uniform :
    ∃ D>0,∀ x∈Icc (0:ℝ) 1,deriv Real.smoothTransition x≤D := by
  have hC : Continuous (deriv Real.smoothTransition) :=
    ((contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2).continuous
  obtain ⟨D,hD⟩:=isCompact_Icc.bddAbove_image (f:=deriv Real.smoothTransition) hC.continuousOn
  exact ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),fun x hx=>
    (hD (mem_image_of_mem _ hx)).trans (le_max_right _ _)⟩

theorem local_smoothTransition_deriv_lower {a b : ℝ} (ha : 0<a) (hab : a≤b) (hb : b<1) :
    ∃ D>0,∀ x∈Icc a b,D≤deriv Real.smoothTransition x := by
  have hC : Continuous (deriv Real.smoothTransition) :=
    ((contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2).continuous
  obtain ⟨x,hx,hMin⟩:=isCompact_Icc.exists_isMinOn ⟨a,le_rfl,hab⟩ hC.continuousOn
  exact ⟨deriv Real.smoothTransition x,
    local_smoothTransition_deriv_pos ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩,hMin⟩

theorem localSmoothRamp_deriv {a b q : ℝ} (hab : a<b) :
    deriv (localSmoothRamp a b) q=deriv Real.smoothTransition ((q-a)/(b-a))/(b-a) := by
  have h := ((Real.smoothTransition.contDiff (n:=1)).differentiable (by norm_num) ((q-a)/(b-a))).hasDerivAt.comp q
    (((hasDerivAt_id q).sub_const a).div_const (b-a))
  change HasDerivAt (localSmoothRamp a b) _ q at h
  convert h.deriv using 1
  ring

theorem localChordWeight_scale {n : ℕ} (hn : 1≤n) {r e : ℝ} (hr : 0<r) (he : 0<e) :
    (e*r^2)^(((n:ℝ)-1)/2)=e^(((n:ℝ)-1)/2)*r^(n-1) := by
  rw [Real.mul_rpow he.le (sq_nonneg r),←Real.rpow_natCast r 2,←Real.rpow_mul hr.le,
    show (↑(2:ℕ):ℝ)*(((n:ℝ)-1)/2)=(n:ℝ)-1 by push_cast;ring,
    show (n:ℝ)-1=((n-1:ℕ):ℝ) by
      have hh := Nat.cast_sub (R:=ℝ) hn
      simp only [Nat.cast_one] at hh
      exact hh.symm,Real.rpow_natCast]

/-- Uniform pointwise upper bound in the physical scale r. -/
theorem localRadialAnnulusDensity_scale_upper (n : ℕ) (hn : 1≤n)
    {e f : ℝ} (he : 0<e) (hef : e<f) :
    ∃ D>0,∀ {r : ℝ},0<r→f*r^2≤1→∀ q,
      localRadialAnnulusDensity n (e*r^2) (f*r^2) q≤D/r^(n+1) := by
  obtain ⟨D,hD,hDer⟩:=local_smoothTransition_deriv_uniform
  let α:=((n:ℝ)-1)/2
  have hα : 0≤α := by
    dsimp [α]
    have hh : (1:ℝ)≤n := by exact_mod_cast hn
    linarith
  let C:=D/((f-e)*e^α)
  have hC : 0<C := div_pos hD (mul_pos (sub_pos.mpr hef) (Real.rpow_pos_of_pos he _))
  refine ⟨C,hC,?_⟩
  intro r hr hr1 q
  let a:=e*r^2
  let b:=f*r^2
  have ha : 0<a := by dsimp [a];positivity
  have hab : a<b := mul_lt_mul_of_pos_right hef (sq_pos_of_pos hr)
  have hb : b≤1 := hr1
  by_cases hq : q∈Icc a b
  · have hq0 : 0<q := ha.trans_le hq.1
    have hq4 : q<4 := hq.2.trans_lt (hb.trans_lt (by norm_num))
    have hT : (q-a)/(b-a)∈Icc 0 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hq.1) (sub_pos.mpr hab).le,
        (div_le_iff₀ (sub_pos.mpr hab)).2 (by linarith [hq.2])⟩
    have hW : e^α*r^(n-1)≤localChordWeight n q := by
      rw [←localChordWeight_scale hn hr he]
      unfold localChordWeight
      apply Real.rpow_le_rpow ha.le _ hα
      have hq1 := hq.2.trans hb
      nlinarith [hq.1,mul_nonneg hq0.le (show 0≤3-q by linarith)]
    unfold localRadialAnnulusDensity
    rw [ite_eq_left ⟨hq0,hq4⟩,localSmoothRamp_deriv hab]
    change deriv Real.smoothTransition ((q-a)/(b-a))/(b-a)/localChordWeight n q≤_
    calc
      _≤D/(b-a)/localChordWeight n q :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hDer _ hT) (sub_nonneg.mpr hab.le))
          (localChordWeight_pos n ⟨hq0,hq4⟩).le
      _≤D/(b-a)/(e^α*r^(n-1)) :=
        div_le_div_of_nonneg_left (div_nonneg hD.le (sub_nonneg.mpr hab.le))
          (by positivity) hW
      _=_ := by
        have hEq : b-a=(f-e)*r^2 := by dsimp [a,b];ring
        rw [hEq,show n+1=(n-1)+2 by omega,pow_add]
        dsimp [C]
        field_simp [hr.ne',(sub_pos.mpr hef).ne', (Real.rpow_pos_of_pos he α).ne']
  · have h : q<a∨b<q := by
      by_cases h' : q<a
      · exact Or.inl h'
      · exact Or.inr (lt_of_not_ge fun h''=>hq ⟨le_of_not_gt h',h''⟩)
    change localRadialAnnulusDensity n a b q≤_
    rw [localRadialAnnulusDensity_zero_off n hab h]
    positivity

/-- Uniform lower bound on a genuine closed interior subannulus. -/
theorem localRadialAnnulusDensity_scale_lower (n : ℕ) (hn : 1≤n)
    {e e' f' f : ℝ} (he : 0<e) (hee : e<e') (hef : e'≤f') (hff : f'<f) :
    ∃ D>0,∀ {r : ℝ},0<r→f*r^2≤1→∀ q∈Icc (e'*r^2) (f'*r^2),
      D/r^(n+1)≤localRadialAnnulusDensity n (e*r^2) (f*r^2) q := by
  have hF : e<f := hee.trans_le (hef.trans hff.le)
  obtain ⟨D,hD,hDer⟩:=local_smoothTransition_deriv_lower
    (div_pos (sub_pos.mpr hee) (sub_pos.mpr hF))
    (div_le_div_of_nonneg_right (sub_le_sub_right hef _) (sub_pos.mpr hF).le)
    ((div_lt_one (sub_pos.mpr hF)).2 (by linarith))
  let α:=((n:ℝ)-1)/2
  have hα : 0≤α := by
    dsimp [α]
    have hh : (1:ℝ)≤n := by exact_mod_cast hn
    linarith
  let C:=D/((f-e)*(4*f)^α)
  have hC : 0<C := div_pos hD (mul_pos (sub_pos.mpr hF) (Real.rpow_pos_of_pos (by linarith) _))
  refine ⟨C,hC,?_⟩
  intro r hr hr1 q hq
  let a:=e*r^2
  let b:=f*r^2
  have ha : 0<a := by dsimp [a];positivity
  have hab : a<b := mul_lt_mul_of_pos_right hF (sq_pos_of_pos hr)
  have hq0 : 0<q := (mul_pos (he.trans hee) (sq_pos_of_pos hr)).trans_le hq.1
  have hq1 : q≤1 := (hq.2.trans (mul_le_mul_of_nonneg_right hff.le (sq_nonneg r))).trans hr1
  have hq4 : q<4 := hq1.trans_lt (by norm_num)
  have hT : (q-a)/(b-a)∈Icc ((e'-e)/(f-e)) ((f'-e)/(f-e)) := by
    have hEq : b-a=(f-e)*r^2 := by dsimp [a,b];ring
    rw [hEq]
    constructor
    · rw [le_div_iff₀ (by positivity : 0<(f-e)*r^2)]
      rw [show (e'-e)/(f-e)*((f-e)*r^2)=(e'-e)*r^2 by
        field_simp [(sub_pos.mpr hF).ne']]
      dsimp [a]
      nlinarith [hq.1]
    · rw [div_le_iff₀ (by positivity : 0<(f-e)*r^2)]
      rw [show (f'-e)/(f-e)*((f-e)*r^2)=(f'-e)*r^2 by
        field_simp [(sub_pos.mpr hF).ne']]
      dsimp [a]
      nlinarith [hq.2]
  have hW : localChordWeight n q≤(4*f)^α*r^(n-1) := by
    rw [←localChordWeight_scale hn hr (show 0<4*f by linarith)]
    unfold localChordWeight
    exact Real.rpow_le_rpow (mul_nonneg hq0.le (sub_nonneg.mpr hq4.le))
      (by nlinarith [mul_le_mul_of_nonneg_right hff.le (sq_nonneg r),sq_nonneg q,hq.2])
      hα
  change C/r^(n+1)≤localRadialAnnulusDensity n a b q
  rw [localRadialAnnulusDensity,ite_eq_left ⟨hq0,hq4⟩,localSmoothRamp_deriv hab]
  calc
    _=D/(b-a)/((4*f)^α*r^(n-1)) := by
      have hEq : b-a=(f-e)*r^2 := by dsimp [a,b];ring
      rw [hEq,show n+1=(n-1)+2 by omega,pow_add]
      dsimp [C]
      field_simp [hr.ne',(sub_pos.mpr hF).ne',(Real.rpow_pos_of_pos (show 0<4*f by linarith) α).ne']
    _≤D/(b-a)/localChordWeight n q :=
      div_le_div_of_nonneg_left (div_nonneg hD.le (sub_nonneg.mpr hab.le))
        (localChordWeight_pos n ⟨hq0,hq4⟩) hW
    _≤_ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (hDer _ hT)
      (sub_nonneg.mpr hab.le)) (localChordWeight_pos n ⟨hq0,hq4⟩).le

end YauGap.Sampling
