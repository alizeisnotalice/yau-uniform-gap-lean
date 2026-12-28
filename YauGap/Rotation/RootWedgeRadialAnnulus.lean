module
public import YauGap.Rotation.RootWedgeNormal
public import YauGap.Rotation.ExponentialRadialProfile

@[expose] public noncomputable section
open MeasureTheory Metric Set
open scoped InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
local notation "S" => sphere (0:F) 1

theorem root_wedge_chord_le_angle (x y:S) : dist x y ≤ sphericalRotationDistance y x := by
  have hx : ‖(x:F)‖=1:=mem_sphere_zero_iff_norm.mp x.property
  have hy : ‖(y:F)‖=1:=mem_sphere_zero_iff_norm.mp y.property
  let l:=sphericalRotationDistance y x
  have ha:|⟪(y:F),(x:F)⟫_ℝ|≤1:=by
    simpa [Real.norm_eq_abs,hx,hy] using norm_inner_le_norm (𝕜:=ℝ) (y:F) (x:F)
  have hl:0≤l:=Real.arccos_nonneg _
  have hπ:l≤Real.pi:=Real.arccos_le_pi _
  have hc:Real.cos l=⟪(y:F),(x:F)⟫_ℝ:=Real.cos_arccos (abs_le.mp ha).1 (abs_le.mp ha).2
  have hs : 0≤Real.sin (l/2):=Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsin:=Real.sin_le (show 0≤l/2 by positivity)
  have hcs : Real.cos l=1-2*(Real.sin (l/2))^2:=by
    rw [←Real.cos_two_mul_eq_one_sub (l/2),show 2*(l/2)=l by ring]
  have hc' : Real.cos l=⟪(x:F),(y:F)⟫_ℝ := hc.trans (real_inner_comm _ _)
  have H : (dist x y)^2 = (2*Real.sin (l/2))^2 := by
    change (dist (x:F) (y:F))^2=_
    rw [dist_eq_norm,norm_sub_sq_real,hx,hy,←hc',hcs]
    ring
  have he : dist x y=2*Real.sin (l/2):=
    le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) H.le)
      (le_of_pow_le_pow_left₀ two_ne_zero dist_nonneg H.ge)
  rw [he]
  linarith

/-- A genuine radial derivative annulus (the outer cutoff t is retained). -/
def rootWedgeRadialDerivative (K:ℝ→ℝ) (t h:ℝ) (x y:S):ℝ:=
  let l:=sphericalRotationDistance y x
  if h/2≤l ∧ l<h ∧ l<t then deriv K l else 0

theorem root_wedge_radial_support (K:ℝ→ℝ) (t h:ℝ) (x y:S)
    (hxy:y∉ball x h) : rootWedgeRadialDerivative K t h x y=0 := by
  unfold rootWedgeRadialDerivative
  have hd : h≤dist x y := by simpa [mem_ball,dist_comm] using hxy
  have hA:=hd.trans (root_wedge_chord_le_angle x y)
  simp [not_lt_of_ge hA]

theorem root_wedge_radial_size {n:ℕ} (K:ℝ→ℝ) {t h C:ℝ} (ht:0<t) (hh:0<h) (hC:0≤C)
    (hDeriv:∀l∈Ioo 0 t, |deriv K l|≤C*edgeWeight n (l/t)/l^n) (x y:S) :
    |rootWedgeRadialDerivative K t h x y|≤C*2^n/h^n := by
  unfold rootWedgeRadialDerivative
  let l:=sphericalRotationDistance y x
  by_cases hAnn:h/2≤l ∧ l<h ∧ l<t
  · rw [if_pos hAnn]
    have hl:0<l:=(by positivity : 0<h/2).trans_le hAnn.1
    have hDen:(h/2)^n≤l^n:=pow_le_pow_left₀ (by positivity) hAnn.1 _
    calc
      _≤C*edgeWeight n (l/t)/l^n := hDeriv l ⟨hl,hAnn.2.2⟩
      _≤C/l^n := div_le_div_of_nonneg_right (mul_le_of_le_one_right hC (edgeWeight_le_one n (div_nonneg hl.le ht.le))) (pow_nonneg hl.le _)
      _≤C/(h/2)^n := div_le_div_of_nonneg_left hC (pow_pos (by positivity) _) hDen
      _=C*2^n/h^n := by rw [div_pow]; field_simp
  · rw [if_neg hAnn,abs_zero]; positivity

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem root_wedge_radial_measurable (K:ℝ→ℝ) (t h:ℝ) :
    Measurable (Function.uncurry (rootWedgeRadialDerivative (F:=F) K t h)) := by
  have hL:Measurable (fun p:S×S=>sphericalRotationDistance p.2 p.1):=by unfold sphericalRotationDistance; fun_prop
  unfold rootWedgeRadialDerivative Function.uncurry
  exact ((measurable_deriv K).comp hL).ite ((measurableSet_le measurable_const hL).inter
    ((measurableSet_lt hL measurable_const).inter (measurableSet_lt hL measurable_const))) measurable_const

end YauGap.Rotation
