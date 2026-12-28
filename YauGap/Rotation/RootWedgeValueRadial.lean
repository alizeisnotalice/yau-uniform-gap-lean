module
public import YauGap.Rotation.RootWedgeValueSchur

@[expose] public noncomputable section
open MeasureTheory Filter Metric Set
open scoped InnerProductSpace ENNReal BigOperators Topology
namespace YauGap.Rotation
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
local notation "S" => sphere (0:F) 1

/-- Convert the actual radial compact Green size from the analytic real
exponent 1−n to an integer reciprocal for the annular Schur estimate. -/
theorem root_wedge_value_rpow_to_nat (n:ℕ)(hn:1≤n){l:ℝ}(hl:0<l):
    l^(1-(n:ℝ))=1/l^(n-1) := by
  have he:1-(n:ℝ)=-((n-1:ℕ):ℝ):=by rw [Nat.cast_sub hn];ring
  rw [he,Real.rpow_neg hl.le,Real.rpow_natCast,one_div]

/-- The true scalar kernel restricted to one geometric annulus. -/
def rootWedgeRadialValue (K:ℝ→ℝ)(t h:ℝ)(x y:S):ℝ:=
  let l:=sphericalRotationDistance y x
  if h/2≤l ∧ l<h ∧ l<t then K l else 0

theorem root_wedge_radial_value_measurable (K:ℝ→ℝ)(hK:Measurable K)(t h:ℝ):
    Measurable (Function.uncurry (rootWedgeRadialValue (F:=F) K t h)):=by
  have hL:Measurable (fun p:S×S=>sphericalRotationDistance p.2 p.1):=by unfold sphericalRotationDistance;fun_prop
  unfold rootWedgeRadialValue Function.uncurry
  exact (hK.comp hL).ite ((measurableSet_le measurable_const hL).inter
    ((measurableSet_lt hL measurable_const).inter (measurableSet_lt hL measurable_const))) measurable_const

theorem root_wedge_radial_value_support (K:ℝ→ℝ)(t h:ℝ)(x y:S)(hxy:y∉ball x h):
    rootWedgeRadialValue K t h x y=0:=by
  unfold rootWedgeRadialValue
  have hd:h≤dist x y:=by simpa [mem_ball,dist_comm] using hxy
  simp [not_lt_of_ge (hd.trans (root_wedge_chord_le_angle x y))]

theorem root_wedge_radial_value_size (d:ℕ)(K:ℝ→ℝ){t h C:ℝ}(hh:0<h)(hC:0≤C)
    (hSize:∀l∈Ioo 0 t, |K l|≤C/l^d)(x y:S):
    |rootWedgeRadialValue K t h x y|≤C*2^d/h^d:=by
  unfold rootWedgeRadialValue
  let l:=sphericalRotationDistance y x
  by_cases H:h/2≤l∧l<h∧l<t
  · rw [if_pos H]
    have hl:0<l:=(by positivity : 0<h/2).trans_le H.1
    calc
      _≤C/l^d:=hSize l ⟨hl,H.2.2⟩
      _≤C/(h/2)^d:=div_le_div_of_nonneg_left hC (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) H.1 _)
      _=C*2^d/h^d:=by rw [div_pow];field_simp
  · rw [if_neg H,abs_zero]; positivity

/-- Actual true scalar kernel annulus, no replacement by a constant matrix. -/
theorem root_wedge_radial_value_annulus_schur (μ ν:Measure S)[SFinite μ][SFinite ν]
    (d:ℕ)(K:ℝ→ℝ)(hK:Measurable K){t h C κ V:ℝ}(hh:0<h)(hC:0≤C)(hκ:0≤κ)(hV:0≤V)
    (hSize:∀l∈Ioo 0 t,|K l|≤C/l^d)
    (hRow:∀x:S,μ (ball x h)≤ENNReal.ofReal (κ*h^(d+1)))
    (hCol:∀y:S,ν (ball y h)≤ENNReal.ofReal (V*h^(d+2)))
    (a:S→ℝ≥0∞)(ha:Measurable a) :
    (∫⁻ x,(∫⁻ y,ENNReal.ofReal |rootWedgeRadialValue K t h x y| * a y∂μ)^2∂ν)≤
      ENNReal.ofReal ((C*2^d)^2*κ*V*h^3)*(∫⁻ y,a y^2∂μ) := by
  let k : S→S→ℝ≥0∞ := fun x y=>ENNReal.ofReal |rootWedgeRadialValue K t h x y|
  have hKm:Measurable (Function.uncurry k):=(continuous_abs.measurable.comp (root_wedge_radial_value_measurable (F:=F) K hK t h)).ennreal_ofReal
  exact root_wedge_value_annulus_schur μ ν d hh hκ hV (by positivity) k hKm
    (fun x y hy=>by simp[k,root_wedge_radial_value_support K t h x y hy])
    (fun x y=>ENNReal.ofReal_le_ofReal (root_wedge_radial_value_size d K hh hC hSize x y)) hRow hCol a ha

end YauGap.Rotation
