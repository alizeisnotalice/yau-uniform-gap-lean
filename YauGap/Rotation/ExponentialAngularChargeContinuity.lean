module
public import YauGap.Rotation.AngularScaleGeometryGauge
public import YauGap.Limit.ActualPoissonSmoothChargeNormalize
public import YauGap.Hodge.StressNorm

@[expose] public noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation

section Pair
variable {X:Type*} [MeasurableSpace X] {m:Measure X} [IsFiniteMeasure m]
variable {K:X×X→ℝ} (hK:Measurable K) {C:ℝ}(hC:0≤C)(hKb:∀z,‖K z‖≤C)

def boundedChargePair (m:Measure X) (K:X×X→ℝ)(f g:X→ℝ):ℝ:=
  ∫z:X×X,f z.1*g z.2*K z∂m.prod m

include hK hKb in
theorem boundedChargePair_integrable {f g:X→ℝ}(hf:Integrable f m)(hg:Integrable g m):
    Integrable (fun z:X×X=>f z.1*g z.2*K z) (m.prod m):=
  (hf.mul_prod hg).mul_bdd hK.aestronglyMeasurable (ae_of_all _ hKb)

include hK hKb in
theorem boundedChargePair_abs_bound {f g:X→ℝ}(hf:Integrable f m)(hg:Integrable g m):
    |boundedChargePair m K f g|≤C*(∫x,‖f x‖∂m)*(∫x,‖g x‖∂m):=by
  have hI:=boundedChargePair_integrable hK hKb hf hg
  unfold boundedChargePair
  calc
    _≤∫z:X×X,‖f z.1*g z.2*K z‖∂m.prod m:=by
      rw [←Real.norm_eq_abs];exact norm_integral_le_integral_norm _
    _≤∫z:X×X,C*(‖f z.1‖*‖g z.2‖)∂m.prod m:=by
      apply integral_mono hI.norm ((hf.norm.mul_prod hg.norm).const_mul C)
      intro z
      change ‖f z.1*g z.2*K z‖≤C*(‖f z.1‖*‖g z.2‖)
      rw [norm_mul,norm_mul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (hKb _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _=_:=by rw [integral_const_mul,integral_prod_mul (fun x:X=>‖f x‖) (fun x:X=>‖g x‖)];ring

include hK hKb in
theorem boundedChargePair_sub {f g u v:X→ℝ}
    (hf:Integrable f m)(hg:Integrable g m)(hu:Integrable u m)(hv:Integrable v m):
    boundedChargePair m K f g-boundedChargePair m K u v=
      boundedChargePair m K (f-u) g+boundedChargePair m K u (g-v):=by
  unfold boundedChargePair
  rw [←integral_sub (boundedChargePair_integrable hK hKb hf hg)
    (boundedChargePair_integrable hK hKb hu hv),
    ←integral_add (boundedChargePair_integrable hK hKb (hf.sub hu) hg)
      (boundedChargePair_integrable hK hKb hu (hg.sub hv))]
  apply integral_congr_ae
  exact ae_of_all _ fun z=>by simp only [Pi.sub_apply];ring

include hK hKb in
theorem boundedChargePair_difference_bound {f g u v:X→ℝ}
    (hf:Integrable f m)(hg:Integrable g m)(hu:Integrable u m)(hv:Integrable v m):
    |boundedChargePair m K f g-boundedChargePair m K u v|≤
      C*(∫x,‖f x-u x‖∂m)*(∫x,‖g x‖∂m)+
      C*(∫x,‖u x‖∂m)*(∫x,‖g x-v x‖∂m):=by
  rw [boundedChargePair_sub hK hKb hf hg hu hv]
  exact (abs_add_le _ _).trans (add_le_add (boundedChargePair_abs_bound hK hKb (hf.sub hu) hg)
    (boundedChargePair_abs_bound hK hKb hu (hg.sub hv)))

include hK hKb hC in
theorem boundedChargePair_tendsto {f:ℕ→X→ℝ}{g:X→ℝ}
    (hf:∀j,Integrable (f j) m)(hg:Integrable g m)
    (hl:Tendsto (fun j=>∫x,‖f j x-g x‖∂m) atTop (𝓝 0)):
    Tendsto (fun j=>boundedChargePair m K (f j) (f j)) atTop (𝓝 (boundedChargePair m K g g)):=by
  let a(j:ℕ):ℝ:=∫x,‖f j x-g x‖∂m
  let b:ℝ:=∫x,‖g x‖∂m
  have ha(j:ℕ):0≤a j:=integral_nonneg fun _=>norm_nonneg _
  have hb:0≤b:=integral_nonneg fun _=>norm_nonneg _
  have hB(j:ℕ):(∫x,‖f j x‖∂m)≤a j+b:=by
    have h1:Integrable (fun x=>‖f j x-g x‖) m:=( (hf j).sub hg).norm
    rw [←integral_add h1 hg.norm]
    exact integral_mono (hf j).norm (h1.add hg.norm) fun x=>by
      change ‖f j x‖ ≤ ‖f j x-g x‖+‖g x‖
      calc
        _=‖f j x-g x+g x‖:=congrArg norm (sub_add_cancel (f j x) (g x)).symm
        _≤_:=norm_add_le _ _
  have hE(j:ℕ):dist (boundedChargePair m K (f j) (f j)) (boundedChargePair m K g g)≤
      C*a j*(a j+b)+C*b*a j:=by
    rw [Real.dist_eq]
    exact (boundedChargePair_difference_bound hK hKb (hf j) (hf j) hg hg).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hB j) (mul_nonneg hC (ha j))) le_rfl)
  have hh:Tendsto (fun j=>C*a j*(a j+b)+C*b*a j) atTop (𝓝 0):=by
    have ht:Tendsto a atTop (𝓝 0):=hl
    simpa using ((tendsto_const_nhds.mul ht).mul (ht.add tendsto_const_nhds)).add
      ((show Tendsto (fun _:ℕ=>C*b) atTop (𝓝 (C*b)) from tendsto_const_nhds).mul ht)
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _=>dist_nonneg) hE hh

end Pair
end YauGap.Rotation
