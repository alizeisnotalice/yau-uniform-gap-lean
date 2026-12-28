module
public import YauGap.Rotation.ProjectedGradientRegularAngle

@[expose] public noncomputable section
open scoped ENNReal Topology ContDiff InnerProductSpace Classical
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Spectral Limit

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n→Bool}

def projectedRegular_bulkSize (M:Set (E (n+2))) (c:Round n→Bool) (f:Bool→E (n+2)→ℝ) (z:E (n+2)) : ℝ :=
  glueSphereRegions M c (fun s q=>Real.sqrt (tensorNormSquared (covariantDerivative (gradient (f s)) q))+
    ‖radialTangentField (gradient (f s)) q‖) z

def projectedRegular_jumpSize (M:Set (E (n+2))) (c:Round n→Bool) (b:E (n+2)→ℝ) (y z:E (n+2)) : ℝ :=
  |b z| * (projectedRegular_angle M c y z+2*dist z y)

def projectedRegular_vectorField (M:Set (E (n+2))) (c:Round n→Bool) (f:Bool→E (n+2)→ℝ) (z:E (n+2)) : E (n+2) :=
  glueSphereRegions M c (fun s=>radialTangentField (gradient (f s))) z

def projectedRegular_vectorPotential (M:Set (E (n+2))) (c:Round n→Bool)
    (f:Bool→E (n+2)→ℝ) (b:E (n+2)→ℝ) (h:ℝ) (y w:E (n+2)) : ℝ≥0∞ :=
    4*localKernelAction (sphereVolume n) (localInversePower (n:ℝ) (5*h/2))
      (fun z=>ENNReal.ofReal (projectedRegular_bulkSize M c f z)) w+
    4*localKernelAction (surfaceMeasure M) (localInversePower (n:ℝ) (5*h/2))
      (fun z=>ENNReal.ofReal (projectedRegular_jumpSize M c b y z)) w

theorem projectedRegular_frozen_potential_le (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    {f:Bool→E (n+2)→ℝ} (hf:∀s,ContDiff ℝ ∞ (f s))
    {a b:E (n+2)→ℝ} (hTrace:∀s,EqOn (f s) a M) (hCharge:EqOn b (sphereTraceCharge M c f) M)
    {y v w:E (n+2)} (hy:y∈M) (hv:‖v‖≤1) (hν:⟪v,outwardSphereNormal M c y⟫_ℝ=0)
    {h:ℝ} (hh:0<h) (hh1:6*h≤1) (hw:dist w y≤h) :
    projectedRegular_potential M c (fun s=>projectedRegular_frozenScalar (gradient (f s)) v) (5*h/2) w≤
      projectedRegular_vectorPotential M c f b h y w := by
  let F:=fun s=>projectedRegular_frozenScalar (gradient (f s)) v
  let K:=localInversePower (X:=E (n+2)) (n:ℝ) (5*h/2)
  unfold projectedRegular_potential projectedRegular_vectorPotential
  refine add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _)
  · unfold localKernelAction
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n+1]:Measure (E (n+2)))) (isCompact_unitSphere n).measurableSet] with z hz
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    change ‖glueSphereRegions M c (roundGradient∘F) z‖≤projectedRegular_bulkSize M c f z
    by_cases hSide:z∈region M c false
    · simpa [F,glueSphereRegions,projectedRegular_bulkSize,hSide] using
        projectedRegular_frozen_gradient_le (smooth_gradient_contDiff (hf false)) v hv hz
    · simpa [F,glueSphereRegions,projectedRegular_bulkSize,hSide] using
        projectedRegular_frozen_gradient_le (smooth_gradient_contDiff (hf true)) v hv hz
  · unfold localKernelAction
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure (E (n+2)))) hM.1.measurableSet] with z hz
    by_cases hNear:dist z w<5*h
    · have hzy:dist z y≤1:=by linarith [dist_triangle z w y]
      refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
      rw [projectedRegular_frozen_jump hM hc hf hTrace hCharge v hz,abs_mul]
      exact mul_le_mul_of_nonneg_left (projectedRegular_angle_frozen_le hM hc hy hz hv hν hzy) (abs_nonneg _)
    · have hK:localInversePower (n:ℝ) (5*h/2) w z=0:=by
        unfold localInversePower
        apply indicator_of_notMem
        intro hz'
        exact hNear (by have h':0<dist z w∧dist z w<2*(5*h/2):=hz';linarith)
      rw [hK,zero_mul,zero_mul]

theorem projectedRegular_surfaceTangent_idempotent (hM:Hypersurface M) {y:E (n+2)} (hy:y∈M)
    (v:E (n+2)) : surfaceTangent M y (surfaceTangent M y v)=surfaceTangent M y v := by
  obtain ⟨U,X,hP,w,hw,rfl⟩:=hM.2.2.2.1 y hy
  rw [surfaceTangent_eq_chart hP hw]
  unfold tangent
  exact Submodule.starProjection_eq_self_iff.mpr (by simp)

theorem projectedRegular_frozen_glue_eq (M:Set (E (n+2))) (c:Round n→Bool)
    (f:Bool→E (n+2)→ℝ) (v z:E (n+2)) (hz:‖z‖=1) :
    glueSphereRegions M c (fun s=>projectedRegular_frozenScalar (gradient (f s)) v) z=
      ⟪v,projectedRegular_vectorField M c f z⟫_ℝ := by
  by_cases hSide:z∈region M c false <;>
    simp [glueSphereRegions,projectedRegular_vectorField,hSide,projectedRegular_frozen_eq _ _ hz]

/-- The actual tangent projection of the regular gradient difference.
No frame choices, angle replacement, or common trace of all components is
assumed. The unit scalar test is chosen from the actual difference; only
its center value has equal sides, by the true normal jump. -/
theorem projectedRegular_vector_pair (n:ℕ) (hn:1≤n) :
    ∃ C>0,∀ (M:Set (E (n+2))) (c:Round n→Bool) (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    (f:Bool→E (n+2)→ℝ) (hf:∀s,ContDiff ℝ ∞ (f s))
    (a b:E (n+2)→ℝ) (hTrace:∀s,EqOn (f s) a M) (hCharge:EqOn b (sphereTraceCharge M c f) M)
    (y x:E (n+2)),y∈M→x∈unitSphere n\M→
    ∀ {h:ℝ},0<h→6*h≤1→dist x y≤h→
    ENNReal.ofReal ‖surfaceTangent M y (projectedRegular_vectorField M c f x-projectedRegular_vectorField M c f y)‖≤
      ENNReal.ofReal C*(projectedRegular_vectorPotential M c f b h y y+
        projectedRegular_vectorPotential M c f b h y x) := by
  obtain ⟨C,hC,hPair⟩:=projectedRegular_scalar_pair n hn
  refine ⟨C,hC,?_⟩
  intro M c hM hc f hf a b hTrace hCharge y x hy hx h hh hh1 hxy
  let W:=projectedRegular_vectorField M c f
  let U:=W x-W y
  let V:=surfaceTangent M y U
  change ENNReal.ofReal ‖V‖≤_
  by_cases hV:V=0
  · simp [hV]
  have hN:0<‖V‖:=norm_pos_iff.mpr hV
  let v:=‖V‖⁻¹ • V
  have hv:‖v‖≤1:=by
    dsimp [v]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hN.le),inv_mul_cancel₀ hN.ne']
  have hvν:⟪v,outwardSphereNormal M c y⟫_ℝ=0:=by
    dsimp [v,V]
    rw [real_inner_smul_left,projectedRegular_surfaceTangent_normal_orthogonal hM hc hy,mul_zero]
  have hInner:⟪v,U⟫_ℝ=‖V‖:=by
    dsimp [v]
    rw [real_inner_smul_left,show ⟪V,U⟫_ℝ=⟪V,V⟫_ℝ by
      dsimp [V]
      rw [projectedRegular_surfaceTangent_self_adjoint hM hy U U,
        projectedRegular_surfaceTangent_self_adjoint hM hy U (surfaceTangent M y U),
        projectedRegular_surfaceTangent_idempotent hM hy]]
    rw [real_inner_self_eq_norm_sq]
    field_simp [hN.ne']
  let F:=fun s=>projectedRegular_frozenScalar (gradient (f s)) v
  have hF (s:Bool):ContDiff ℝ ∞ (F s):=projectedRegular_frozen_smooth (smooth_gradient_contDiff (hf s)) v
  have hEq:F false y=F true y:=by
    apply sub_eq_zero.mp
    rw [projectedRegular_frozen_jump hM hc hf hTrace hCharge v hy,hvν,mul_zero]
  have hyC:= (projectedRegular_glue_contAt_of_eq (M:=M) (c:=c) F (fun s=>(hF s).continuous) y hEq).continuousWithinAt (s:=unitSphere n)
  have hxS : x∈region M c false ∨ x∈region M c true:=by
    have hx':x∈Round n\M:=⟨mem_sphere_zero_iff_norm.mpr hx.1,hx.2⟩
    rw [←region_union M c] at hx'
    exact hx'
  have hxC:ContinuousWithinAt (glueSphereRegions M c F) (unitSphere n) x:=
    hxS.elim (projectedRegular_glue_contWithin_region hM hc F (fun s=>(hF s).continuous) x false)
      (projectedRegular_glue_contWithin_region hM hc F (fun s=>(hF s).continuous) x true)
  have hS:=hPair M c hM hc F hF y x (hM.2.2.1 y hy) hx.1 hyC hxC hh (by linarith) hxy
  rw [projectedRegular_frozen_glue_eq M c f v x hx.1,
    projectedRegular_frozen_glue_eq M c f v y (hM.2.2.1 y hy),←inner_sub_right] at hS
  change ENNReal.ofReal |⟪v,U⟫_ℝ|≤_ at hS
  rw [hInner,abs_of_nonneg hN.le] at hS
  exact hS.trans (mul_le_mul_right (add_le_add
    (projectedRegular_frozen_potential_le hM hc hf hTrace hCharge hy hv hvν hh hh1 (by simpa using hh.le))
    (projectedRegular_frozen_potential_le hM hc hf hTrace hCharge hy hv hvν hh hh1 hxy)) _)

end YauGap.Rotation
