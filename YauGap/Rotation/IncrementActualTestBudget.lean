module
public import YauGap.Rotation.IncrementSurfaceLocalReceiver

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "T" => CovariantTensor n
local notation "ρ" => sphericalProbability V
set_option maxHeartbeats 2000000

theorem increment_abs_compensated_sum (a p d e z j f b:ℝ)(N:ℝ)(hN:1≤N):
    |a+N*p-d-e-z-j-f-(N-1)*b|≤
      |a|+N* |p|+|d|+|e|+|z|+(|j|+|f|)+(N-1)* |b|:=by
  have ha:=abs_add_le a (N*p)
  have hSub (x y:ℝ):|x-y|≤|x|+|y|:=by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le x 0 y
  have hd:=hSub (a+N*p) d
  have he:=hSub (a+N*p-d) e
  have hz:=hSub (a+N*p-d-e) z
  have hj:=hSub (a+N*p-d-e-z) j
  have hf:=hSub (a+N*p-d-e-z-j) f
  have hb:=hSub (a+N*p-d-e-z-j-f) ((N-1)*b)
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hN)] at hb
  rw [abs_mul,abs_of_nonneg (by linarith only [hN]:0≤N)] at ha
  linarith only [ha,hd,he,hz,hj,hf,hb]

/-- Complete quantitative first-order estimate for the true H¹ scalar
inverse test. Low-order T pair stays explicit; the two signed projector
errors stay explicit, to be cancelled by their actual distinct receivers. -/
theorem increment_actual_test_budget (n:ℕ)(hn:0<n):
    ∃ K:ℝ,0<K∧∀ {M:Set (LocalAmbient n)}(hM:Hypersurface M)
      {c:Separation.Round n→Bool}(hc:Separation.GlobalSides (Separation.wall M) c)
      {P:Set (LocalAmbient n)}(hP:MeasurableSet P)(hPM:P⊆M)
      {t κ C:ℝ},0<t→t≤1/8→0≤κ→0≤C→
      (∀q∈P,∀s,0<s→s≤6*t→surfaceMeasure M (ball q s)≤ENNReal.ofReal (κ*s^n))→
      ∀ {F ξ:LocalAmbient n→ℝ}{Kf Lf Df:ℝ≥0}(hF:LipschitzOnWith Kf F (unitSphere n))
      (hξ:LipschitzOnWith Lf ξ (unitSphere n))
      (hG:LipschitzOnWith Df (fun q=>ξ q*F q) (unitSphere n)),
      let Bf:=actualLipschitzGraph hM hc F hF
      let Bg:=actualLipschitzGraph hM hc _ hG
      let m:=sphericalSurfaceMeasure M
      let mP:=m.restrict (Subtype.val ⁻¹' P)
      let pg:=actualPoissonH1PN hM Bg
      let pf:=actualPoissonH1PN hM Bf
      let Tg:=actualPoissonH1TN hM hc hn Bg
      let Tf:=actualPoissonH1TN hM hc hn Bf
      let U(x:RoundSphere n):CovariantTensor n:=Tg x-ξ x • Tf x
      let Z(x:RoundSphere n):LocalAmbient n:=pg x-ξ x • pf x
      let D(x:RoundSphere n):LocalAmbient n:=actualPoissonH1JN hM Bg x-ξ x • actualPoissonH1JN hM Bf x
      ∀ (Lead Err:RoundSphere n→LocalAmbient n),MemLp Lead 2 m→MemLp Err 2 m→
      (D=ᵐ[m]fun x=>Lead x+Err x)→
      (∀ᵐ x:RoundSphere n∂m,(x:LocalAmbient n)∉P→Lead x=0)→
      ∀ (b:SmoothSphereTests n)(c₀:ℝ),IncrementComponentTest t C b c₀→
      ∀ e v:LocalAmbient n,‖e‖≤1→‖v‖≤1→
      let φ:=incrementScalarDivTest b.val v
      let Q:=incrementSurfaceWedgeTest M c e (fun _=>v) (gradient b.val)
      let H(x:RoundSphere n):LocalAmbient n:=actualTensorColumnCLM e (U x)
      let A₀:=Real.sqrt (∫x:RoundSphere n,‖Z x‖^2∂sphericalProbability (LocalAmbient n))
      let A₁:=Real.sqrt (∫x:RoundSphere n,(‖Tf x‖*‖gradient (radialExtension ξ) x‖)^2∂sphericalProbability (LocalAmbient n))
      let A₂:=Real.sqrt (∫x:RoundSphere n,(actualTensorTraceCLM n (U x))^2∂sphericalProbability (LocalAmbient n))
      let A₃:=Real.sqrt (∫x:RoundSphere n,‖Lead x‖^2∂mP)
      |∫x:RoundSphere n,(-roundLaplacian b.val x)*⟪H x,v⟫_ℝ∂sphericalProbability (LocalAmbient n)|≤
       K*(Real.sqrt (1+C)*t*(A₀+A₁+A₂)+Real.sqrt ((1+C)*κ*t)*A₃)+
       |∫x:RoundSphere n,⟪Err x,Q x⟫_ℝ∂m|+
       |∫x:RoundSphere n,φ x*⟪Err x,e⟫_ℝ∂m|+
       ((n:ℝ)-1)* |∫x:RoundSphere n,b.val x*⟪H x,v⟫_ℝ∂sphericalProbability (LocalAmbient n)|:=by
  obtain ⟨A,hA,hTr⟩:=increment_component_trace_normalized n
  obtain ⟨B,hB,hSurf⟩:=increment_surface_local_receiver n
  let K:=((n:ℝ)+6)*Real.sqrt A+B
  have hK:0<K:=by dsimp[K];positivity
  refine ⟨K,hK,?_⟩
  intro M hM c hc P hP hPM t κ C ht hts hκ hC hGrow F ξ Kf Lf Df hF hξ hG
  dsimp only
  let Bf:=actualLipschitzGraph hM hc F hF
  let Bg:=actualLipschitzGraph hM hc _ hG
  let m:=sphericalSurfaceMeasure M
  let mP:=m.restrict (Subtype.val ⁻¹' P)
  let pg:=actualPoissonH1PN hM Bg
  let pf:=actualPoissonH1PN hM Bf
  let Tg:=actualPoissonH1TN hM hc hn Bg
  let Tf:=actualPoissonH1TN hM hc hn Bf
  let U(x:RoundSphere n):CovariantTensor n:=Tg x-ξ x • Tf x
  let Z(x:RoundSphere n):LocalAmbient n:=pg x-ξ x • pf x
  let D(x:RoundSphere n):LocalAmbient n:=actualPoissonH1JN hM Bg x-ξ x • actualPoissonH1JN hM Bf x
  intro Lead Err hL hErr hDE hSupp b c₀ hb e v he hv
  let φ:=incrementScalarDivTest b.val v
  let Q:=incrementSurfaceWedgeTest M c e (fun _=>v) (gradient b.val)
  let L:=incrementWedgeTest (fun q:LocalAmbient n=>⟪q,e⟫_ℝ) (fun _=>v) (gradient b.val)
  let Bξ:=incrementWedgeTestLip ξ (fun _=>v) (gradient b.val)
  let H(x:RoundSphere n):LocalAmbient n:=actualTensorColumnCLM e (U x)
  let mu:=sphericalProbability (LocalAmbient n)
  let a:=Real.sqrt (∫x:RoundSphere n,‖Z x‖^2∂mu)
  let d:=Real.sqrt (∫x:RoundSphere n,(‖Tf x‖*‖gradient (radialExtension ξ) x‖)^2∂mu)
  let z:=Real.sqrt (∫x:RoundSphere n,(actualTensorTraceCLM n (U x))^2∂mu)
  let j:=Real.sqrt (∫x:RoundSphere n,‖Lead x‖^2∂mP)
  let R:=Real.sqrt A*Real.sqrt (1+C)*t
  let R':=Real.sqrt ((1+C)*κ*t)
  have hξC:Continuous (fun x:RoundSphere n=>ξ x):=hξ.continuousOn.comp_continuous continuous_subtypeVal
    (fun x=>mem_sphere_zero_iff_norm.mp x.property)
  obtain ⟨L0,hL0,hξB⟩:=continuous_sphere_bounded hξC
  have hξρ:MemLp (fun x:RoundSphere n=>ξ x) ∞ mu:=memLp_top_of_bound hξC.aestronglyMeasurable L0 (ae_of_all _ hξB)
  have hZ:MemLp Z 2 mu:=(Lp.memLp pg).sub (hξρ.smul (Lp.memLp pf))
  have hU:MemLp U 2 mu:=(Lp.memLp Tg).sub (hξρ.smul (Lp.memLp Tf))
  have hY:=increment_sphere_gradient_norm_memLp b.property
  have hφ:=increment_sphere_value_memLp (increment_scalarDivTest_smooth b.property v)
  obtain ⟨hTY,hTφ,_,_⟩:=hTr hM hP hPM ht hts hκ hC hGrow b c₀ hb v hv
  have hS:Real.sqrt (A*(1+C)*t^2)=R:=by
    rw [Real.sqrt_mul (mul_nonneg hA.le (by positivity)),Real.sqrt_mul hA.le,Real.sqrt_sq ht.le]
  have hRy:Real.sqrt (∫x:RoundSphere n,‖roundGradient b.val x‖^2∂mu)≤R:=
    (Real.sqrt_le_sqrt hTY).trans_eq hS
  have hRf:Real.sqrt (∫x:RoundSphere n,(φ x)^2∂mu)≤R:=
    (Real.sqrt_le_sqrt hTφ).trans_eq hS
  have h0:|∫x:RoundSphere n,⟪Z x,L x⟫_ℝ∂mu|≤2*a*R:=by
    refine (increment_majorized_inner hZ.norm hY (by norm_num: (0:ℝ)≤2) ?_).trans
      (mul_le_mul_of_nonneg_left hRy (by positivity))
    apply ae_of_all
    intro x
    have h:=increment_wedge_gradient_test_bound e v he hv b.val (mem_sphere_zero_iff_norm.mp x.property)
    rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (norm_nonneg _)]
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)
  have h1:|∫x:RoundSphere n,φ x*⟪Z x,e⟫_ℝ∂mu|≤a*R:=by
    have h:=increment_majorized_pair hZ.norm hφ (by norm_num: (0:ℝ)≤1)
      (h:=fun x:RoundSphere n=>φ x*⟪Z x,e⟫_ℝ)
      (ae_of_all _ fun x=>by
        rw [abs_mul,abs_of_nonneg (norm_nonneg _),one_mul]
        calc
          _≤|φ x| *(‖Z x‖*‖e‖):=mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
          _≤|φ x| *‖Z x‖:=mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) he) (abs_nonneg _)
          _=_:=by ring)
    simpa only [one_mul] using h.trans (mul_le_mul_of_nonneg_left hRf (by positivity))
  obtain ⟨h2,h3⟩:=increment_multiplier_derivative_pairs hM hc hξ Tf e v he hv b.property
  have h2':|∫x:RoundSphere n,⟪actualTensorColumnCLM e (Tf x),Bξ x⟫_ℝ∂mu|≤2*d*R:=
    h2.trans (mul_le_mul_of_nonneg_left hRy (by positivity))
  have h3':|∫x:RoundSphere n,φ x*⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ∂mu|≤d*R:=
    h3.trans (mul_le_mul_of_nonneg_left hRf (by positivity))
  have hτ:MemLp (fun x:RoundSphere n=>actualTensorTraceCLM n (U x)) 2 mu:=
    hU.continuousLinearMap_comp (actualTensorTraceCLM n)
  have h4:|∫x:RoundSphere n,φ x*⟪(x:LocalAmbient n),e⟫_ℝ*actualTensorTraceCLM n (U x)∂mu|≤z*R:=by
    have h:=increment_majorized_pair hτ hφ (by norm_num: (0:ℝ)≤1)
      (h:=fun x:RoundSphere n=>φ x*⟪(x:LocalAmbient n),e⟫_ℝ*actualTensorTraceCLM n (U x))
      (ae_of_all _ fun x=>by
        have hI:|⟪(x:LocalAmbient n),e⟫_ℝ|≤1:=(abs_real_inner_le_norm _ _).trans
          (by rw [mem_sphere_zero_iff_norm.mp x.property,one_mul];exact he)
        rw [abs_mul,abs_mul,one_mul]
        calc
          _≤|φ x| *1* |actualTensorTraceCLM n (U x)|:=by gcongr
          _=_:=by ring)
    simpa only [one_mul] using h.trans (mul_le_mul_of_nonneg_left hRf (by positivity))
  have h5:=hSurf hM hc hP hPM ht hts hκ hC hGrow b c₀ hb e v he hv D Lead Err hL hErr hDE hSupp
  have hForm:=increment_actual_component_grouped_formula hM hc hn hF hξ hG e v b.property
  let a0:=∫x:RoundSphere n,⟪Z x,L x⟫_ℝ∂mu
  let a1:=∫x:RoundSphere n,φ x*⟪Z x,e⟫_ℝ∂mu
  let d0:=∫x:RoundSphere n,⟪actualTensorColumnCLM e (Tf x),Bξ x⟫_ℝ∂mu
  let d1:=∫x:RoundSphere n,φ x*⟪actualTensorColumnCLM e (Tf x),gradient (radialExtension ξ) x⟫_ℝ∂mu
  let z0:=∫x:RoundSphere n,φ x*⟪(x:LocalAmbient n),e⟫_ℝ*actualTensorTraceCLM n (U x)∂mu
  let j0:=∫x:RoundSphere n,⟪D x,Q x⟫_ℝ∂m
  let j1:=∫x:RoundSphere n,φ x*⟪D x,e⟫_ℝ∂m
  let b0:=∫x:RoundSphere n,b.val x*⟪H x,v⟫_ℝ∂mu
  let E0:=|∫x:RoundSphere n,⟪Err x,Q x⟫_ℝ∂m|
  let E1:=|∫x:RoundSphere n,φ x*⟪Err x,e⟫_ℝ∂m|
  change (∫x:RoundSphere n,(-roundLaplacian b.val x)*⟪H x,v⟫_ℝ∂mu)=a0+(n:ℝ)*a1-d0-d1-z0-j0-j1-((n:ℝ)-1)*b0 at hForm
  rw [hForm]
  change |a0+(n:ℝ)*a1-d0-d1-z0-j0-j1-((n:ℝ)-1)*b0|≤
    K*(Real.sqrt (1+C)*t*(a+d+z)+R'*j)+E0+E1+((n:ℝ)-1)* |b0|
  have hn1:1≤(n:ℝ):=by exact_mod_cast hn
  refine (increment_abs_compensated_sum _ _ _ _ _ _ _ _ _ hn1).trans ?_
  change |a0|≤2*a*R at h0
  change |a1|≤a*R at h1
  change |d0|≤2*d*R at h2'
  change |d1|≤d*R at h3'
  change |z0|≤z*R at h4
  change |j0|+|j1|≤B*R'*j+E0+E1 at h5
  have hVol:|a0|+(n:ℝ)* |a1|+|d0|+|d1|+|z0|≤
      ((n:ℝ)+6)*Real.sqrt A*(Real.sqrt (1+C)*t*(a+d+z)):=by
    have h1n:=mul_le_mul_of_nonneg_left h1 (show 0≤(n:ℝ) from Nat.cast_nonneg _)
    have he0:0≤R:=by positivity
    have he1:0≤a*R:=by positivity
    have he2:0≤d*R:=by positivity
    have he3:0≤z*R:=by positivity
    have he4:0≤(n:ℝ)*(d*R):=by positivity
    have he5:0≤(n:ℝ)*(z*R):=by positivity
    have hsum:=add_le_add (add_le_add (add_le_add (add_le_add h0 h1n) h2') h3') h4
    refine hsum.trans ?_
    change 2*a*R+(n:ℝ)*(a*R)+2*d*R+d*R+z*R≤_
    calc
      _≤((n:ℝ)+6)*R*(a+d+z):=by nlinarith only [he1,he2,he3,he4,he5]
      _=_:=by dsimp[R];ring
  have hK₀:((n:ℝ)+6)*Real.sqrt A≤K:=le_add_of_nonneg_right hB.le
  have hKB:B≤K:=le_add_of_nonneg_left (by positivity)
  have hE:0≤Real.sqrt (1+C)*t*(a+d+z):=by positivity
  have hj:0≤R'*j:=by positivity
  have hVb:=hVol.trans (mul_le_mul_of_nonneg_right hK₀ hE)
  have hC1:B*R'*j≤K*R'*j:=by gcongr
  have hSb:=h5.trans (add_le_add (add_le_add hC1 le_rfl) le_rfl)
  nlinarith only [hVb,hSb]

end YauGap.Rotation
