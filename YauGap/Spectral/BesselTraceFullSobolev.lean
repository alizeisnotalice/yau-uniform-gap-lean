module

public import YauGap.Spectral.BesselTraceMovingJetBound

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Harmonic YauGap.Geometry YauGap.Limit

namespace YauGap.Spectral

variable {n:ℕ}

/-- Actual full spherical H¹ space, defined by closure of all smooth
jets in the round scalar/gradient L² norm, not just centered jets. -/
def fullSphereSobolev (n:ℕ) : Submodule ℝ (SphereJet n) := (smoothSphereJet n).range.topologicalClosure

instance (n:ℕ) : CompleteSpace (fullSphereSobolev n) :=
  (smoothSphereJet n).range.isClosed_topologicalClosure.isComplete.completeSpace_coe

def fullSphereSobolevIn (n:ℕ) : SmoothSphereTests n →ₗ[ℝ] fullSphereSobolev n :=
  (smoothSphereJet n).codRestrict (fullSphereSobolev n) (fun f=>(smoothSphereJet n).range.le_topologicalClosure (LinearMap.mem_range_self _ f))

theorem denseRange_fullSphereSobolevIn (n:ℕ) : DenseRange (fullSphereSobolevIn n) := by
  let V := (smoothSphereJet n).range
  have hD : DenseRange (Set.inclusion V.le_topologicalClosure) :=
    (denseRange_inclusion_iff V.le_topologicalClosure).2 subset_rfl
  intro y
  refine closure_mono ?_ (hD y)
  rintro _ ⟨q,rfl⟩
  obtain ⟨f,hf⟩ := q.property
  exact ⟨f,Subtype.ext hf⟩

/-- Squared volume L² discrepancy between actual scalar functions. -/
def sphereTraceSquaredDistance (n:ℕ) (f g:E (n+2)→ℝ) : ℝ≥0∞ :=
  ∫⁻ x in sphere (0:E (n+2)) 1, ENNReal.ofReal (‖f x-g x‖^2) ∂(μHE[n+1]:Measure (E (n+2)))

theorem sphere_trace_smooth_jet_energy (f:SmoothSphereTests n) :
    (∫⁻ x in sphere (0:E (n+2)) 1,
      ENNReal.ofReal (‖f.val x‖^2+‖Sampling.sphereVolumeGradient f.val x‖^2) ∂(μHE[n+1]:Measure (E (n+2)))) =
        ENNReal.ofReal (‖smoothSphereJet n f‖^2) := by
  rw [← bessel_trace_sphere_volume_eq,← sideMeasure_unitSphere,← bessel_trace_lp_energy]
  apply lintegral_congr_ae
  change (∀ᵐ x ∂sideMeasure (unitSphere n),
    ENNReal.ofReal (‖f.val x‖^2+‖Sampling.sphereVolumeGradient f.val x‖^2)=
      ENNReal.ofReal (‖sideJetL2 (unitSphere n) f.val (SmoothSphereTests.smooth f) x‖^2))
  filter_upwards [sideJetL2_ae (D:=unitSphere n) f.val (SmoothSphereTests.smooth f)] with x hx
  rw [hx,roundJet,WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- Closure gives actual smooth approximants realizing the continuous
volume representative of an arbitrary full H¹ jet. -/
theorem sphere_trace_full_sobolev_approx (p:fullSphereSobolev n)
    (g:E (n+2)→ℝ) (hRep:(sphereValueL2 n p.val:E (n+2)→ℝ)=ᵐ[sphereVolume n] g) :
    ∃ f:ℕ→SmoothSphereTests n,
      Tendsto (fun j=>sphereTraceSquaredDistance n (f j).val g) atTop (𝓝 0) ∧
      ∀j,‖smoothSphereJet n (f j)‖≤‖p‖+1 := by
  let Q := fullSphereSobolevIn n
  have hA (j:ℕ) : ∃ a:SmoothSphereTests n,dist (Q a) p<1/((j:ℝ)+1) := by
    have hd := (denseRange_fullSphereSobolevIn n) p
    obtain ⟨q,⟨a,rfl⟩,hq⟩ := Metric.mem_closure_iff.mp hd _ (by positivity:0<(1:ℝ)/((j:ℝ)+1))
    exact ⟨a,by rwa [dist_comm]⟩
  choose f hf using hA
  let z j := Q (f j)
  have hz : Tendsto z atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall fun _=>dist_nonneg)
      (.of_forall fun j=>(hf j).le)
  have hzNorm (j:ℕ) : ‖z j‖≤‖p‖+1 := by
    have hab := (hf j).le.trans ((div_le_one (by positivity:0<(j:ℝ)+1)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j] : (1:ℝ)≤(j:ℝ)+1))
    calc
      _=‖(z j-p)+p‖ := by rw [sub_add_cancel]
      _≤‖z j-p‖+‖p‖ := norm_add_le _ _
      _≤_ := by rw [←dist_eq_norm];linarith
  refine ⟨f,?_,fun j=>hzNorm j⟩
  let V j := sphereValueL2 n ((z j).val-p.val)
  have hz' : Tendsto (fun j=>(z j).val) atTop (𝓝 p.val) := continuous_subtypeVal.continuousAt.tendsto.comp hz
  have hV : Tendsto V atTop (𝓝 0) := by
    have h := ((sphereValueL2 n).continuous.tendsto (p.val-p.val)).comp (hz'.sub_const p.val)
    simpa only [sub_self,map_zero,V,Function.comp_def] using h
  have hE (j:ℕ) : sphereTraceSquaredDistance n (f j).val g=ENNReal.ofReal (‖V j‖^2) := by
    rw [sphereTraceSquaredDistance,←bessel_trace_sphere_volume_eq,←sideMeasure_unitSphere,←bessel_trace_lp_energy]
    apply lintegral_congr_ae
    have hVal := sphereValueL2_smooth_ae (f j).val (SmoothSphereTests.smooth (f j))
    have hG := hRep.filter_mono (ae_mono (le_of_eq (sideMeasure_unitSphere n)))
    have heq : V j=sphereValueL2 n (z j).val-sphereValueL2 n p.val := map_sub _ _ _
    have hZ : (z j).val=sideJetL2 (unitSphere n) (f j).val (SmoothSphereTests.smooth (f j)) := rfl
    rw [heq,hZ]
    filter_upwards [hVal,hG,Lp.coeFn_sub (sphereValueL2 n (sideJetL2 (unitSphere n) (f j).val (SmoothSphereTests.smooth (f j))))
      (sphereValueL2 n p.val)] with x hx hy hz
    rw [hz,Pi.sub_apply,hx,hy]
  simp_rw [hE]
  simpa only [norm_zero,zero_pow (by norm_num:2≠0),ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hV.norm.pow 2)

theorem sphere_trace_squared_distance_triangle (f g h:E (n+2)→ℝ)
    (hf:Continuous f) (hg:Continuous g) (hh:Continuous h) :
    sphereTraceSquaredDistance n f h≤2*(sphereTraceSquaredDistance n f g+sphereTraceSquaredDistance n g h) := by
  unfold sphereTraceSquaredDistance
  let ν := (μHE[n+1]:Measure (E (n+2))).restrict (sphere 0 1)
  let F x := ENNReal.ofReal (‖f x-g x‖^2)
  let G x := ENNReal.ofReal (‖g x-h x‖^2)
  have hF : Measurable F := ((hf.sub hg).norm.pow 2).measurable.ennreal_ofReal
  have hG : Measurable G := ((hg.sub hh).norm.pow 2).measurable.ennreal_ofReal
  change (∫⁻ x,ENNReal.ofReal (‖f x-h x‖^2) ∂ν)≤2*((∫⁻x,F x∂ν)+(∫⁻x,G x∂ν))
  calc
    _≤∫⁻ x,2*(F x+G x) ∂ν := by
      apply lintegral_mono
      intro x
      dsimp only [F,G]
      rw [show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,
        ←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
      apply ENNReal.ofReal_le_ofReal
      simp only [Real.norm_eq_abs,sq_abs,F,G]
      nlinarith [sq_nonneg ((f x-g x)-(g x-h x))]
    _=_ := by
      change (∫⁻ x,2*(F+G) x ∂ν)=_
      rw [lintegral_const_mul _ (hF.add hG)]
      simp only [Pi.add_apply]
      rw [lintegral_add_left hF]

/-- Difference version used to approximate the actual uncentered
discrepancies, rather than requiring any weak H¹ limit in the theorem's
hypotheses. -/
theorem sphere_trace_squared_distance_sub (a b u v:E (n+2)→ℝ)
    (ha:Continuous a) (hb:Continuous b) (hu:Continuous u) (hv:Continuous v) :
    sphereTraceSquaredDistance n (fun x=>a x-b x) (fun x=>u x-v x)≤
       2*(sphereTraceSquaredDistance n a u+sphereTraceSquaredDistance n b v) := by
  unfold sphereTraceSquaredDistance
  let ν := (μHE[n+1]:Measure (E (n+2))).restrict (sphere 0 1)
  let F x := ENNReal.ofReal (‖a x-u x‖^2)
  let G x := ENNReal.ofReal (‖b x-v x‖^2)
  have hF : Measurable F := ((ha.sub hu).norm.pow 2).measurable.ennreal_ofReal
  have hG : Measurable G := ((hb.sub hv).norm.pow 2).measurable.ennreal_ofReal
  change (∫⁻ x,ENNReal.ofReal (‖(a x-b x)-(u x-v x)‖^2) ∂ν)≤2*((∫⁻x,F x∂ν)+(∫⁻x,G x∂ν))
  calc
    _≤∫⁻ x,2*(F x+G x) ∂ν := by
      apply lintegral_mono
      intro x
      dsimp only [F,G]
      rw [show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,
        ←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))]
      apply ENNReal.ofReal_le_ofReal
      simp only [Real.norm_eq_abs,sq_abs,F,G]
      nlinarith [sq_nonneg ((a x-u x)+(b x-v x))]
    _=_ := by
      change (∫⁻ x,2*(F+G) x ∂ν)=_
      rw [lintegral_const_mul _ (hF.add hG)]
      simp only [Pi.add_apply]
      rw [lintegral_add_left hF]

/-- Literal moving assertion of Lemma 2.2 for full H¹ jets with
actual continuous representatives. The continuous strong L² limit
need not already be asserted H¹: actual bounded smooth approximants
to it follow by a diagonal choice from the given sequence. -/
theorem bessel_trace_lemma22_moving (hn:0<n)
    (η ξ:ℕ→Measure (BesselTraceSphere (E (n+2))))
    [∀i,IsFiniteMeasure (η i)] [∀i,IsFiniteMeasure (ξ i)]
    (M N:ℝ) (hM:0≤M) (hN:0≤N)
    (hη:∀i,η i univ≤ENNReal.ofReal M) (hξ:∀i,ξ i univ≤ENNReal.ofReal N)
    (D:∀i x,BesselTraceRadialBound (η i) (ξ i) n x)
    (p:ℕ→fullSphereSobolev n) (u:ℕ→E (n+2)→ℝ) (v:E (n+2)→ℝ)
    (hu:∀i,Continuous (u i)) (hv:Continuous v)
    (hU:∀i,(sphereValueL2 n (p i).val:E (n+2)→ℝ)=ᵐ[sphereVolume n] u i)
    (K:ℝ) (hK:0≤K) (hp:∀i,‖p i‖≤K)
    (hClose:Tendsto (fun i=>sphereTraceSquaredDistance n (u i) v) atTop (𝓝 0)) :
    MovingInMeasure η (fun i x=>u i x.val) (fun x=>v x.val) := by
  have hDim : Module.finrank ℝ (E (n+2))=(n+1)+1 := by simp [E,Nat.add_assoc]
  choose F hF hFN using fun i=>sphere_trace_full_sobolev_approx (p i) (u i) (hU i)
  have hBound (i j:ℕ) : ‖smoothSphereJet n (F i j)‖≤K+1 := (hFN i j).trans (add_le_add_left (hp i) 1)
  let ε (i:ℕ) := ENNReal.ofReal ((1:ℝ)/((i:ℝ)+1))
  have hεP (i:ℕ) : 0<ε i := ENNReal.ofReal_pos.mpr (by positivity)
  have hε : Tendsto ε atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have hSel (i:ℕ) : ∃ j, sphereTraceSquaredDistance n (F i j).val (u i)≤ε i :=
    (ENNReal.tendsto_nhds_zero.mp (hF i) (ε i) (hεP i)).exists
  choose k hk using hSel
  let G i := F i (k i)
  have hGu : Tendsto (fun i=>sphereTraceSquaredDistance n (G i).val (u i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε (.of_forall fun _=>zero_le) (.of_forall hk)
  have hGv : Tendsto (fun i=>sphereTraceSquaredDistance n (G i).val v) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun i=>2*(sphereTraceSquaredDistance n (G i).val (u i)+sphereTraceSquaredDistance n (u i) v)) atTop (𝓝 0) from
        by simpa only [add_zero,mul_zero] using ENNReal.Tendsto.const_mul (a:=2) (hGu.add hClose) (Or.inr (by norm_num)))
      (.of_forall fun _=>zero_le)
      (.of_forall fun i=>sphere_trace_squared_distance_triangle _ _ _ (SmoothSphereTests.smooth (G i)).continuous (hu i) hv)
  let B := ENNReal.ofReal ((2*(K+1))^2)
  refine bessel_trace_moving_continuous_of_bound n hn hDim η ξ M N hM hN hη hξ D u v hu hv B ENNReal.ofReal_ne_top hClose ?_
  intro i
  let w (j:ℕ) := F i j-G j
  refine ⟨fun j=>(w j).val,fun j=>(SmoothSphereTests.smooth (w j)),?_,fun j=>?_⟩
  · change Tendsto (fun j=>sphereTraceSquaredDistance n (w j).val (fun x=>u i x-v x)) atTop (𝓝 0)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun j=>2*(sphereTraceSquaredDistance n (F i j).val (u i)+sphereTraceSquaredDistance n (G j).val v)) atTop (𝓝 0) from
        by simpa only [add_zero,mul_zero] using ENNReal.Tendsto.const_mul (a:=2) ((hF i).add hGv) (Or.inr (by norm_num)))
      (.of_forall fun _=>zero_le)
    exact .of_forall fun j=>sphere_trace_squared_distance_sub _ _ _ _ (SmoothSphereTests.smooth (F i j)).continuous (SmoothSphereTests.smooth (G j)).continuous (hu i) hv
  · rw [sphere_trace_smooth_jet_energy]
    apply ENNReal.ofReal_le_ofReal
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
    dsimp only [w]
    rw [map_sub]
    exact (norm_sub_le _ _).trans (by linarith [hBound i j,hBound j (k j)])

end YauGap.Spectral
