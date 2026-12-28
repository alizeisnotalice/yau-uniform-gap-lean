module

public import YauGap.Sampling.LocalGreenLocalValueAnnulus
public import YauGap.Sampling.LocalSphereCapKernel

/-! # The true local conformal surface gradient, with full cap source -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

namespace YauGap.Sampling

open YauGap.Geometry YauGap.Harmonic

variable {n : ℕ}

theorem localChordValue_eq_conformal (n : ℕ) (p y : E (n+2)) :
    localChordValue n p y=localConformalGreen n p y := by
  rw [localChordValue,localConformalGreen,dist_comm p y,show 1-(n:ℝ)=-((n:ℝ)-1) by ring]

theorem localChordTangentGradient_norm_le (hn : 1≤n) {x y : E (n+2)} (hx : ‖x‖=1)
    (hr : 0<dist x y) :
    ‖localChordTangentGradient n x y‖≤2*((n:ℝ)-1)*dist x y^(-(n:ℝ)) := by
  let w:=localChordAmbientGradient n x y
  have h : ‖roundProjection x w‖≤2*‖w‖ := by
    unfold roundProjection
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,hx,mul_one]
    linarith [show |⟪w,x⟫_ℝ|≤‖w‖ from by simpa only [hx,mul_one] using abs_real_inner_le_norm w x]
  unfold localChordTangentGradient
  change ‖roundProjection x w‖≤_
  refine h.trans_eq ?_
  rw [show ‖w‖=((n:ℝ)-1)*dist x y^(-(n:ℝ)) from localChordAmbientGradient_norm n hn hr]
  ring

/-- The true conformal primary surface potential has a uniformly
bounded differentiated gradient in the cap interior off M, for
log-Lipschitz charge at the target and the actual n-growth budget.
The annular part is the whole surface annulus at x; the cut cap does
not incorrectly enter the cancellation theorem. -/
theorem localChordSurfaceGradient_cap (hn : 2≤n) :
    ∃ C : ℝ,0<C ∧ ∀ {M:Set (E (n+2))} (hM:Hypersurface M)
      (p x:E (n+2)) (hp:‖p‖=1) (hx:‖x‖=1) (c:ℝ≥0∞) (hc:c≠⊤)
      {R K B b₀ ε:ℝ},0<R→R≤1/2→x∈ball p (R/4)→0≤K→0≤B→|b₀|≤B → 0<ε →
      (∀y∈M,ε≤dist x y)→
      (∀s:ℝ,0<s→s≤2*R→(c•surfaceMeasure M).real (closedBall x s)≤K*s^n)→
      ∀ charge:E (n+2)→ℝ,Measurable charge→
      (∀y∈localSphereCapSet p R∩M,|charge y|≤B)→
      (∀y∈ball x (R/2)∩M,0<dist y x →
        |charge y-b₀|≤B*(dist y x/R)*(1+Real.log (R/dist y x)))→
      ‖sphereProjectedGradient (localChordPotential n (c•surfaceMeasure M) (localSphereCapSet p R) charge) x‖≤C*K*B := by
  obtain ⟨D,hD,H⟩:=localChordGradient_charge_annulus hn
  let L:=(n:ℝ)-1
  have hL : 0<L:=sub_pos.mpr (by exact_mod_cast (show 1<n by omega))
  let C:=D+2*L*4^n
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro M hM p x hp hx c hc R K B b₀ ε hR hR1 hxP hK hB hb₀ hε hDist hGrowth charge hm hCharge hMod
  let η:=c•surfaceMeasure M
  letI : IsFiniteMeasure η:=localCancellation_finite_measure hM hc
  let S:=localSphereCapSet p R∩M
  let e:=min (ε/2) (R/4)
  let b:=R/2
  let A:=localCancellationAnnulus x e b∩M
  let U:=S\A
  let f y:=charge y • localChordTangentGradient n x y
  have he : 0<e:=lt_min (half_pos hε) (by positivity)
  have heb : e<b:=lt_of_le_of_lt (min_le_right _ _) (by dsimp [b];linarith)
  have hS : MeasurableSet S:=(measurableSet_localSphereCapSet p R).inter hM.1.measurableSet
  have hA : MeasurableSet A:=(measurable_localCancellationAnnulus x e b).inter hM.1.measurableSet
  have hM_ae : ∀ᵐ y∂η,y∈M:=Measure.ae_smul_measure (ae_restrict_mem hM.1.measurableSet) c
  have hA_sub : A⊆S:=by
    intro y hy
    refine ⟨⟨?_,hM.2.2.1 y hy.2⟩,hy.2⟩
    change dist y p<R
    have h := dist_triangle y x p
    have h' := mem_ball.mp hxP
    have h'' : dist y x<b:=hy.1.2
    dsimp [b] at h''
    linarith
  have hAS : η.restrict (localCancellationAnnulus x e b)=η.restrict A := by
    apply Measure.restrict_congr_set
    filter_upwards [hM_ae] with y hy
    change (y∈localCancellationAnnulus x e b)↔(y∈localCancellationAnnulus x e b∧y∈M)
    simp [hy]
  have hSS : η.restrict (localSphereCapSet p R)=η.restrict S := by
    apply Measure.restrict_congr_set
    filter_upwards [hM_ae] with y hy
    change (y∈localSphereCapSet p R)↔(y∈localSphereCapSet p R∧y∈M)
    simp [hy]
  have hInner : ‖∫ y in A,f y∂η‖≤D*K*B := by
    rw [show η.restrict A=η.restrict (localCancellationAnnulus x e b) from hAS.symm]
    exact H hM x hx c hc hK hR (by linarith) he heb (by rfl : b≤R/2) hB hb₀
      (fun s hs hsR=>hGrowth s hs (by linarith)) charge hm
      (fun y hy=>⟨hCharge y (hA_sub hy),hMod y ⟨hy.1.2,hy.2⟩ (he.trans hy.1.1)⟩)
  have hOuter : ‖∫ y in U,f y∂η‖≤(2*L*4^n)*K*B := by
    have hN : ∀ᵐ y∂η.restrict U,‖f y‖≤B*(2*L*b^(-(n:ℝ))) := by
      filter_upwards [ae_restrict_mem (μ:=η) (hS.diff hA)] with y hy
      have hεY := hDist y hy.1.2
      have hY : b≤dist y x := by
        by_contra! hbad
        have heY : e<dist y x:=by rw [dist_comm];exact (lt_of_le_of_lt (min_le_left _ _) (by linarith : ε/2<ε)).trans_le hεY
        exact hy.2 ⟨⟨heY,hbad⟩,hy.1.2⟩
      dsimp [f]
      rw [norm_smul,Real.norm_eq_abs]
      have h := localChordTangentGradient_norm_le (by omega : 1≤n) hx (hε.trans_le hεY)
      rw [dist_comm x y] at h
      exact mul_le_mul (hCharge y hy.1) (h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (half_pos hR) hY (neg_nonpos.mpr (Nat.cast_nonneg n)))
        (by positivity))) (norm_nonneg _) hB
    have hMass : η.real U≤K*(2*R)^n := by
      apply (measureReal_mono (s₂:=closedBall x (2*R)) ?_ (measure_lt_top η _).ne).trans
        (hGrowth (2*R) (by positivity) le_rfl)
      intro y hy
      change dist y x≤2*R
      have h:=dist_triangle y p x
      have hr : dist y p<R:=hy.1.1.1
      linarith [mem_ball.mp hxP,dist_comm p x]
    refine (norm_setIntegral_le_of_norm_le_const_ae (measure_lt_top η U) hN).trans ?_
    calc
      _≤ B*(2*L*b^(-(n:ℝ)))*(K*(2*R)^n):=mul_le_mul_of_nonneg_left hMass (by positivity)
      _=_:=by
        dsimp only [b]
        rw [Real.rpow_neg (by positivity),Real.rpow_natCast,div_pow,mul_pow]
        field_simp [(pow_ne_zero _ hR.ne')]
        ring_nf
        rw [show (2:ℝ)^(n*2)=4^n by rw [Nat.mul_comm,pow_mul];norm_num]
  have hI : IntegrableOn f S η := by
    apply Integrable.of_bound (hm.smul (localChordTangentGradient_measurable x)).aestronglyMeasurable
      (B*(2*L*ε^(-(n:ℝ))))
    filter_upwards [ae_restrict_mem (μ:=η) hS] with y hy
    dsimp [f]
    rw [norm_smul,Real.norm_eq_abs]
    have hεY := hDist y hy.2
    exact mul_le_mul (hCharge y hy) ((localChordTangentGradient_norm_le (by omega : 1≤n) hx
      (hε.trans_le hεY)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hε hεY (neg_nonpos.mpr (Nat.cast_nonneg n))) (by positivity)))
      (norm_nonneg _) hB
  have hGrad := localChordPotential_sphereGradient hn η S hS x hε hB
    (fun y hy=>hDist y hy.2) charge hm hCharge
  have hPot : localChordPotential n η (localSphereCapSet p R) charge=localChordPotential n η S charge := by
    funext z
    unfold localChordPotential
    rw [hSS]
  rw [hPot,hGrad]
  change ‖∫ y in S,f y∂η‖≤_
  have hEq : ∫ y in S,f y∂η=(∫ y in A,f y∂η)+(∫ y in U,f y∂η) := by
    rw [setIntegral_sdiff hA hI hA_sub]
    abel
  rw [hEq]
  exact (norm_add_le _ _).trans ((add_le_add hInner hOuter).trans_eq (by dsimp [C];ring))

end YauGap.Sampling
