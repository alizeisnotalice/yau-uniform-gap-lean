module

public import YauGap.Sampling.LocalGreenLocalValueWhole

/-! # Actual signed cap modulus and physical one-sided gradient -/

@[expose] public noncomputable section
open Filter Function MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Harmonic YauGap.Separation
variable {n : ℕ}

theorem localCapWhole_log_modulus (hn:2≤n) :
    ∃ C:ℝ,0<C ∧ ∀ {M:Set (E (n+2))} {c:Round n→Bool} {a:ℝ≥0∞}
      {p:sphere (0:E (n+2)) 1} [Nontrivial (localCapTangent (n:=n) p)]
      {R K B:ℝ} {F:Bool→E (n+2)→ℝ} {b:E (n+2)→ℝ} {U:Set (E (n+2))},
      LocalChordCapData M c a p R K B F b U→
      ∀x z:E (n+2),x∈localSphereCapSet p.val (R/4)→z∈localSphereCapSet p.val (R/4)→
      0<dist x z→
      |glueSphereRegions M c F x-glueSphereRegions M c F z|≤
        C*B*(1+K*R)*(dist x z/R)*(1+Real.log (R/dist x z)) := by
  obtain ⟨A,hA,HA⟩:=localChordSurface_cap_log_modulus hn
  obtain ⟨D,hD,HD⟩:=localChord_capRemainder_lip hn
  obtain ⟨l,hl,hLow⟩:=localConformalNormalizer_lower n hn
  let C:=(2*A+D)/l
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro M c a p hT R K B F b U E x z hx hz hd
  let N:=localConformalNormalizer n p.val
  let Z:=glueSphereRegions M c F
  let S:=localSphereCapSet p.val R
  let V:=localChordPotential n (a•surfaceMeasure M) S (localChordSphereCharge b)
  let Q:=fun w=>N*Z w-V w
  let d:=dist x z
  have hR:=E.radiusPos
  have hK:=E.growthNonneg
  have hB:=E.boundNonneg
  have hN:l≤N:=hLow p.val (mem_sphere_zero_iff_norm.mp p.property)
  have hN0:0<N:=hl.trans_le hN
  have hdR:d<R:=by dsimp [d];linarith [dist_triangle x p.val z,mem_ball.mp hx.1,mem_ball.mp hz.1,dist_comm p.val z]
  have hLog:0≤Real.log (R/d):=Real.log_nonneg (by rw [le_div_iff₀ hd];nlinarith)
  have hLog2:1+Real.log (2*R/d)≤2*(1+Real.log (R/d)):=by
    rw [show 2*R/d=2*(R/d) by ring,Real.log_mul (by norm_num) (div_ne_zero hR.ne' hd.ne')]
    linarith [Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)]
  have hG : ∀ w∈({x,z}:Set (YauGap.E (n+2))),∀ s:ℝ,0<s→s≤2*R→(a•surfaceMeasure M).real (closedBall w s)≤K*s^n:=by
    intro w hw s hs hsR
    rcases mem_insert_iff.mp hw with h|h
    · subst w;exact E.growth x hx s hs hsR
    · have h':=mem_singleton_iff.mp h
      subst w;exact E.growth z hz s hs hsR
  have hv:=HA E.hypersurface a E.finiteScale p.val x z hx.2 hz.2 hR
    (by linarith [E.radiusSmall]) hx.1 hz.1 hK hB
    hG
    (localChordSphereCharge b) (localChordSphereCharge_measurable E.chargeContinuous)
    (fun y hy=>by rw [localChordSphereCharge_eq hy.1.2];exact E.chargeBound y hy.1) hd
  have hq:=HD E x z hx hz
  dsimp only at hq
  have hEq : N*|Z x-Z z|=|V x-V z+(Q x-Q z)|:=by
    have h : V x-V z+(Q x-Q z)=N*(Z x-Z z):=by dsimp [Q];ring
    rw [h,abs_mul,abs_of_nonneg hN0.le]
  have H : N*|Z x-Z z|≤(2*A+D)*B*(1+K*R)*(d/R)*(1+Real.log (R/d)):=by
    rw [hEq]
    calc
      _≤|V x-V z| + |Q x-Q z|:=abs_add_le _ _
      _≤A*K*B*d*(1+Real.log (2*R/d))+D*B*(d/R)*(1+K*R):=add_le_add hv hq
      _≤A*K*B*d*(2*(1+Real.log (R/d)))+D*B*(d/R)*(1+K*R):=
        add_le_add (mul_le_mul_of_nonneg_left hLog2 (show 0≤A*K*B*d by positivity)) le_rfl
      _≤2*A*B*(1+K*R)*(d/R)*(1+Real.log (R/d))+
          D*B*(1+K*R)*(d/R)*(1+Real.log (R/d)):=by
        apply add_le_add
        · have hkr:K*R≤1+K*R:=by linarith
          have h := mul_le_mul_of_nonneg_left hkr
            (show 0≤2*A*B*(d/R)*(1+Real.log (R/d)) by positivity)
          calc
            _=2*A*B*(d/R)*(1+Real.log (R/d))*(K*R):=by field_simp [hR.ne']<;>ring
            _≤_:=h.trans_eq (by ring)
        · calc
            _=D*B*(1+K*R)*(d/R):=by ring
            _≤_:=le_mul_of_one_le_right (by positivity) (by linarith)
      _=_:=by ring
  have hvv : |Z x-Z z|≤((2*A+D)*B*(1+K*R)*(d/R)*(1+Real.log (R/d)))/l := by
    apply (le_div_iff₀ hl).2
    have hh:= (mul_le_mul_of_nonneg_right hN (abs_nonneg (Z x-Z z))).trans H
    rw [mul_comm l] at hh
    exact hh
  exact hvv.trans_eq (by dsimp [C,d];ring)

/-- Actual one-sided gradient, from the literal signed cap equation.
The log modulus of the actual charge is needed only in the inner
annulus. The unknown harmonic/volume remainder is never differentiated
under a singular integral. -/
theorem localCapWhole_gradient (hn:2≤n) :
    ∃ C:ℝ,0<C ∧ ∀ {M:Set (E (n+2))} {c:Round n→Bool} {a:ℝ≥0∞}
      {p:sphere (0:E (n+2)) 1} [Nontrivial (localCapTangent (n:=n) p)]
      {R K B:ℝ} {F:Bool→E (n+2)→ℝ} {b:E (n+2)→ℝ} {U:Set (E (n+2))},
      LocalChordCapData M c a p R K B F b U→
      ∀ (s:Bool) (x:E (n+2)),x∈region M c s→x∈localSphereCapSet p.val (R/8)→
      |b x|≤B→
      (∀y∈ball x (R/8)∩M,0<dist y x→
        |b y-b x|≤B*(dist y x/R)*(1+Real.log (R/dist y x)))→
      ‖sphereProjectedGradient (F s) x‖≤C*B*(1+K*R)/R := by
  obtain ⟨A,hA,HA⟩:=localChordSurfaceGradient_cap_inner hn
  obtain ⟨D,hD,HD⟩:=localChord_capRemainder_lip hn
  obtain ⟨l,hl,hLow⟩:=localConformalNormalizer_lower n hn
  let C:=(A+2*D)/l
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro M c a p hT R K B F b U E s x hSide hx hb hMod
  let η:=a•surfaceMeasure M
  letI : IsFiniteMeasure η:=localCancellation_finite_measure E.hypersurface E.finiteScale
  let N:=localConformalNormalizer n p.val
  let Z:=glueSphereRegions M c F
  let S:=localSphereCapSet p.val R
  let V:=localChordPotential n η S (localChordSphereCharge b)
  let W:=fun y=>N*F s y-V y
  have hR:=E.radiusPos
  have hK:=E.growthNonneg
  have hB:=E.boundNonneg
  have hN:l≤N:=hLow p.val (mem_sphere_zero_iff_norm.mp p.property)
  have hN0:0<N:=hl.trans_le hN
  have hx' : x∈localSphereCapSet p.val (R/4):=⟨ball_subset_ball (by linarith) hx.1,hx.2⟩
  have hxM : x∉M:=(region_subset M c s hSide).2
  have hOpen : IsOpen Mᶜ:=E.hypersurface.1.isClosed.isOpen_compl
  obtain ⟨ε,hε,hεsub⟩:=Metric.mem_nhds_iff.mp (hOpen.mem_nhds hxM)
  have hDist : ∀ y∈M,ε≤dist x y:=by
    intro y hy
    by_contra! hbad
    exact hεsub (mem_ball.mpr (by rwa [dist_comm])) hy
  have hGrad := HA E.hypersurface p.val x (mem_sphere_zero_iff_norm.mp p.property) hx.2 a E.finiteScale
    hR (by linarith [E.radiusSmall]) hx'.1 hK hB hb hε hDist (E.growth x hx')
    (localChordSphereCharge b) (localChordSphereCharge_measurable E.chargeContinuous)
    (fun y hy=>by rw [localChordSphereCharge_eq hy.1.2];exact E.chargeBound y hy.1)
    (fun y hy hd=>by rw [localChordSphereCharge_eq (E.hypersurface.2.2.1 y hy.2)];exact hMod y hy hd)
  have hVdiff : DifferentiableAt ℝ V x:=by
    let S':=S∩M
    have hM_ae : ∀ᵐ y∂η,y∈M:=Measure.ae_smul_measure (ae_restrict_mem E.hypersurface.1.measurableSet) a
    have hSS : η.restrict S=η.restrict S':=by
      apply Measure.restrict_congr_set
      filter_upwards [hM_ae] with y hy
      change (y∈S)↔(y∈S∧y∈M)
      simp [hy]
    have hPot : V=localChordPotential n η S' (localChordSphereCharge b):=by
      funext w;unfold V localChordPotential;rw [hSS]
    rw [hPot]
    exact (localChordPotential_hasFDerivAt hn η S'
      ((measurableSet_localSphereCapSet p.val R).inter E.hypersurface.1.measurableSet)
      x hε hB (fun y hy=>hDist y hy.2) _ (localChordSphereCharge_measurable E.chargeContinuous)
      (fun y hy=>by rw [localChordSphereCharge_eq hy.1.2];exact E.chargeBound y hy.1)).differentiableAt
  have hFdiff : DifferentiableAt ℝ (F s) x := (E.smooth s).differentiable (by norm_num) x
  have hWdiff : DifferentiableAt ℝ W x:=(hFdiff.const_mul N).sub hVdiff
  obtain ⟨O,hO,hReg⟩:=E.sides.region_open E.hypersurface s
  have hxO : x∈O:=by rw [hReg] at hSide;exact hSide.2
  obtain ⟨ρ,hρ,hsub⟩:=Metric.mem_nhds_iff.mp ((hO.inter isOpen_ball).mem_nhds
    (show x∈O∩ball p.val (R/4) from ⟨hxO,hx'.1⟩))
  let L:=D*B*(1+K*R)/R
  have hL:0≤L:=by dsimp [L];positivity
  have hLip : ∀ y∈ball x ρ,‖y‖=1→|W y-W x|≤L*dist y x:=by
    intro y hy hy1
    have hyO:=hsub hy
    have hySide : y∈region M c s:=by rw [hReg];exact ⟨mem_sphere_zero_iff_norm.mpr hy1,hyO.1⟩
    have hy' : y∈localSphereCapSet p.val (R/4):=⟨hyO.2,hy1⟩
    have hEqY : Z y=F s y:=eqOn_glueSphereRegions F s hySide
    have hEqX : Z x=F s x:=eqOn_glueSphereRegions F s hSide
    have h:=HD E y x hy' hx'
    dsimp only at h
    change |(N*Z y-V y)-(N*Z x-V x)|≤_ at h
    rw [hEqY,hEqX] at h
    exact h.trans_eq (by dsimp [L];ring)
  have hw:=localChord_projectedGradient_of_local_sphere_lip hx.2 W hWdiff hL hρ hLip
  have he := localChord_projectedGradient_sub_const_mul N (F s) V hFdiff hVdiff
  change ‖sphereProjectedGradient W x‖≤_ at hw
  rw [he] at hw
  have hSum : N*‖sphereProjectedGradient (F s) x‖≤2*L+A*K*B:=by
    rw [←abs_of_nonneg hN0.le,←Real.norm_eq_abs,←norm_smul]
    have hEq : N•sphereProjectedGradient (F s) x=
      (N•sphereProjectedGradient (F s) x-sphereProjectedGradient V x)+sphereProjectedGradient V x:=by abel
    rw [hEq]
    exact (norm_add_le _ _).trans (add_le_add hw hGrad)
  have hBound : 2*L+A*K*B≤(A+2*D)*B*(1+K*R)/R:=by
    have hKR:K*R≤1+K*R:=by linarith
    calc
      _≤2*L+A*B/R*(1+K*R):=by
        apply add_le_add le_rfl
        have hh:=mul_le_mul_of_nonneg_left hKR (show 0≤A*B/R by positivity)
        exact (show A*K*B=A*B/R*(K*R) by field_simp [hR.ne']<;>ring).le.trans hh
      _=_:=by dsimp [L];ring
  have hFinal := (mul_le_mul_of_nonneg_right hN (norm_nonneg (sphereProjectedGradient (F s) x))).trans (hSum.trans hBound)
  -- isolate the uniform conformal normalization
  have hv : ‖sphereProjectedGradient (F s) x‖≤((A+2*D)*B*(1+K*R)/R)/l :=
    (le_div_iff₀ hl).2 (by simpa only [mul_comm] using hFinal)
  exact hv.trans_eq (by dsimp [C];ring)

end YauGap.Sampling
