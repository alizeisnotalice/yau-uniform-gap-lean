module
public import YauGap.Limit.SelectedRetainedMargins
public import YauGap.Limit.ActualPositiveFamilyLocal
public import YauGap.Sampling.LocalPhysicalDensityCrosswalk

@[expose] public noncomputable section
open scoped ContDiff ENNReal Topology InnerProductSpace BigOperators
open MeasureTheory Set Filter Metric Function
namespace YauGap.Limit
open Harmonic Geometry Separation Resolvent Sampling Normalization Hodge Intrinsic YauGap.Normal YauGap.Frequency

variable {n:ℕ}{M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}

/-- The local estimates (4.5 region) for the actual four fields on the
same selected hypersurface. Uniform constants depend on n and the
fixed positive truncation K₀, not on σ or sheet density. True §4.2
and true one-step Z gradient are invoked, not postulated. -/
theorem uniform_selected_region_local_allcaps (hn:2≤n){K:ℝ}(hK:0<K):
    ∃τ ρ L R C:ℝ,0<τ∧τ≤1/16∧0<ρ∧ρ≤1/16∧0<L∧0<R∧0<C∧∀ {δ₀:ℝ},0<δ₀→δ₀≤1→
      ∀ {M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}
        (P:SelectedPhysicalData M hM){Λ c₀ δ B:ℝ}{i:ℕ}
        (D:ActualSelectedCenter P (show 0<n by omega) K Λ c₀ δ B i)
        (H:ActualSelectedPositiveH P (show 0<n by omega) i)
        (x:E (n+2))(hx:x∈D.widerRegion H),
      let Q:=P.filtered (show 0<n by omega)
      let d:=Q.radius δ₀ i x
      let ν:=ENNReal.ofReal (Q.σ i)⁻¹ • Q.area i
      let Δ:=(localNormalizedTrace ν x (τ*d) univ).toReal
      (∀s y,y∈region (Q.M i) (Q.c i) s→y∈ball x (ρ*d)→
        d*‖roundGradient ((Q.A i).chambers s) y‖≤L∧
        d*‖roundGradient ((Q.B i).chambers s) y‖≤L∧
        d*‖roundGradient (H.A.chambers s) y‖≤L∧
        d*‖roundGradient (D.Z.chambers s) y‖≤L)∧
      (∀y∈ball x (ρ*d)∩unitSphere n,
        |(Q.A i).value y|≤R∧|(Q.B i).value y|≤R∧H.A.value y≤R∧0≤H.A.value y∧
        0≤D.Z.value y∧D.Z.value y≤1)∧
      (∀y∈ball x (ρ*d)∩Q.M i,D.g y=1∧Δ*|H.charge.value y|≤C)∧
      (∀y∈ball x (ρ*d)∩unitSphere n,∀s:ℝ,0<s → s≤ρ*d →
        (Q.area i).real (ball y s)≤C*Δ*(Q.σ i/d)*s^n):=by
  obtain ⟨τ,θ,A,hτ,hτ16,hθ,hθ16,hA,hFam⟩:=actual_positive_family_finite_local n hn
  let F:=(4:ℝ)^(n+8)*(2:ℝ)^(n+10)
  let L₁:=F*(8*A*K)
  have hF:1≤F:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hL₁:0<L₁:=by dsimp[L₁];positivity
  obtain ⟨r,hr,hrθ,hExcl⟩:=uniform_sublevel_local_exclusion hθ (by linarith) hL₁.le
  let β:=min (r/2) (1/16:ℝ)
  have hβ:0<β:=lt_min (by positivity) (by norm_num)
  have hβ16:β≤1/16:=min_le_right _ _
  obtain ⟨LZ,hLZ,hZGrad⟩:=uniform_actual_Z_local_gradient_allcaps n hn hβ hβ16
  let ρ:=min θ (min (β/8) (τ/16))
  have hρ:0<ρ:=lt_min hθ (lt_min (by positivity) (by positivity))
  have hρ1:ρ≤θ:=min_le_left _ _
  have hρ2:ρ≤β/8:=(min_le_right _ _).trans (min_le_left _ _)
  have hρ3:ρ≤τ/16:=(min_le_right _ _).trans (min_le_right _ _)
  let L:=max L₁ LZ
  let R:=F*(4*A*K)+1
  let Cδ:=2*Real.exp ((n:ℝ)/4)*2^n*2^n
  let C₁:=A*(1+Cδ)*(4*K)
  let C₂:=(4*Real.exp ((n:ℝ)/4)*2^n/τ)*(4:ℝ)^(n-1)
  let C:=max C₁ C₂
  have hL:0<L:=hL₁.trans_le (le_max_left _ _)
  have hR:0<R:=by dsimp[R,F];positivity
  have hC:0<C:=(show 0<C₁ by dsimp[C₁,Cδ];positivity).trans_le (le_max_left _ _)
  refine ⟨τ,ρ,L,R,C,hτ,hτ16,hρ,hρ1.trans hθ16,hL,hR,hC,?_⟩
  intro δ₀ hδ₀ hδ₁ M hM P Λ c₀ δ B i D H x hx Q d ν Δ
  have hxS:x∈unitSphere n:=hx.1
  have hHcenter:H.A.value x<4*K:=hx.2.2.2.1
  have hH0:0≤H.A.value x:=H.nonnegative x hxS
  let p:sphere (0:E (n+2)) 1:=⟨x,mem_sphere_zero_iff_norm.mpr hxS⟩
  let ht:=div_pos (P.hσ i) (P.hκ i)
  have hKpos:∀q∈Q.M i,0≤(P.H i).value q:=fun q hq=>(abs_nonneg _).trans (P.majorant i q)
  have hHfam:=hFam (Q.hM i) (Q.hc i) (P.hκ i) (P.hσ i) hδ₀ hδ₁ (P.H i) hKpos p
  have hPosFam(b:Bool):=
    hFam (Q.hM i) (Q.hc i) (P.hκ i) (P.hσ i) hδ₀ hδ₁ (smoothMajorantPart (P.u i) (P.H i) b)
      (fun q hq=>(smoothMajorantPart_nonneg (P.u i) (P.H i) (fun q hq=>P.majorant i q) b q hq).1) p
  have hLoc:=H.local_bounds hxS (by
    obtain ⟨a,ha,hD⟩:=physicalDensityRadius_positive (Q.hM i) (show 0<n by omega) (P.κ i) (P.hσ i) hδ₀ hδ₁
    exact ha.trans_le (hD x hxS).1) (fun j hj=>(hHfam.2 j hj).1)
  obtain ⟨e,he,hD⟩:=physicalDensityRadius_positive (Q.hM i) (show 0<n by omega) (P.κ i) (P.hσ i) hδ₀ hδ₁
  have hd:0<d:=he.trans_le (hD x hxS).1
  have hd1:d≤1:=(hD x hxS).2.trans hδ₁
  let Htrace:=selectedPositiveH P (show 0<n by omega) i
  obtain ⟨H'⟩:=exists_actualChamberExtension (Q.hM i) (Q.hc i) Htrace.smooth
  have hHtrace:EqOn H.h.value Htrace.value (Q.M i):=H.trace_eq
  have hHeq:EqOn H'.value H.A.value (unitSphere n):=H'.value_eq_of_trace H.A hHtrace.symm
  have hGrad (p₀ a b:ℕ)(hp:p₀=n+8)(ha:n+6≤a)(hab:a+b≤2*(n+8))(hb:b≤n+10)
      (T:ActualChamberExtension (Q.hM i) (Q.hc i) (physicalFilter (Q.hM i) (show 0<n by omega) ht p₀ a b (P.u i)).value
        (physicalFilter (Q.hM i) (show 0<n by omega) ht p₀ a b (P.u i)).smooth)
      (s:Bool)(y:E (n+2))(hy:y∈region (Q.M i) (Q.c i) s)(hyr:y∈ball x (θ*d)):
      d*‖roundGradient (T.chambers s) y‖≤L₁:=by
    have h:=physicalFilter_local_grad_bound (Q.hM i) (Q.hc i) (show 0<n by omega) ht
      (P.u i) (P.H i) (fun q hq=>P.majorant i q) ha hab x hd hA.le
      (fun s j hj=>(hPosFam s |>.2 j hj).1) T H' hxS s y hy hyr
    have hpow:(2:ℝ)^b≤2^(n+10):=pow_le_pow_right₀ (by norm_num) hb
    calc
      _≤(4:ℝ)^p₀*2^b*(2*A*H'.value x):=h
      _=(4:ℝ)^(n+8)*2^b*(2*A*H.A.value x):=by rw[hHeq hxS,hp]
      _≤F*(2*A*H.A.value x):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _≤L₁:=by dsimp[L₁];nlinarith[mul_le_mul_of_nonneg_left hHcenter.le (show 0≤F*(2*A) by positivity)]
  have hW (s:Bool)(y:E (n+2))(hy:y∈region (Q.M i) (Q.c i) s)(hyr:y∈ball x (θ*d)):
      d*‖roundGradient ((Q.A i).chambers s) y‖≤L₁:=
    hGrad (n+8) (n+9) (n+7) rfl (by omega) (by omega) (by omega) (Q.A i) s y hy hyr
  have hV (s:Bool)(y:E (n+2))(hy:y∈region (Q.M i) (Q.c i) s)(hyr:y∈ball x (θ*d)):
      d*‖roundGradient ((Q.B i).chambers s) y‖≤L₁:=
    hGrad (n+8) (n+8) (n+8) rfl (by omega) (by omega) (by omega) (Q.B i) s y hy hyr
  have hMargin:=hExcl (Q.B i) hxS hd hd1 hx.2.1.le hV
  let U:=ball x (r*d)
  have hG:EqOn D.g (fun _=>1) (Q.M i∩U):=by
    intro y hy
    apply D.g_eq_one hy.1
    have h:=hMargin y hy.1 (by rw[dist_comm];exact mem_ball.mp hy.2)
    have hOut:y∉{q|Q.f i q<D.t}:=by change ¬Q.f i y<D.t;linarith[D.threshold.2]
    rw[D.outside_v y hOut];norm_num
  have hU:closedBall p.val (β*d)∩unitSphere n⊆U:=by
    intro y hy
    exact mem_ball.mpr ((mem_closedBall.mp hy.1).trans_lt (by
      change β*d<r*d
      exact mul_lt_mul_of_pos_right ((min_le_left (r/2) (1/16:ℝ)).trans_lt (by linarith)) hd))
  have hZG:=hZGrad hδ₀ hδ₁ (Q.hM i) (Q.hc i) (P.hκ i) (P.hσ i) D.hg D.hz D.Z D.resolvent_z D.range_Z p U hU hG
  have hS1:ball x (ρ*d)⊆ball x (θ*d):=ball_subset_ball (mul_le_mul_of_nonneg_right hρ1 hd.le)
  have hS2:ball x (ρ*d)⊆ball x (β*d/8):=ball_subset_ball
    ((mul_le_mul_of_nonneg_right hρ2 hd.le).trans_eq (by ring))
  have hS3:ball x (ρ*d)⊆U:=ball_subset_ball (mul_le_mul_of_nonneg_right
      (hρ2.trans (by have hb:β≤r/2:=min_le_left _ _;linarith)) hd.le)
  refine ⟨?_ ,?_ ,?_ ,?_⟩
  · intro s y hy hyr
    have hH: d*‖roundGradient (H.A.chambers s) y‖≤L₁:=(hLoc.2 s y hy (hS1 hyr)).trans
      (by dsimp[L₁];nlinarith[mul_le_mul_of_nonneg_left hHcenter.le hA.le,
        mul_le_mul_of_nonneg_right hF (show 0≤8*A*K by positivity)])
    exact ⟨(hW s y hy (hS1 hyr)).trans (le_max_left _ _),(hV s y hy (hS1 hyr)).trans (le_max_left _ _),
      hH.trans (le_max_left _ _),(hZG s y hy (hS2 hyr)).trans (le_max_right _ _)⟩
  · intro y hy
    have hHval:=hLoc.1 y ⟨hS1 hy.1,hy.2⟩
    have hBound (a b:ℕ)(ha:n+6≤a)(hab:a+b≤2*(n+8))(hb:b≤n+10)
      (T:ActualChamberExtension (Q.hM i) (Q.hc i)
        (physicalFilter (Q.hM i) (show 0<n by omega) ht (n+8) a b (P.u i)).value
        (physicalFilter (Q.hM i) (show 0<n by omega) ht (n+8) a b (P.u i)).smooth):
      |T.value y|≤R:=by
        have he:=physicalFilter_extension_abs_bound (Q.hM i) (show 0<n by omega) ht (Q.hc i)
          (P.u i) (P.H i) (fun q hq=>P.majorant i q) ha hab T H' y hy.2
        have he':|T.value y|≤(4:ℝ)^(n+8)*(2:ℝ)^b*H.A.value y:=
          (show |T.value y|≤(4:ℝ)^(n+8)*(2:ℝ)^b*H'.value y from he).trans_eq (by rw[hHeq hy.2])
        refine he'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) hb) (by positivity)) (H.nonnegative y hy.2)).trans ?_)
        exact (mul_le_mul_of_nonneg_left (hHval.trans (mul_le_mul_of_nonneg_left hHcenter.le hA.le)) (by positivity)).trans
          (by change F*(A*(4*K))≤F*(4*A*K)+1;linarith only [show F*(A*(4*K))=F*(4*A*K) by ring])
    exact ⟨hBound _ _ (by omega) (by omega) (by omega) (Q.A i),
      hBound _ _ (by omega) (by omega) (by omega) (Q.B i),
      hHval.trans ((mul_le_mul_of_nonneg_left hHcenter.le hA.le).trans (by
        change A*(4*K)≤F*(4*A*K)+1
        nlinarith [mul_le_mul_of_nonneg_right hF (show 0≤4*A*K by positivity)])),H.nonnegative y hy.2,
      (D.range_Z y hy.2).1,(D.range_Z y hy.2).2⟩
  · intro y hy
    have hyS: y∈unitSphere n:=(Q.hM i).2.2.1 y hy.2
    have hPre:=H.local_compensated_charge hxS hy.2 (δ:=Δ) (C:=Cδ) (A:=A)
      ENNReal.toReal_nonneg hHfam.1 hA.le
      (fun j hj=>(hHfam.2 j hj).2 y ⟨hS1 hy.1,hyS⟩)
      (fun j hj=>(hHfam.2 j hj).1.1 y ⟨hS1 hy.1,hyS⟩)
    refine ⟨hG ⟨hy.2,hS3 hy.1⟩,hPre.trans ?_⟩
    exact (mul_le_mul_of_nonneg_left hHcenter.le (by dsimp[Cδ];positivity)).trans (le_max_left _ _)
  · intro y hy s hs hsρ
    have hNear:dist y x≤τ*d/8:= (mem_ball.mp hy.1).le.trans
      ((mul_le_mul_of_nonneg_right hρ3 hd.le).trans (by nlinarith[mul_pos hτ hd]))
    have hsSmall:s≤τ*d/8:=hsρ.trans
      ((mul_le_mul_of_nonneg_right hρ3 hd.le).trans (by nlinarith[mul_pos hτ hd]))
    have heq:=localOriginalDensity_eq_cap (Q.hM i) (ENNReal.ofReal (P.κ i)) (P.hσ i)
      (show 0<τ*d by positivity) x
    have hG:=localPhysical_improved_area (Q.hM i) (show 0<n by omega) (ENNReal.ofReal (P.κ i))
      ENNReal.ofReal_ne_top (P.hσ i) hτ hd (by nlinarith[mul_le_mul_of_nonneg_right hτ16 hd.le])
      x y hy.2 hNear hs hsSmall
    rw[heq] at hG
    change (Q.area i).real (ball y s)≤(4*Real.exp ((n:ℝ)/4)*2^n/τ)*(4^(n-1)*Δ)*(P.σ i/d)*s^n at hG
    have he:(4*Real.exp ((n:ℝ)/4)*2^n/τ)*(4^(n-1)*Δ)*(P.σ i/d)*s^n=C₂*Δ*(P.σ i/d)*s^n:=by dsimp[C₂];ring
    refine (hG.trans_eq he).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) ENNReal.toReal_nonneg) (div_nonneg (P.hσ i).le hd.le)) (pow_nonneg hs.le _)


/-- Fixed-cap specialization of the stronger uniform-cap local estimate. -/
theorem uniform_selected_region_local (hn:2≤n){K δ₀:ℝ}(hK:0<K)(hδ₀:0<δ₀)(hδ₁:δ₀≤1):
    ∃τ ρ L R C:ℝ,0<τ∧τ≤1/16∧0<ρ∧ρ≤1/16∧0<L∧0<R∧0<C∧
      ∀ {M:ℕ→Set (E (n+2))}{hM:∀i,Hypersurface (M i)}
        (P:SelectedPhysicalData M hM){Λ c₀ δ B:ℝ}{i:ℕ}
        (D:ActualSelectedCenter P (show 0<n by omega) K Λ c₀ δ B i)
        (H:ActualSelectedPositiveH P (show 0<n by omega) i)
        (x:E (n+2))(hx:x∈D.widerRegion H),
      let Q:=P.filtered (show 0<n by omega)
      let d:=Q.radius δ₀ i x
      let ν:=ENNReal.ofReal (Q.σ i)⁻¹ • Q.area i
      let Δ:=(localNormalizedTrace ν x (τ*d) univ).toReal
      (∀s y,y∈region (Q.M i) (Q.c i) s→y∈ball x (ρ*d)→
        d*‖roundGradient ((Q.A i).chambers s) y‖≤L∧
        d*‖roundGradient ((Q.B i).chambers s) y‖≤L∧
        d*‖roundGradient (H.A.chambers s) y‖≤L∧
        d*‖roundGradient (D.Z.chambers s) y‖≤L)∧
      (∀y∈ball x (ρ*d)∩unitSphere n,
        |(Q.A i).value y|≤R∧|(Q.B i).value y|≤R∧H.A.value y≤R∧0≤H.A.value y∧
        0≤D.Z.value y∧D.Z.value y≤1)∧
      (∀y∈ball x (ρ*d)∩Q.M i,D.g y=1∧Δ*|H.charge.value y|≤C)∧
      (∀y∈ball x (ρ*d)∩unitSphere n,∀s:ℝ,0<s → s≤ρ*d →
        (Q.area i).real (ball y s)≤C*Δ*(Q.σ i/d)*s^n):=by
  obtain ⟨τ,ρ,L,R,C,hτ,hτ16,hρ,hρ16,hL,hR,hC,h⟩:=uniform_selected_region_local_allcaps hn hK
  exact ⟨τ,ρ,L,R,C,hτ,hτ16,hρ,hρ16,hL,hR,hC,h hδ₀ hδ₁⟩

end YauGap.Limit
