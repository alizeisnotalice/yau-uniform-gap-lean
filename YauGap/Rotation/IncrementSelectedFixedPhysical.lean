module
public import YauGap.Rotation.IncrementSelectedSourceAux
public import YauGap.Rotation.IncrementSelectedErrorNormalization

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Sampling YauGap.Normalization YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal
namespace YauGap.Rotation
variable {n:ℕ}{Ms:ℕ→Set (E (n+2))}{hMs:∀i,Hypersurface (Ms i)} {P:SelectedPhysicalData Ms hMs}{hn:2≤n}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "ρ" => sphericalProbability V
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 2400000

theorem increment_weightedLp_norm {X F:Type*}[MeasurableSpace X][NormedAddCommGroup F][InnerProductSpace ℝ F]
    {m:Measure X}(ξ:X→ℝ)(hξ:MemLp ξ ∞ m)(f:Lp F 2 m):
    let u:Lp F 2 m:=(hξ.smul (Lp.memLp f)).toLp (fun x=>ξ x•f x)
    ‖u‖=Real.sqrt (∫x,(ξ x)^2*‖f x‖^2∂m):=by
  dsimp only
  let u:Lp F 2 m:=(hξ.smul (Lp.memLp f)).toLp (fun x=>ξ x•f x)
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [←incrementVolume_Lp_norm_sq u,Real.sq_sqrt (integral_nonneg fun _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  apply integral_congr_ae
  have hu:MemLp (fun x=>ξ x•f x) 2 m := hξ.smul (Lp.memLp f)
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [show u x=ξ x•f x from hx,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem increment_weightedLp_difference (ξ:S→ℝ)(hξ:MemLp ξ ∞ ρ)(a b:Lp V 2 ρ):
    Real.sqrt (∫x:S,‖a x-ξ x•b x‖^2∂ρ)≤‖a‖+
      Real.sqrt (∫x:S,(ξ x)^2*‖b x‖^2∂ρ):=by
  let u:Lp V 2 ρ:=(hξ.smul (Lp.memLp b)).toLp (fun x=>ξ x•b x)
  have hEq:(∫x:S,‖a x-ξ x•b x‖^2∂ρ)=‖a-u‖^2:=by
    rw [←incrementVolume_Lp_norm_sq (a-u)]
    apply integral_congr_ae
    have hu:MemLp (fun x=>ξ x•b x) 2 ρ := hξ.smul (Lp.memLp b)
    filter_upwards [Lp.coeFn_sub a u,hu.coeFn_toLp] with x hx hy
    change ‖a x-ξ x•b x‖^2=‖(a-u) x‖^2
    rw [hx,Pi.sub_apply,show u x=ξ x•b x from hy]
  rw [hEq,Real.sqrt_sq (norm_nonneg _),←increment_weightedLp_norm ξ hξ b]
  exact norm_sub_le _ _

def incrementSelectedSourceScore (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(Φ:ℝ→ℝ):ℝ:=
  let Q:=P.filtered (show 0<n by omega)
  Real.sqrt (∫q,(T.F.chi i j q*Φ (Q.f i q))^2∂Q.area i)

def incrementSelectedLeadScore (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(Φ:ℝ→ℝ):ℝ:=
  let Q:=P.filtered (show 0<n by omega)
  Real.sqrt (∫q,‖Φ (Q.f i q)•intrinsicTraceGradient (Q.M i) (T.F.chi i j) q‖^2∂Q.area i)

def incrementSelectedPScore (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(Φ:ℝ→ℝ):ℝ:=
  let Q:=P.filtered (show 0<n by omega)
  let p:=actualPoissonH1PN (Q.hM i) (incrementSelectedChargeGraph P (show 0<n by omega) i)
  let ξ:=incrementActualProfileMultiplier T.F i j Φ
  Real.sqrt (∫q:S,(ξ q)^2*‖p q‖^2∂ρ)

def incrementSelectedDerivScore (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(Φ:ℝ→ℝ):ℝ:=
  let Q:=P.filtered (show 0<n by omega)
  let F:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) (incrementSelectedChargeGraph P (show 0<n by omega) i)
  let ξ:=incrementActualProfileMultiplier T.F i j Φ
  Real.sqrt (∫q:S,(‖F q‖*‖gradient (radialExtension ξ) q‖)^2∂ρ)

def incrementSelectedTensorScore (T:ActualSelectedSamplingFrame P hn)(i:ℕ)(j:ℤ)(Φ:ℝ→ℝ):ℝ:=
  let Q:=P.filtered (show 0<n by omega)
  let F:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) (incrementSelectedChargeGraph P (show 0<n by omega) i)
  let ξ:=incrementActualProfileMultiplier T.F i j Φ
  Real.sqrt (∫q:S,(ξ q)^2*‖F q‖^2∂ρ)

/-- Selected true source/receiver fixed-rotation bound in physical
area units. The matched κ_i factor is cancelled exactly, without any
uniform assumption on κ_i. Constants are fixed before the profile list. -/
theorem increment_selected_fixed_physical (T:ActualSelectedSamplingFrame P hn)
    {d g Mass η:ℝ}(hd:0<d)(hg:0<g)(hMass:0<Mass)(hη:0<η)(hηg:6*η≤g)
    (hGrow:∀i j,j∈T.F.I i→∀q∈projectorVariable_spatialS T d i j,q∈unitSphere n→
       ∀l,0<l→l≤g*T.F.r i j→(P.filtered (show 0<n by omega)).area i (ball q l)≤
         ENNReal.ofReal (Mass*(P.σ i/T.F.r i j)*l^n)):
    ∃ C K:ℝ,0<C∧0<K∧∀ {i:ℕ}{j:ℤ}(hj:j∈T.F.I i)
      (Φ:ℝ→ℝ)(hΦ:ContDiff ℝ ∞ Φ)(A:SelectedIncrementGraph T i j Φ)
      {t:ℝ},0<t→t≤η*T.F.r i j→η*T.F.r i j≤1/8→
      ∀ E:ℝ,0≤E→
      (∀ (b:SmoothSphereTests n)(c₀:ℝ),IncrementComponentTest t C b c₀→∀ a z:Fin (n+2),
        let Q:=P.filtered (show 0<n by omega)
        let m:=sphericalSurfaceMeasure (Q.M i)
        let e:V:=coordinateVector z
        let v:V:=coordinateVector a
        let φ:=incrementScalarDivTest b.val v
        let H:=incrementSurfaceWedgeTest (Q.M i) (Q.c i) e (fun _=>v) (gradient b.val)
        |∫x:S,⟪incrementSelectedErr T i j Φ x,H x⟫_ℝ∂m|+
        |∫x:S,φ x*⟪incrementSelectedErr T i j Φ x,e⟫_ℝ∂m|≤E)→
      ∀ (basis:OrthonormalBasis (Fin (n+2)) ℝ V)(u:stabilizerCoordinates basis 0),‖u‖≤t→
      let Q:=P.filtered (show 0<n by omega)
      let Tg:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) A.Bg
      let r:=T.F.r i j
      ‖Tg-incrementTensorFixedLp (stabilizerExp basis 0 u) Tg‖≤
        K*((t/r)*Real.sqrt (Q.σ i)*incrementSelectedSourceScore T i j Φ+
          Real.sqrt (Q.σ i*t/r)*incrementSelectedLeadScore T i j Φ+
          t*incrementSelectedPScore T i j Φ+t*incrementSelectedDerivScore T i j Φ+
          incrementSelectedTensorScore T i j Φ+E):=by
  obtain ⟨C,K,L,hC,hK,hL,hFixed⟩:=increment_actual_fixed_bound n (show 0<n by omega)
  obtain ⟨D,hD,hAux⟩:=increment_source_p_comp_budget n (show 0<n by omega)
  let F:ℝ:=((n+2:ℕ):ℝ)^2
  let A0:=F*(2*D*K*Real.sqrt (1+C)+(n:ℝ)*L)*Real.sqrt (Mass/η)
  let A1:=F*K*Real.sqrt ((1+C)*Mass/W)
  let A2:=F*K*Real.sqrt (1+C)
  let A3:=F*(n:ℝ)*L+2
  let K0:=1+A0+A1+A2+A3+F
  have hK0:0<K0:=by dsimp[K0,A0,A1,A2,A3,F];positivity
  refine ⟨C,K0,hC,hK0,?_⟩
  intro i j hj Φ hΦ A t ht htr hrs E hE hErr basis u hu
  dsimp only
  let Q:=P.filtered (show 0<n by omega)
  let ξ:=incrementActualProfileMultiplier T.F i j Φ
  let Tg:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) A.Bg
  let Tf:=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega) A.Bf
  let pg:=actualPoissonH1PN (Q.hM i) A.Bg
  let pf:=actualPoissonH1PN (Q.hM i) A.Bf
  let qf:=incrementCompensatingProduct (fun x:S=>ξ x) (increment_Lip_value_top A.ξLip) Tf
  let U(x:S):CovariantTensor n:=Tg x-ξ x • Tf x
  let r:=T.F.r i j
  let R:=η*r
  let κ:=Mass*(Q.σ i/r)/Q.κ i
  let Wall:=incrementSelectedWall T d i j
  let m:=sphericalSurfaceMeasure (Q.M i)
  let mP:=m.restrict (Subtype.val ⁻¹' Wall)
  let gscore:=incrementSelectedSourceScore T i j Φ
  let lscore:=incrementSelectedLeadScore T i j Φ
  let pscore:=incrementSelectedPScore T i j Φ
  let dscore:=incrementSelectedDerivScore T i j Φ
  let qscore:=incrementSelectedTensorScore T i j Φ
  let Gcost:=Real.sqrt (κ/R)*‖A.Bg.val.fst‖
  have hgscore:0≤gscore:=Real.sqrt_nonneg _
  have hlscore:0≤lscore:=Real.sqrt_nonneg _
  have hpscore:0≤pscore:=Real.sqrt_nonneg _
  have hdscore:0≤dscore:=Real.sqrt_nonneg _
  have hqscore:0≤qscore:=Real.sqrt_nonneg _
  have hW:0<W:=roundVolume_mass_pos n
  have hr:0<r:=(T.F.scale i j hj).1
  have hR:0<R:=by positivity
  have hκi:0<Q.κ i:=P.hκ i
  have hσ:0<Q.σ i:=Q.hσ i
  have hκ:0≤κ:=by dsimp[κ];positivity
  have hWall:MeasurableSet Wall:=(Q.hM i).1.measurableSet.inter isClosed_cthickening.measurableSet
  have hWallM:Wall⊆Q.M i:=inter_subset_left
  have hGrowth(q:V)(hq:q∈Wall)(s:ℝ)(hs:0<s)(hsR:s≤6*R):
      surfaceMeasure (Q.M i) (ball q s)≤ENNReal.ofReal (κ*s^n):=by
    have hqS:q∈projectorVariable_spatialS T d i j:=hq.2
    have hqM:q∈Q.M i:=hq.1
    have hsr:s≤g*r:=hsR.trans (by
      change 6*(η*r)≤g*r
      nlinarith only [mul_le_mul_of_nonneg_right hηg hr.le])
    have hh:=increment_selected_unweighted_growth P hn i
      (show 0≤Mass*(Q.σ i/r)*s^n by positivity)
      (hGrow i j hj q hqS ((Q.hM i).2.2.1 q hqM) s hs hsr)
    refine hh.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    dsimp[κ];ring
  have hSuppG:=A.Bg_support hd.le
  obtain ⟨hLead,hEr⟩:=A.lead_err_memLp hΦ
  have hSp:=A.lead_support (d:=d)
  have hDE:=A.Jsplit hΦ
  have hErr':∀(b:SmoothSphereTests n)(c₀:ℝ),IncrementComponentTest t C b c₀→∀ a z:Fin (n+2),
      let e:V:=coordinateVector z
      let v:V:=coordinateVector a
      let φ:=incrementScalarDivTest b.val v
      let H:=incrementSurfaceWedgeTest (Q.M i) (Q.c i) e (fun _=>v) (gradient b.val)
      |∫x:S,⟪incrementSelectedErr T i j Φ x,H x⟫_ℝ∂m|+|∫x:S,φ x*⟪incrementSelectedErr T i j Φ x,e⟫_ℝ∂m|≤E:=hErr
  have hFixed0:=hFixed (Q.hM i) (Q.hc i) hWall hWallM hR hrs ht htr hκ hGrowth
      A.fLip A.ξLip A.gLip hSuppG _ _ hLead hEr hDE (hSp.mono fun q hq hOff=>(hq hOff).1)
      E hE hErr' basis u hu
  have hAux0:=hAux (Q.hM i) (Q.hc i) A.Bg hWall hWallM hSuppG hR hrs hκ hGrowth
  have hG0:‖pg‖≤D*Gcost:=hAux0.1.trans_eq (by dsimp[Gcost];ring)
  have hComp:|spherePoissonCompensation A.Bg.val.fst|≤D*Gcost:=hAux0.2.trans_eq (by dsimp[Gcost];ring)
  have hPf:pf=actualPoissonH1PN (Q.hM i) (incrementSelectedChargeGraph P (show 0<n by omega) i):=by dsimp[pf];rw [A.Bf_eq]
  have hTf:Tf=actualPoissonH1TN (Q.hM i) (Q.hc i) (show 0<n by omega)
      (incrementSelectedChargeGraph P (show 0<n by omega) i):=by dsimp[Tf];rw [A.Bf_eq]
  have hP0:Real.sqrt (∫x:S,‖pg x-ξ x•pf x‖^2∂ρ)≤D*Gcost+pscore:=by
    refine (increment_weightedLp_difference (fun x:S=>ξ x) (increment_Lip_value_top A.ξLip) pg pf).trans ?_
    have hpEq:Real.sqrt (∫x:S,(ξ x)^2*‖pf x‖^2∂ρ)=pscore:=by unfold pscore incrementSelectedPScore;rw [hPf]
    rw [hpEq]
    exact add_le_add hG0 le_rfl
  have hD0:Real.sqrt (∫x:S,(‖Tf x‖*‖gradient (radialExtension ξ) x‖)^2∂ρ)=dscore:=by
    unfold dscore incrementSelectedDerivScore
    rw [hTf]
  have hQ0:‖qf‖=qscore:=by
    unfold qf incrementCompensatingProduct
    rw [increment_weightedLp_norm (fun x:S=>ξ x) (increment_Lip_value_top A.ξLip) Tf]
    unfold qscore incrementSelectedTensorScore
    rw [hTf]
  have hTrace:Real.sqrt (∫x:S,(actualTensorTraceCLM n (U x))^2∂ρ)≤D*Gcost:=by
    have hZero:∀ᵐ x:S∂ρ,actualTensorTraceCLM n (Tf x)=0:=by
      rw [hTf]
      exact increment_selected_H1_trace_zero (P:=P) (hn:=hn) i
    have hGeom:=actualPoissonH1TN_geometry (Q.hM i) (Q.hc i) (show 0<n by omega) A.Bg
    have he:(∫x:S,(actualTensorTraceCLM n (U x))^2∂ρ)=spherePoissonCompensation A.Bg.val.fst^2:=by
      calc
        _=∫_:S,spherePoissonCompensation A.Bg.val.fst^2∂ρ:=by
          apply integral_congr_ae
          filter_upwards [hZero,hGeom] with x hx hy
          change (actualTensorTraceCLM n (Tg x-ξ x • Tf x))^2=_
          rw [map_sub,map_smul,hx,smul_zero,sub_zero,hy.2.2]
        _=_:=by simp
    rw [he,Real.sqrt_sq_eq_abs]
    exact hComp
  have hSrc:Gcost=Real.sqrt (Mass/η)*Real.sqrt (Q.σ i)/r*gscore:=by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    have hGscore:gscore^2=(∫q,(T.F.chi i j q*Φ (Q.f i q))^2∂Q.area i):=
      Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))
    have hs:=A.source_norm_sq
    change ‖A.Bg.val.fst‖^2=Q.κ i*(∫q,(T.F.chi i j q*Φ (Q.f i q))^2∂Q.area i) at hs
    rw [←hGscore] at hs
    unfold Gcost
    rw [mul_pow,Real.sq_sqrt (div_nonneg hκ hR.le),hs,mul_pow,div_pow,mul_pow,
      Real.sq_sqrt (by positivity:0≤Mass/η),Real.sq_sqrt hσ.le]
    dsimp[κ,R]
    field_simp [hκi.ne',hr.ne',hη.ne'] <;> ring
  have hLeadEq:Real.sqrt ((1+C)*κ*t)*Real.sqrt (∫x:S,‖incrementSelectedLead T i j Φ x‖^2∂mP)=
      Real.sqrt ((1+C)*Mass/W)*Real.sqrt (Q.σ i*t/r)*lscore:=by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    have he:=A.lead_norm_sq hΦ d
    change (∫q:S,‖incrementSelectedLead T i j Φ q‖^2∂mP)=W⁻¹*(Q.κ i*(∫q,‖Φ (Q.f i q)•intrinsicTraceGradient (Q.M i) (T.F.chi i j) q‖^2∂Q.area i)) at he
    have hLscore:lscore^2=(∫q,‖Φ (Q.f i q)•intrinsicTraceGradient (Q.M i) (T.F.chi i j) q‖^2∂Q.area i):=
      Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))
    rw [←hLscore] at he
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (integral_nonneg fun _=>sq_nonneg _),he,
      mul_pow,mul_pow,Real.sq_sqrt (by positivity:0≤(1+C)*Mass/W),Real.sq_sqrt (by positivity:0≤Q.σ i*t/r)]
    dsimp[κ]
    field_simp [hκi.ne',hr.ne',(roundVolume_mass_pos n).ne'] <;> ring
  have hSum:Real.sqrt (∫x:S,‖pg x-ξ x•pf x‖^2∂ρ)+
      Real.sqrt (∫x:S,(‖Tf x‖*‖gradient (radialExtension ξ) x‖)^2∂ρ)+
      Real.sqrt (∫x:S,(actualTensorTraceCLM n (U x))^2∂ρ)≤2*D*Gcost+pscore+dscore:=by
    rw [hD0]
    linarith only [hP0,hTrace]
  change ‖Tg-incrementTensorFixedLp (stabilizerExp basis 0 u) Tg‖≤F*(
      K*(Real.sqrt (1+C)*t*(
        Real.sqrt (∫x:S,‖pg x-ξ x•pf x‖^2∂ρ)+
        Real.sqrt (∫x:S,(‖Tf x‖*‖gradient (radialExtension ξ) x‖)^2∂ρ)+
        Real.sqrt (∫x:S,(actualTensorTraceCLM n (U x))^2∂ρ))+
        Real.sqrt ((1+C)*κ*t)*Real.sqrt (∫x:S,‖incrementSelectedLead T i j Φ x‖^2∂mP))+E+
        (n:ℝ)*L*t*(Gcost+‖qf‖))+2*‖qf‖ at hFixed0
  rw [hLeadEq,hQ0] at hFixed0
  have hN:=hFixed0.trans (by
    gcongr : _≤F*(K*(Real.sqrt (1+C)*t*(2*D*Gcost+pscore+dscore)+
      Real.sqrt ((1+C)*Mass/W)*Real.sqrt (Q.σ i*t/r)*lscore)+E+
      (n:ℝ)*L*t*(Gcost+qscore))+2*qscore)
  rw [hSrc] at hN
  have ht1:t≤1:=(htr.trans hrs).trans (by norm_num)
  have hqN:(n:ℝ)*L*t*qscore≤(n:ℝ)*L*qscore:=by
    have h:=mul_le_mul_of_nonneg_left ht1 (show 0≤(n:ℝ)*L by positivity)
    simpa only [mul_one] using mul_le_mul_of_nonneg_right h hqscore
  have hEq:F*(K*(Real.sqrt (1+C)*t*(2*D*(Real.sqrt (Mass/η)*Real.sqrt (Q.σ i)/r*gscore)+pscore+dscore)+
      Real.sqrt ((1+C)*Mass/W)*Real.sqrt (Q.σ i*t/r)*lscore)+E+
      (n:ℝ)*L*t*(Real.sqrt (Mass/η)*Real.sqrt (Q.σ i)/r*gscore+qscore))+2*qscore=
      A0*((t/r)*Real.sqrt (Q.σ i)*gscore)+A1*(Real.sqrt (Q.σ i*t/r)*lscore)+
      A2*(t*pscore)+A2*(t*dscore)+F*((n:ℝ)*L*t*qscore)+2*qscore+F*E:=by
    dsimp[A0,A1,A2];ring
  rw [hEq] at hN
  have hb0:A0≤K0:=by
    dsimp[K0]
    have h:0≤A1+A2+A3+F:=by dsimp[A1,A2,A3,F];positivity
    linarith only [h]
  have hb1:A1≤K0:=by
    dsimp[K0]
    have h:0≤A0+A2+A3+F:=by dsimp[A0,A2,A3,F];positivity
    linarith only [h]
  have hb2:A2≤K0:=by
    dsimp[K0]
    have h:0≤A0+A1+A3+F:=by dsimp[A0,A1,A3,F];positivity
    linarith only [h]
  have hb3:A3≤K0:=by
    dsimp[K0]
    have h:0≤A0+A1+A2+F:=by dsimp[A0,A1,A2,F];positivity
    linarith only [h]
  have hbF:F≤K0:=by
    dsimp[K0]
    have h:0≤A0+A1+A2+A3:=by dsimp[A0,A1,A2,A3,F];positivity
    linarith only [h]
  have hqB:F*((n:ℝ)*L*t*qscore)+2*qscore≤A3*qscore:=by
    refine (add_le_add (mul_le_mul_of_nonneg_left hqN (by positivity)) le_rfl).trans_eq ?_
    dsimp[A3];ring
  refine hN.trans ?_
  have h0:=mul_le_mul_of_nonneg_right hb0 (show 0≤(t/r)*Real.sqrt (Q.σ i)*gscore by positivity)
  have h1:=mul_le_mul_of_nonneg_right hb1 (show 0≤Real.sqrt (Q.σ i*t/r)*lscore by positivity)
  have h2:=mul_le_mul_of_nonneg_right hb2 (show 0≤t*pscore by positivity)
  have h3:=mul_le_mul_of_nonneg_right hb2 (show 0≤t*dscore by positivity)
  have h4:=hqB.trans (mul_le_mul_of_nonneg_right hb3 hqscore)
  have h5:=mul_le_mul_of_nonneg_right hbF hE
  change _≤K0*((t/r)*Real.sqrt (Q.σ i)*gscore+Real.sqrt (Q.σ i*t/r)*lscore+t*pscore+t*dscore+qscore+E)
  nlinarith only [h0,h1,h2,h3,h4,h5]

end YauGap.Rotation
