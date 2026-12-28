module
public import YauGap.Hodge.ActualProductTestTraceBudgetFixed

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
  YauGap.Resolvent YauGap.Normal YauGap.Frequency YauGap.Normalization YauGap.Intrinsic YauGap.Spectral
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem actualProduct_eventual_uniform_bound (f:ℕ→ℝ){B:ℝ}(h:∀ᶠ i in atTop,f i≤B):
    ∃C:ℝ,0≤C∧∀i,f i≤C:=by
  obtain ⟨m,hm⟩:=eventually_atTop.mp h
  let C:=max (max B 0) (∑i∈range m,|f i|)
  refine ⟨C,(le_max_right B 0).trans (le_max_left _ _),?_⟩
  intro i
  by_cases hi : m ≤ i
  · exact (hm i hi).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (le_abs_self _).trans ((single_le_sum (fun k _=>abs_nonneg (f k)) (mem_range.mpr (lt_of_not_ge hi))).trans (le_max_right _ _))

/-- The j-band norm over the original f band is controlled by the
actual f-band norm and the genuine adjacent-filter H1 mismatch. -/
theorem actualProduct_selected_j_band {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:0<n):
    let Q:=P.filtered hn
    ∃ W:ℝ,0≤W∧∀i,
      (∫x in {x|Q.f i x∈Icc (1/4:ℝ) 4},‖surfaceGradient (Q.M i) (Q.a i) x‖^2∂Q.area i)≤W:=by
  let Q:=P.filtered hn
  obtain ⟨G,hG,hBd⟩:=selectedF_intrinsic_bands P hn
  have hDiff:=(actualProduct_selected_difference P hn).2
  obtain ⟨D,hD,hDb⟩:=actualProduct_eventual_uniform_bound _
    ((hDiff.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).mono (fun _ h=>h.le))
  refine ⟨2*(G+D),by positivity,?_⟩
  intro i
  let S:Set V:={x|Q.f i x∈Icc (1/4:ℝ) 4}
  let μ:=Q.area i
  let F:=surfaceGradient (Q.M i) (Q.f i)
  let J:=surfaceGradient (Q.M i) (Q.a i)
  have hF:MemLp F 2 μ:=(memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))).smul_measure ENNReal.ofReal_ne_top
  have hJ:MemLp J 2 μ:=(memLp_surfaceGradient (Q.hM i) ((Q.ha i).of_le (by simp))).smul_measure ENNReal.ofReal_ne_top
  have hE:MemLp (J-F) 2 μ:=hJ.sub hF
  have hEI:Integrable (fun x=>‖J x-F x‖^2) μ:=hE.norm.integrable_sq
  have hI:Integrable (fun x=>‖F x‖^2+‖J x-F x‖^2) μ:=hF.norm.integrable_sq.add hE.norm.integrable_sq
  have hB:(∫x in S,‖J x‖^2∂μ)≤2*((∫x in S,‖F x‖^2∂μ)+(∫x in S,‖J x-F x‖^2∂μ)):=by
    refine (integral_mono_ae hJ.norm.integrable_sq.restrict (hI.restrict.const_mul (2:ℝ)) ?_).trans_eq ?_
    · filter_upwards with x
      have hh:‖J x‖≤‖F x‖+‖J x-F x‖:=by
        simpa only[add_comm (F x) _,sub_add_cancel] using norm_add_le (F x) (J x-F x)
      exact (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans
        (by nlinarith only[sq_nonneg (‖F x‖-‖J x-F x‖)])
    · rw[integral_const_mul,integral_add hF.norm.integrable_sq.restrict hEI.restrict]
  have hEbd:(∫x in S,‖J x-F x‖^2∂μ)≤D:=
    (integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun _=>sq_nonneg _) hE.norm.integrable_sq).trans (hDb i)
  exact hB.trans (mul_le_mul_of_nonneg_left (add_le_add (hBd i).2 hEbd) (by norm_num))

/-- The actual selected literal alpha trace and scalar residual
gradient norms follow from the verified profile compact derivative
energy and the already constructed cutoffs. -/
theorem actualProduct_selected_trace_budgets {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:0<n)
    (ι:ℕ→Type*)[∀i,Fintype (ι i)]
    (a χ:∀i,ι i→V→ℝ)(d:∀i,ι i→V→V)
    (A:∀i k,ActualProductTraceData (M (P.k i)) (a i k) (d i k))
    (haDiff:∀i k,∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension (a i k)) x)
    (K:∀i,ι i→ℝ≥0)(hχ:∀i k,LipschitzOnWith (K i k) (χ i k) (unitSphere n))
    (φ:∀i,ι i→ℝ→ℝ)(hφ:∀i k,ContDiff ℝ ∞ (φ i k))
    {C L W₀:ℝ}(hC:0≤C)(hL:0≤L)(hW₀:0≤W₀)(N:ℕ)
    (hRange:∀i k x,0≤χ i k x∧χ i k x≤1)
    (hOverlap:∀i,∀x∈M (P.k i),((univ:Finset (ι i)).filter (fun k=>χ i k x≠0)).card≤N)
    (hBand:∀i,∀x∈M (P.k i),∀k,χ i k x≠0→(P.filtered hn).f i x∈Icc (1/4:ℝ) 4)
    (haSize:∀i,∀x∈M (P.k i),∀k,χ i k x≠0→|a i k x|≤C)
    (hp:∀i k u,|deriv (φ i k) u|≤L)
    (hq:∀i k u,|deriv (deriv (φ i k)) u|≤L)
    (hCutGrad:∀ᶠ i in atTop,∑k,∫x,‖intrinsicTraceGradient (M (P.k i)) (χ i k) x‖^2∂(P.filtered hn).area i≤W₀)
    (hPotGrad:∀ᶠ i in atTop,∑k,∫x,‖d i k x‖^2∂(P.filtered hn).area i≤W₀):
    let Q:=P.filtered hn
    ∃B:ℝ,0≤B∧∀i,
      P.κ i*(∫x,‖actualProductTrace (Q.M i) (a i)
        (fun k y=>χ i k y*deriv (φ i k) ((Q.A i).value y)) x‖^2∂surfaceMeasure (Q.M i))≤B∧
      P.κ i*(∫x,‖actualProductTrace (Q.M i) (a i) (fun k y=>χ i k y*deriv (φ i k) (Q.f i y)) x+
        actualProductTraceOther (a i) (d i) (fun k y=>χ i k y*deriv (φ i k) (Q.f i y)) x‖^2∂surfaceMeasure (Q.M i))≤B:=by
  let Q:=P.filtered hn
  obtain ⟨G,hG,hGF⟩:=selectedF_intrinsic_bands P hn
  obtain ⟨J,hJ,hJB⟩:=actualProduct_selected_j_band P hn
  obtain ⟨B,hB,hBB⟩:=actualProduct_eventual_uniform_bound _ hCutGrad
  obtain ⟨D,hD,hDB⟩:=actualProduct_eventual_uniform_bound _ hPotGrad
  let R:=2*(C*L)^2*((N:ℝ)*B+(N:ℝ)^2*J)
  let S:=2*(2*(C*L)^2*((N:ℝ)*B+(N:ℝ)^2*G)+L^2*(N:ℝ)*D)
  refine ⟨max R S,by dsimp[R,S];positivity,?_⟩
  intro i
  have h:=actualProduct_profile_trace_budgets (Q.hM i) (Q.hc i) (Q.hf i) (Q.ha i) (Q.A i) (a i) (χ i) (d i) (A i)
    (haDiff i) (K i) (hχ i) (φ i) (hφ i) (κ:=P.κ i) hC hL N (hRange i) (hOverlap i) (hBand i) (haSize i) (hp i) (hq i)
  have h₁:=h.1.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left (hBB i) (Nat.cast_nonneg N)) (mul_le_mul_of_nonneg_left (hJB i) (sq_nonneg (N:ℝ))))
    (by positivity : 0≤2*(C*L)^2))
  have h₂:=h.2.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hBB i) (Nat.cast_nonneg N))
      (mul_le_mul_of_nonneg_left (hGF i).2 (sq_nonneg (N:ℝ)))) (by positivity : 0≤2*(C*L)^2))
    (mul_le_mul_of_nonneg_left (hDB i) (by positivity : 0≤L^2*(N:ℝ)))) (by norm_num : 0≤(2:ℝ)))
  rw[integral_smul_measure,ENNReal.toReal_ofReal (P.hκ i).le,smul_eq_mul] at h₁ h₂
  exact ⟨h₁.trans (le_max_left _ _),h₂.trans (le_max_right _ _)⟩

end YauGap.Hodge
