module

public import YauGap.Hodge.ChargeNormalPair
public import YauGap.Hodge.AdjacentPair
public import YauGap.Hodge.PoissonPairing

@[expose] public noncomputable section

open scoped ContDiff InnerProductSpace MeasureTheory Topology
open Filter Function MeasureTheory Set
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Resolvent YauGap.Normal YauGap.Spectral

namespace YauGap.Hodge

variable {n : ℕ} {M : Set (LocalAmbient n)}

/-- This budget is expressed in actual scaled surface and bulk units. -/
def physicalHodgeBudget (hM : Hypersurface M) (κ σ : ℝ) {V : LocalAmbient n→LocalAmbient n}
    (hV : ContDiff ℝ ∞ V) : ℝ :=
  3*κ*‖surfaceTangentFieldL2 hM V hV‖^2+
    ((n:ℝ)/4+n)*σ*‖oneFormValueL2 n (oneFormJetL2 V hV)‖^2+
    ((n:ℝ)+4)*σ*(∫ q,exteriorEnergy V q ∂sphereVolume n)

/-- The physical Hodge estimate for a genuine smooth adjacent pair and
an actual smooth one-form. Every error term is a true scaled B defect or
the true centered Poisson scalar volume norm. -/
theorem physical_hodge_pair_error_bound (hM : Hypersurface M) (hn : 0<n)
    {κ σ : ℝ} (hκ : 0<κ) (hσ : 0<σ) (k j : testSpace hM)
    (hPair : IsNormalPair hM (embed hM k).val ((κ/σ) • (embed hM j).val))
    {V : LocalAmbient n→LocalAmbient n} (hV : ContDiff ℝ ∞ V) :
    let H := physicalHodgeBudget hM κ σ hV
    let Z := Real.sqrt (σ*(∫ q,exteriorEnergy V q ∂sphereVolume n))
    let W := (κ/Real.sqrt σ)*‖sphereValueL2 n (spherePoissonJet hM (embed hM j).val).val‖
    |κ*⟪j.val.snd,surfaceTangentFieldL2 hM V hV⟫_ℝ-
      ((n:ℝ)/2)*κ*⟪sphereGradientVolume n (spherePoissonJet hM (embed hM j).val),
        oneFormValueL2 n (oneFormJetL2 V hV)⟫_ℝ| ≤
      Real.sqrt ((κ*B hM j j)*H)+Real.sqrt ((κ*B hM k k)*H)+
      2*Real.sqrt ((κ*B hM k j)*H)+
      (Real.sqrt (2*κ*B hM k j)+(n:ℝ)*Real.sqrt (n+2)*W)*Z := by
  let s := σ/κ
  have hs : 0<s := div_pos hσ hκ
  have hPair' : IsNormalPair hM (embed hM k).val (s⁻¹ • (embed hM j).val) := by
    rw [show s⁻¹=κ/σ by dsimp [s]; field_simp]
    exact hPair
  obtain ⟨p,z,T,η,_,hDec,hNorm,hOrth,hTr,hT,A,hA,hz,hη,hP,hG⟩ :=
    exists_hodge_decomposition_all_limits hM hn hV
  let α := surfaceTangentFieldL2 hM V hV
  let ζ := oneFormValueL2 n (oneFormJetL2 V hV)
  let V' i q := V q-gradient (A i).val q
  let Q := inClosure hM k+inClosure hM j
  let U := graphFullP hM hn hs T
  let D := graphFullR hM hn hs T
  have hQ : Q.val.fst∈centered hM := by
    change k.val.fst+j.val.fst∈centered hM
    exact (centered hM).add_mem k.property.2 j.property.2
  have hSplit := adjacent_normal_graph_split hM hn hs k j hPair'
  have hUD : 0≤graphThreshold M U.val D.val := (graphFullR_centered_cross hM hn hs T).2.2
  have hDD : 0≤graphThreshold M D.val D.val := (graphFullR_centered_cross hM hn hs T).2.1
  have hkj : 0≤B hM k j := by
    have hh := (graphFullR_centered_cross hM hn hs Q).2.2
    change 0≤graphThreshold M (graphFullP hM hn hs Q).val (graphFullR hM hn hs Q).val at hh
    rw [hSplit.1,hSplit.2] at hh
    exact hh
  have hm := mismatch_coexact_bound_of_graph_approx hM hn hs p T A hP hG V' hA hz hη
  have hbudget := graph_mismatch_scaled_budget hM hn hκ hσ p T hTr α η hT z hm
  let H := physicalHodgeBudget hM κ σ hV
  let Z := Real.sqrt (σ*(∫ q,exteriorEnergy V q ∂sphereVolume n))
  let W := (κ/Real.sqrt σ)*‖sphereValueL2 n (spherePoissonJet hM (embed hM j).val).val‖
  have hPnorm := hodge_gradient_energy_le hV hDec hOrth
  have hJ : κ*(graphThreshold M U.val D.val+graphThreshold M D.val D.val)≤H := by
    refine hbudget.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hPnorm
      (show 0≤((n:ℝ)/4+n)*σ by positivity)
    have h2 := mul_le_mul_of_nonneg_left hNorm (show 0≤((n:ℝ)+4)*σ by positivity)
    dsimp [H,physicalHodgeBudget,α]
    nlinarith only [h1,h2]
  have hDκ : κ*graphThreshold M D.val D.val≤H := by
    have hh := mul_nonneg hκ.le hUD
    nlinarith only [hJ,hh]
  have hUκ : κ*graphThreshold M U.val D.val≤H := by
    have hh := mul_nonneg hκ.le hDD
    nlinarith only [hJ,hh]
  have hR := graph_residual_scaled_bound hM hn hκ hσ Q T hQ
  change |κ*graphThreshold M (graphFullR hM hn hs Q).val T.val|≤_ at hR
  rw [hSplit.1,hSplit.2] at hR
  change |κ*graphThreshold M j.val T.val|≤
    Real.sqrt ((κ*B hM j j)*(κ*graphThreshold M D.val D.val))+
    Real.sqrt ((κ*B hM k k)*(κ*graphThreshold M D.val D.val))+
    2*Real.sqrt ((κ*B hM k j)*(κ*graphThreshold M U.val D.val)) at hR
  have hR' : |κ*graphThreshold M j.val T.val|≤
      Real.sqrt ((κ*B hM j j)*H)+Real.sqrt ((κ*B hM k k)*H)+2*Real.sqrt ((κ*B hM k j)*H) := by
    refine hR.trans ?_
    gcongr
    · exact mul_nonneg hκ.le (B_nonneg hM hn j)
    · exact mul_nonneg hκ.le (B_nonneg hM hn k)
  have hC := adjacent_normal_coexact_bound hM hn hs k j hPair' V' hA hz hη
  have hCκ := mul_le_mul_of_nonneg_left hC hκ.le
  have hscale : κ*Real.sqrt (2*s*B hM k j)=Real.sqrt (2*κ*B hM k j)*Real.sqrt σ := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt hσ.le]
    dsimp [s]
    field_simp
  have hscale' : κ*‖sphereValueL2 n (spherePoissonJet hM (embed hM j).val).val‖=W*Real.sqrt σ := by
    dsimp [W]
    field_simp [(Real.sqrt_pos.mpr hσ).ne']
  have hC' : κ*|⟪j.val.snd,η⟫_ℝ|≤
      (Real.sqrt (2*κ*B hM k j)+(n:ℝ)*Real.sqrt (n+2)*W)*(Real.sqrt σ*‖z‖) := by
    refine hCκ.trans_eq ?_
    nlinarith only [congrArg (fun b:ℝ=>b*‖z‖) hscale,
      congrArg (fun b:ℝ=>(n:ℝ)*Real.sqrt (n+2)*b*‖z‖) hscale']
  have hZ : Real.sqrt σ*‖z‖≤Z := by
    have hNonneg := (sq_nonneg ‖z‖).trans hNorm
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt hσ.le,Real.sq_sqrt (mul_nonneg hσ.le hNonneg)]
    exact mul_le_mul_of_nonneg_left hNorm hσ.le
  have hC'' := hC'.trans (mul_le_mul_of_nonneg_left hZ (by positivity : 0≤
    Real.sqrt (2*κ*B hM k j)+(n:ℝ)*Real.sqrt (n+2)*W))
  have hp := poissonPairing_of_hodge hM (embed hM j).val hV hDec hOrth
  have hPval : ⟪j.val.fst,T.val.fst⟫_ℝ =
      ⟪sphereGradientVolume n (spherePoissonJet hM (embed hM j).val),ζ⟫_ℝ := by
    rw [hTr]; exact hp
  have hEq : κ*⟪j.val.snd,α⟫_ℝ-((n:ℝ)/2)*κ*
      ⟪sphereGradientVolume n (spherePoissonJet hM (embed hM j).val),ζ⟫_ℝ =
      κ*graphThreshold M j.val T.val+κ*⟪j.val.snd,η⟫_ℝ := by
    have hT' : T.val.snd+η=α := hT
    rw [← hPval,← hT',inner_add_right,graphThreshold]
    ring
  change |κ*⟪j.val.snd,α⟫_ℝ-((n:ℝ)/2)*κ*
      ⟪sphereGradientVolume n (spherePoissonJet hM (embed hM j).val),ζ⟫_ℝ|≤_
  rw [hEq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos hκ] at hR'
  rw [abs_mul,abs_of_pos hκ,abs_mul,abs_of_pos hκ]
  change κ*|graphThreshold M j.val T.val|+κ*|⟪j.val.snd,η⟫_ℝ|≤
    Real.sqrt ((κ*B hM j j)*H)+Real.sqrt ((κ*B hM k k)*H)+
      2*Real.sqrt ((κ*B hM k j)*H)+(Real.sqrt (2*κ*B hM k j)+(n:ℝ)*Real.sqrt (n+2)*W)*Z
  linarith only [hR',hC'']

end YauGap.Hodge
