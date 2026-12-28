module
public import YauGap.Rotation.IncrementLowerOrderH1Scale
public import YauGap.Rotation.IncrementVolumeFirstOrderBudget
public import YauGap.Rotation.IncrementWeightedCauchy

@[expose] public noncomputable section
open Set Filter Metric MeasureTheory MeasureTheory.Measure YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Limit YauGap.Resolvent
open scoped Topology ContDiff InnerProductSpace ENNReal
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n
local notation "T" => CovariantTensor n
local notation "ρ" => sphericalProbability V
local notation "W" => Measure.real (roundVolume n) univ
set_option maxHeartbeats 2000000

theorem incrementColumn_pair_memLp (Q:Lp T 2 ρ)(e v:V):
    MemLp (fun x:S=>⟪actualTensorColumnCLM e (Q x),v⟫_ℝ) 2 ρ:=by
  have h:MemLp (fun x:S=>actualTensorColumnCLM e (Q x)) 2 ρ:=
    (actualTensorColumnCLM e).comp_memLp' (Lp.memLp Q)
  have h':= (innerSL ℝ v).comp_memLp' h
  simpa only [Function.comp_def,innerSL_apply_apply,real_inner_comm v] using h'

theorem incrementColumn_pair_bound (Q:Lp T 2 ρ)(e v:V)(he:‖e‖≤1)(hv:‖v‖≤1)
    {b:S→ℝ}(hb:MemLp b 2 ρ):
    |∫x:S,b x*⟪actualTensorColumnCLM e (Q x),v⟫_ℝ∂ρ|≤
      ‖Q‖*Real.sqrt (∫x:S,(b x)^2∂ρ):=by
  have h:=increment_majorized_pair (h:=fun x:S=>b x*⟪actualTensorColumnCLM e (Q x),v⟫_ℝ)
    (Lp.memLp Q).norm hb (C:=1) (by norm_num) (ae_of_all _ fun x=>by
      rw [abs_mul,one_mul,abs_norm]
      have he':‖actualTensorColumnCLM e (Q x)‖≤‖Q x‖:=((actualTensorColumnCLM e).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) ((incrementTensorColumn_opNorm_le e).trans he))
      have hv':|⟪actualTensorColumnCLM e (Q x),v⟫_ℝ|≤‖Q x‖:=(abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hv).trans he')
      exact (mul_le_mul_of_nonneg_left hv' (abs_nonneg _)).trans_eq (mul_comm _ _))
  rw [incrementVolume_Lp_norm_sq Q,Real.sqrt_sq (norm_nonneg _),one_mul] at h
  exact h

theorem incrementColumn_pair_sub (A B:Lp T 2 ρ)(e v:V){b:S→ℝ}(hb:MemLp b 2 ρ):
    (∫x:S,b x*⟪actualTensorColumnCLM e ((A-B) x),v⟫_ℝ∂ρ)=
      (∫x:S,b x*⟪actualTensorColumnCLM e (A x),v⟫_ℝ∂ρ)-
      (∫x:S,b x*⟪actualTensorColumnCLM e (B x),v⟫_ℝ∂ρ):=by
  have ha:Integrable (fun x:S=>b x*⟪actualTensorColumnCLM e (A x),v⟫_ℝ) ρ:=
    hb.integrable_mul (incrementColumn_pair_memLp A e v)
  have hB:Integrable (fun x:S=>b x*⟪actualTensorColumnCLM e (B x),v⟫_ℝ) ρ:=
    hb.integrable_mul (incrementColumn_pair_memLp B e v)
  rw [←integral_sub ha hB]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub A B] with x hx
  rw [hx,Pi.sub_apply,map_sub,inner_sub_left]
  ring

/-- The literal low order component tests, including the inverse-test
mean, on the actual canonically compensated tensor. The second tensor
is arbitrary L², hence may be the true pointwise multiplier of T_f. -/
theorem increment_low_compensated_test (hn:0<n){C:ℝ}(hC:0≤C):
    ∃ D:ℝ,0<D∧∀(M:Set V)(hM:Hypersurface M)(c:Separation.Round n→Bool)
      (hc:Separation.GlobalSides (Separation.wall M) c)(A:graphClosure hM)
      (P:Set V),MeasurableSet P→P⊆M→(∀ᵐ q∂surfaceMeasure M,q∉P→A.val.fst q=0)→
      ∀ r κ : ℝ, 0 < r → r ≤ 1/8 → 0 ≤ κ →
      (∀q∈P,∀s,0<s→s≤6*r→surfaceMeasure M (ball q s)≤ENNReal.ofReal (κ*s^n))→
      ∀(Q:Lp T 2 ρ)(i j:Fin (n+2)){t:ℝ}(b:SmoothSphereTests n)(d:ℝ),0≤t→
      IncrementComponentTest t C b d→
      let U:=actualPoissonH1TN hM hc hn A-Q
      let e:V:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ) i
      let v:V:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ) j
      |∫x:S,b.val x*⟪actualTensorColumnCLM e (U x),v⟫_ℝ∂ρ| +
      |∫x:S,d*⟪actualTensorColumnCLM e (U x),v⟫_ℝ∂ρ|≤
      D*t*(Real.sqrt (κ/r)*‖A.val.fst‖+‖Q‖):=by
  obtain ⟨K,hK,hScale⟩:=incrementRankTest_H1_scale n hn
  let J:=W⁻¹*K*(Real.sqrt (2*C)+Real.sqrt W*C)
  let L:=Real.sqrt (W⁻¹*C)+C
  let D:=1+J+L
  have hW:0<W:=roundVolume_mass_pos n
  have hJ:0≤J:=by dsimp [J];positivity
  have hL:0≤L:=by dsimp [L];positivity
  refine ⟨D,by dsimp[D];linarith,?_⟩
  intro M hM c hc A P hP hPM hSupp r κ hr hrS hκ hGrow Q i j t b d ht hb
  dsimp only
  let U:=actualPoissonH1TN hM hc hn A-Q
  let e:V:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ) i
  let v:V:=(EuclideanSpace.basisFun (Fin (n+2)) ℝ) j
  let Tg:=actualPoissonH1TN hM hc hn A
  have he:‖e‖≤1:=((EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one i).le
  have hv:‖v‖≤1:=((EuclideanSpace.basisFun (Fin (n+2)) ℝ).orthonormal.norm_eq_one j).le
  have hbsm:ContDiff ℝ ∞ b.val:=b.property
  obtain ⟨hbm,hbs⟩:=incrementVolume_normalized_test hbsm.continuous ht hC hb.value
  have hdm:MemLp (fun _:S=>d) 2 ρ:=memLp_const _
  have hDS:Real.sqrt (∫_:S,d^2∂ρ)≤C*t:=by
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul,Real.sqrt_sq_eq_abs]
    exact hb.mean_bound
  have hg:=hScale M hM c hc A P hP hPM hSupp r κ hr hrS hκ hGrow i j b.val hbsm
  have hd:=hScale M hM c hc A P hP hPM hSupp r κ hr hrS hκ hGrow i j (fun _=>d) contDiff_const
  have hQ:=incrementColumn_pair_bound Q e v he hv hbm
  have hQd:=incrementColumn_pair_bound Q e v he hv hdm
  have hsb:Real.sqrt ((∫q,b.val q^2∂sphereVolume n)+(∫q,‖roundGradient b.val q‖^2∂sphereVolume n))≤Real.sqrt (2*C)*t:=by
    refine (Real.sqrt_le_sqrt ((add_le_add hb.value hb.grad).trans_eq (show C*t^2+C*t^2=(2*C)*t^2 by ring))).trans_eq ?_
    rw [Real.sqrt_mul (by positivity : 0≤2*C),Real.sqrt_sq ht]
  have hsd:Real.sqrt ((∫_:V,d^2∂sphereVolume n)+(∫q,‖roundGradient (fun _:V=>d) q‖^2∂sphereVolume n))≤Real.sqrt W*C*t:=by
    have hG:(fun q:V=>‖roundGradient (fun _:V=>d) q‖^2)=fun _=>0:=by funext q;simp [roundGradient,gradient_const,roundProjection]
    rw [hG,integral_zero,add_zero,integral_const,smul_eq_mul]
    have hW':(sphereVolume n).real univ=W:=by simp only [Measure.real,roundVolume_univ]
    rw [hW',Real.sqrt_mul hW.le,Real.sqrt_sq_eq_abs]
    exact (mul_le_mul_of_nonneg_left hb.mean_bound (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hgb:|∫x:S,b.val x*⟪actualTensorColumnCLM e (Tg x),v⟫_ℝ∂ρ|≤
      W⁻¹*K*Real.sqrt (κ/r)*‖A.val.fst‖*(Real.sqrt (2*C)*t):=by
    rw [←Real.norm_eq_abs]
    exact hg.trans (mul_le_mul_of_nonneg_left hsb (by positivity))
  have hgd:|∫x:S,d*⟪actualTensorColumnCLM e (Tg x),v⟫_ℝ∂ρ|≤
      W⁻¹*K*Real.sqrt (κ/r)*‖A.val.fst‖*(Real.sqrt W*C*t):=by
    rw [←Real.norm_eq_abs]
    exact hd.trans (mul_le_mul_of_nonneg_left hsd (by positivity))
  change |∫x:S,b.val x*⟪actualTensorColumnCLM e ((Tg-Q) x),v⟫_ℝ∂ρ| +
      |∫x:S,d*⟪actualTensorColumnCLM e ((Tg-Q) x),v⟫_ℝ∂ρ|≤_
  rw [incrementColumn_pair_sub Tg Q e v hbm,incrementColumn_pair_sub Tg Q e v hdm]
  calc
    _≤(|∫x:S,b.val x*⟪actualTensorColumnCLM e (Tg x),v⟫_ℝ∂ρ| +
        |∫x:S,b.val x*⟪actualTensorColumnCLM e (Q x),v⟫_ℝ∂ρ|)+
       (|∫x:S,d*⟪actualTensorColumnCLM e (Tg x),v⟫_ℝ∂ρ| +
        |∫x:S,d*⟪actualTensorColumnCLM e (Q x),v⟫_ℝ∂ρ|):=add_le_add (abs_sub _ _) (abs_sub _ _)
    _≤_:=by
      have hqb:=hQ.trans (mul_le_mul_of_nonneg_left hbs (norm_nonneg _))
      have hqd:=hQd.trans (mul_le_mul_of_nonneg_left hDS (norm_nonneg _))
      have hX:=add_le_add (add_le_add hgb hqb) (add_le_add hgd hqd)
      refine hX.trans ?_
      have hEq:(W⁻¹*K*Real.sqrt (κ/r)*‖A.val.fst‖*(Real.sqrt (2*C)*t)+‖Q‖*(Real.sqrt (W⁻¹*C)*t))+
          (W⁻¹*K*Real.sqrt (κ/r)*‖A.val.fst‖*(Real.sqrt W*C*t)+‖Q‖*(C*t))=
          J*t*(Real.sqrt (κ/r)*‖A.val.fst‖)+L*t*‖Q‖:=by dsimp[J,L];ring
      rw [hEq]
      have hJD:J≤D:=by dsimp[D];linarith
      have hLD:L≤D:=by dsimp[D];linarith
      calc
        _≤D*t*(Real.sqrt (κ/r)*‖A.val.fst‖)+D*t*‖Q‖:=by
          apply add_le_add <;> gcongr
        _=_:=by ring

end YauGap.Rotation
