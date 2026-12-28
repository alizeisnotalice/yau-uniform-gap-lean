module
public import YauGap.Limit.ActualCanonicalTensorGeometry
public import YauGap.Resolvent.Graph

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "E2" => Lp (CovariantTensor n) 2 (sphereVolume n)

theorem actualH1_approximation (hM:Hypersurface M)(B:graphClosure hM):
    ∃ (b:ℕ→V→ℝ)(hb:∀j,ContDiff ℝ ∞ (b j)),
      Tendsto (fun j=>surfaceL2 hM (b j) (hb j).continuous) atTop (𝓝 B.val.fst) ∧
      Tendsto (fun j=>surfaceGradientL2 hM (b j) ((hb j).of_le (by simp))) atTop (𝓝 B.val.snd):=by
  have hp:B.val∈closure (smoothGraph hM:Set (PairL2 M)):=B.property
  obtain ⟨q,hq,ht⟩:=mem_closure_iff_seq_limit.mp hp
  change ∀j,∃(b:V→ℝ)(hb:ContDiff ℝ ∞ b),q j=smoothPair hM b hb at hq
  choose b hb he using hq
  have hT:Tendsto (fun j=>smoothPair hM (b j) (hb j)) atTop (𝓝 B.val):=ht.congr he
  exact ⟨b,hb,((fstL M).continuous.tendsto _).comp hT,
    ((WithLp.sndL 2 ℝ (ScalarL2 M) (VectorL2 M)).continuous.tendsto _).comp hT⟩

theorem actualPoissonCompensation_continuous (hM:Hypersurface M):
    Continuous (spherePoissonCompensation (n:=n) (M:=M)):=by
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have h:∀G:ScalarL2 M,(∫x,G x∂surfaceMeasure M)=⟪G,Lp.const 2 (surfaceMeasure M) (1:ℝ)⟫_ℝ:=by
    intro G
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const (p:=(2:ℝ≥0∞)) (μ:=surfaceMeasure M) (c:=(1:ℝ))] with x hx
    rw [hx,Real.inner_apply]; simp [Function.const]
  have he : spherePoissonCompensation (n:=n) (M:=M) = fun G=>⟪G,Lp.const 2 (surfaceMeasure M) (1:ℝ)⟫_ℝ / (sphereVolume n).real univ := by
    funext G; unfold spherePoissonCompensation; rw [h]
  rw [he]
  exact ((continuous_id.inner (𝕜:=ℝ) (continuous_const (y:=Lp.const 2 (surfaceMeasure M) (1:ℝ)))).div_const
      ((sphereVolume n).real univ))

theorem actualPoissonCompensation_smooth (hM:Hypersurface M){b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    spherePoissonCompensation (surfaceL2 hM b hb.continuous)=
      (∫q,b q∂surfaceMeasure M)/(sphereVolume n).real univ:=by
  unfold spherePoissonCompensation
  rw [integral_congr_ae (surfaceL2_ae hM b hb.continuous)]

/-- A true fixed-interface Lipschitz bound for the canonical regular Hessian
on smooth charges in the physical H¹ graph norm. -/
theorem actualCanonicalPoissonT_difference_norm
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n):
    ∃ A B:ℝ,0≤A ∧ 0<B ∧ ∀ (b g:V→ℝ)(hb:ContDiff ℝ ∞ b)(hg:ContDiff ℝ ∞ g),
      ‖actualCanonicalPoissonT hM hc hn b hb-actualCanonicalPoissonT hM hc hn g hg‖≤
        A*|spherePoissonCompensation (surfaceL2 hM b hb.continuous)-
           spherePoissonCompensation (surfaceL2 hM g hg.continuous)|+
        B*‖surfaceGradientL2 hM b (hb.of_le (by simp))-
             surfaceGradientL2 hM g (hg.of_le (by simp))‖:=by
  obtain ⟨C,hC,hE⟩:=actualCanonicalPoissonT_difference_bound hM hc hn
  let V0:=(sphereVolume n).real univ
  refine ⟨Real.sqrt (2*V0),Real.sqrt C,Real.sqrt_nonneg _,Real.sqrt_pos_of_pos hC,fun b g hb hg=>?_⟩
  let d:=(∫q,b q∂surfaceMeasure M)/V0-(∫q,g q∂surfaceMeasure M)/V0
  let e:=‖surfaceGradientL2 hM b (hb.of_le (by simp))-
           surfaceGradientL2 hM g (hg.of_le (by simp))‖
  rw [actualPoissonCompensation_smooth hM hb,actualPoissonCompensation_smooth hM hg]
  change ‖_ - _‖≤Real.sqrt (2*V0)*|d|+Real.sqrt C*e
  apply (sq_le_sq₀ (norm_nonneg _) (by dsimp [e]; positivity)).mp
  have h:=hE b g hb hg
  change ‖_ - _‖^2≤2*d^2*V0+C*e^2 at h
  have hV:0≤V0:=ENNReal.toReal_nonneg
  have hA: (Real.sqrt (2*V0)*|d|)^2=2*d^2*V0:=by
    rw [mul_pow,Real.sq_sqrt (by positivity),sq_abs];ring
  have hB:(Real.sqrt C*e)^2=C*e^2:=by rw [mul_pow,Real.sq_sqrt hC.le]
  nlinarith [mul_nonneg (show 0≤Real.sqrt (2*V0)*|d| by positivity)
    (show 0≤Real.sqrt C*e by dsimp [e]; positivity)]

theorem actualCanonicalPoissonT_seq_limit
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {b:ℕ→V→ℝ}(hb:∀j,ContDiff ℝ ∞ (b j)) {v:ScalarL2 M}{J:VectorL2 M}
    (hv:Tendsto (fun j=>surfaceL2 hM (b j) (hb j).continuous) atTop (𝓝 v))
    (hJ:Tendsto (fun j=>surfaceGradientL2 hM (b j) ((hb j).of_le (by simp))) atTop (𝓝 J)):
    ∃ T:E2,Tendsto (fun j=>actualCanonicalPoissonT hM hc hn (b j) (hb j)) atTop (𝓝 T):=by
  obtain ⟨A,B,hA,hB,hD⟩:=actualCanonicalPoissonT_difference_norm hM hc hn
  have hd:Tendsto (fun j=>spherePoissonCompensation (surfaceL2 hM (b j) (hb j).continuous)) atTop (𝓝 (spherePoissonCompensation v)):=
    ((actualPoissonCompensation_continuous hM).tendsto _).comp hv
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let δ:=ε/(A+B+1)
  have hδ:0<δ:=by dsimp [δ]; positivity
  obtain ⟨N,hN⟩:=Metric.cauchySeq_iff.mp hd.cauchySeq δ hδ
  obtain ⟨K,hK⟩:=Metric.cauchySeq_iff.mp hJ.cauchySeq δ hδ
  refine ⟨max N K,fun i hi j hj=>?_⟩
  have hvij:=hN i ((le_max_left N K).trans hi) j ((le_max_left N K).trans hj)
  have hJij:=hK i ((le_max_right N K).trans hi) j ((le_max_right N K).trans hj)
  rw [Real.dist_eq] at hvij
  rw [dist_eq_norm] at hJij ⊢
  have h := hD (b i) (b j) (hb i) (hb j)
  refine h.trans_lt (?_ : _ < ε)
  have hδeq:δ*(A+B+1)=ε:=div_mul_cancel₀ _ (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hvij.le hA,mul_le_mul_of_nonneg_left hJij.le hB.le]

/-- Canonical actual regular Hessian on the closed surface H¹ graph. -/
def actualPoissonH1T (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    (B:graphClosure hM):E2:=
  let b:=(actualH1_approximation hM B).choose
  let hb:=(actualH1_approximation hM B).choose_spec.choose
  (actualCanonicalPoissonT_seq_limit hM hc hn hb
    (actualH1_approximation hM B).choose_spec.choose_spec.1
    (actualH1_approximation hM B).choose_spec.choose_spec.2).choose

theorem actualPoissonH1T_approx (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    (B:graphClosure hM):
    ∃(b:ℕ→V→ℝ)(hb:∀j,ContDiff ℝ ∞ (b j)),
      Tendsto (fun j=>surfaceL2 hM (b j) (hb j).continuous) atTop (𝓝 B.val.fst) ∧
      Tendsto (fun j=>surfaceGradientL2 hM (b j) ((hb j).of_le (by simp))) atTop (𝓝 B.val.snd) ∧
      Tendsto (fun j=>actualCanonicalPoissonT hM hc hn (b j) (hb j)) atTop
        (𝓝 (actualPoissonH1T hM hc hn B)):=by
  let b:=(actualH1_approximation hM B).choose
  let hb:=(actualH1_approximation hM B).choose_spec.choose
  let hv:=(actualH1_approximation hM B).choose_spec.choose_spec.1
  let hJ:=(actualH1_approximation hM B).choose_spec.choose_spec.2
  exact ⟨b,hb,hv,hJ,(actualCanonicalPoissonT_seq_limit hM hc hn hb hv hJ).choose_spec⟩

/-- Every true smooth graph approximation reaches the same Hessian limit. -/
theorem actualPoissonH1T_tendsto (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    (B:graphClosure hM){b:ℕ→V→ℝ}(hb:∀j,ContDiff ℝ ∞ (b j))
    (hv:Tendsto (fun j=>surfaceL2 hM (b j) (hb j).continuous) atTop (𝓝 B.val.fst))
    (hJ:Tendsto (fun j=>surfaceGradientL2 hM (b j) ((hb j).of_le (by simp))) atTop (𝓝 B.val.snd)):
    Tendsto (fun j=>actualCanonicalPoissonT hM hc hn (b j) (hb j)) atTop
      (𝓝 (actualPoissonH1T hM hc hn B)):=by
  obtain ⟨g,hg,hv',hJ',hT'⟩:=actualPoissonH1T_approx hM hc hn B
  obtain ⟨A,C,hA,hC,hD⟩:=actualCanonicalPoissonT_difference_norm hM hc hn
  have hd:Tendsto (fun j=>spherePoissonCompensation (surfaceL2 hM (b j) (hb j).continuous)) atTop (𝓝 (spherePoissonCompensation B.val.fst)):=
    ((actualPoissonCompensation_continuous hM).tendsto _).comp hv
  have he:Tendsto (fun j=>spherePoissonCompensation (surfaceL2 hM (g j) (hg j).continuous)) atTop (𝓝 (spherePoissonCompensation B.val.fst)):=
    ((actualPoissonCompensation_continuous hM).tendsto _).comp hv'
  have hE: Tendsto (fun j=>A*|spherePoissonCompensation (surfaceL2 hM (b j) (hb j).continuous)-
      spherePoissonCompensation (surfaceL2 hM (g j) (hg j).continuous)|+
      C*‖surfaceGradientL2 hM (b j) ((hb j).of_le (by simp))-
      surfaceGradientL2 hM (g j) ((hg j).of_le (by simp))‖) atTop (𝓝 0):=by
    simpa only [sub_self,abs_zero,norm_zero,mul_zero,add_zero] using
      (((hd.sub he).abs.const_mul A).add ((hJ.sub hJ').norm.const_mul C))
  have h0:Tendsto (fun j=>actualCanonicalPoissonT hM hc hn (b j) (hb j)-
      actualCanonicalPoissonT hM hc hn (g j) (hg j)) atTop (𝓝 0):=
    squeeze_zero_norm (fun j=>hD (b j) (g j) (hb j) (hg j)) hE
  simpa only [zero_add,sub_add_cancel] using h0.add hT'

theorem actualPoissonH1T_smooth (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {b:V→ℝ}(hb:ContDiff ℝ ∞ b):
    actualPoissonH1T hM hc hn (smoothGraphVector hM b hb)=actualCanonicalPoissonT hM hc hn b hb:=
  tendsto_nhds_unique
    (actualPoissonH1T_tendsto hM hc hn (smoothGraphVector hM b hb) (b:=fun _=>b) (fun _=>hb)
      tendsto_const_nhds tendsto_const_nhds) tendsto_const_nhds

end YauGap.Limit
