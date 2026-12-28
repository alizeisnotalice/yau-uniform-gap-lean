module

public import YauGap.Sampling.ActualSpatialCutoffCaccioppoli

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Sampling
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Contacts YauGap.Normalization YauGap.Harmonic
variable {n:ℕ} {K δ:ℝ}

/-- True logarithmic Caccioppoli on the original selected surface. A
single fixed cutoff covers all active scales; there is no multiplied
energy cost proportional to the number of scales. -/
theorem actualSpatial_family_log_energy (hn:2≤n) (hK:0<K) (hδ:0<δ)
    {a C Lc ε cap:ℝ} (ha:0<a) (hLc:0<Lc) (hε:0<ε) (hcap:0<cap) :
    ∀ {M:ℕ→Set (E (n+2))} {hM:∀i,Hypersurface (M i)}
      (P:SelectedPhysicalData M hM), ∃A:ℝ,0<A∧∀ {Λ c₀ B θ:ℝ} {L:ℝ≥0}
      (hΛ:0≤Λ) (hB:0≤B)
      (G:SelectedAccessibleGeometry P (show 0<n by omega) K Λ c₀ δ B cap θ L)
      (F:ActualSpatialCutoffFamily G a C Lc ε),
      ∀i (hi:G.N≤ i),
      let Q:=P.filtered (show 0<n by omega)
      let D:=G.D i hi
      (∀U X,Patch (Q.M i) U X→∀z∈U,0<D.v (X z)→
        ContDiffAt ℝ ∞ (D.v∘X) z∧-Λ≤localLaplacian X (D.v∘X) z)→
      (∀R:Set (E (n+2)),IsOpen R→
        R∩unitSphere n=(D.widerRegion (G.H i))∩{x|0<F.Ddist i x∧F.Ddist i x<a*min cap ε}→
        (∀x∈R∩unitSphere n,0<F.Ddist i x∧
          ∃y∈Q.M i,1/4<D.v y∧F.Ddist i x=cost D.v Lc x y∧dist x y≤1)→
        let μ:=Q.area i
        let η:=F.upperWeight i
        let U:=weightedLogDistance (Q.M i) D.v Lc
        Integrable (fun x=>η x^2*‖intrinsicTraceGradient (Q.M i) U x‖^2) μ ∧
        (∫x,η x^2*‖intrinsicTraceGradient (Q.M i) U x‖^2∂μ)≤A*(1+Λ+B)^2) := by
  obtain ⟨T,hT,hTL⟩:=actualSpatial_gate_uniform_lipschitz
  let e:=a*min cap ε
  have he:0<e:=mul_pos ha (lt_min hcap hε)
  intro M hM P
  obtain ⟨W,hW,hGate⟩:=actualSpatial_selectedGate_budget P (show 0<n by omega) hK hδ
    (by norm_num : (3/4:ℝ)<7/8) (by norm_num)
  let Kd:=Real.exp Lc*T/(e/2-e/4)
  have hKd:0<Kd:=div_pos (mul_pos (Real.exp_pos _) hT) (by linarith)
  let c:=contactCoercivity n Lc
  have hc:0<c:=contactCoercivity_pos (by exact_mod_cast (show 1≤n by omega)) hLc
  let A:=2*(1+2*Lc)/c*W + 4/c^2*(2*W+2*Kd^2*W)
  have hA:0<A:=by dsimp [A];positivity
  refine ⟨A,hA,?_⟩
  intro Λ c₀ B θ L hΛ hB G F i hi Q D hReg R hR hReq hContact
  let μ:=Q.area i
  let η:=F.upperWeight i
  let U:=weightedLogDistance (Q.M i) D.v Lc
  let g:=fun x=>actualSpatialValueGate K δ (3/4) (7/8) (Q.f i x)
      ((selectedPositiveH P (show 0<n by omega) i).value x) (D.z x)
  let Dd:=F.Ddist i
  let w:=fun x=>actualSpatialGate (e/4) (e/2) (Dd x)
  let Kdd:ℝ≥0:=⟨Real.exp Lc,Real.exp_nonneg _⟩
  have hDd:LipschitzWith Kdd Dd:=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq]
    unfold Dd ActualSpatialCutoffFamily.Ddist
    rw[dite_eq_left hi,dite_eq_left hi]
    exact distance_lipschitz (Q.hM i).1 D.continuous_v (G.competitor i hi) hLc.le x y
  have hwLip:LipschitzWith (Real.toNNReal Kd) w:=by
    have hh: (Real.toNNReal (T/(e/2-e/4)))*Kdd=Real.toNNReal Kd:=by
      apply NNReal.coe_injective
      rw[NNReal.coe_mul,Real.coe_toNNReal _ (div_nonneg hT.le (by linarith)),Real.coe_toNNReal _ hKd.le]
      change T/(e/2-e/4)*Real.exp Lc=Kd
      dsimp[Kd];ring
    rw[←hh]
    exact (hTL (by linarith : e/4<e/2)).comp hDd
  have hg:=hGate hB i D
  have hTrace:EqOn η (fun x=>g x*w x) (Q.M i):=by
    intro x hx
    unfold η ActualSpatialCutoffFamily.upperWeight
    rw[dite_eq_left hi,(Q.B i).eqOn_value hx,(G.H i).A.eqOn_value hx,(G.H i).trace_eq hx,D.Z.eqOn_value hx]
  have hm:μ.real (Q.M i∩support g)≤W:=hg.2.2.1
  have henergy:(∫x,‖intrinsicTraceGradient (Q.M i) g x‖^2∂μ)≤W*(1+B):=hg.2.2.2
  have hBud:=actualSpatial_contactGate_budget (Q.hM i) (a:=ENNReal.ofReal (Q.κ i)) ENNReal.ofReal_ne_top g w hg.1 hg.2.1
      (fun x=>actualSpatialGate_range _ _ _) hwLip
  have hηLoc:LocallyLipschitzOn (Q.M i) η:=by
    intro x hx
    obtain ⟨J,S,hS,hLip⟩:=hBud.1 hx
    refine ⟨J,S∩Q.M i,inter_mem hS self_mem_nhdsWithin,?_⟩
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw[hTrace hu.2,hTrace hv.2]
    exact hLip.dist_le_mul u hu.1 v hv.1
  have hSupp:=F.actualSpatial_family_contact_weight_support ha hK hδ hcap hε i hi hDd.continuous hReq
  have hDpos (x:E (n+2)) (hx:x∈Q.M i∩R):0<Contacts.distance (Q.M i) D.v Lc x:=by
    have h:= (hContact x ⟨hx.2,(Q.hM i).2.2.1 x hx.1⟩).1
    unfold ActualSpatialCutoffFamily.Ddist at h
    rwa[dite_eq_left hi] at h
  have hCon (x:E (n+2)) (hx:x∈Q.M i∩R):∃y∈Q.M i,1/4<D.v y∧
      Contacts.distance (Q.M i) D.v Lc x=cost D.v Lc x y∧dist x y≤1:=by
    have h:= (hContact x ⟨hx.2,(Q.hM i).2.2.1 x hx.1⟩).2
    unfold ActualSpatialCutoffFamily.Ddist at h
    rwa[dite_eq_left hi] at h
  have hCacc:=contactGlobalCaccioppoli_trace (Q.hM i) (Q.hM i) (show 0<n by omega)
      D.continuous_v D.range_v (G.competitor i hi) hLc hΛ
      (fun U X hX z hz hv=>(hReg U X hX z hz hv).1)
      (fun U X hX z hz hv=>(hReg U X hX z hz hv).2)
      hR hDpos hCon hηLoc hSupp (ENNReal.ofReal (Q.κ i))
  let : IsFiniteMeasure μ:=Q.area_finite i
  have hμ:∀ᵐ x∂μ,x∈Q.M i:=Measure.ae_smul_measure (ae_restrict_mem (μ:=μHE[n]) (Q.hM i).1.measurableSet) _
  have hEqη: (fun x=>η x^2)=ᵐ[μ] (fun x=>(g x*w x)^2):=hμ.mono (fun x hx=>by change η x^2=(g x*w x)^2;rw[hTrace hx])
  have hEqGrad:=intrinsicTraceGradient_congr_on (Q.hM i) hTrace
  change (∫x,η x^2*‖intrinsicTraceGradient (Q.M i) U x‖^2∂μ)≤_ at hCacc
  have hηB:(∫x,η x^2∂μ)≤W:=by
    rw[integral_congr_ae hEqη]
    exact hBud.2.2.2.1.trans hm
  have hηgrad:(∫x,‖intrinsicTraceGradient (Q.M i) η x‖^2∂μ)≤
      2*W*(1+B)+2*Kd^2*W:=by
    rw[hEqGrad]
    have hh:=hBud.2.2.2.2
    rw[Real.coe_toNNReal _ hKd.le] at hh
    change _≤2*(∫x,‖intrinsicTraceGradient (Q.M i) g x‖^2∂μ)+2*Kd^2*μ.real (Q.M i∩support g) at hh
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hm (show 0≤2*Kd^2 by positivity),
      mul_le_mul_of_nonneg_left henergy (by norm_num : (0:ℝ)≤2)])
  have hUm : Measurable (fun x=>η x^2*‖intrinsicTraceGradient (Q.M i) U x‖^2):=by
    have hηM:Measurable η:=by
      unfold η ActualSpatialCutoffFamily.upperWeight
      have heq: (fun x=>if h:G.N≤ i then actualSpatialValueGate K δ (3/4) (7/8) ((Q.B i).value x) ((G.H i).A.value x) ((G.D i h).Z.value x)*
          actualSpatialGate (a*min cap ε/4) (a*min cap ε/2) (F.Ddist i x) else 0)=
          (fun x=>actualSpatialValueGate K δ (3/4) (7/8) ((Q.B i).value x) ((G.H i).A.value x) (D.Z.value x)*w x):=by
        funext x;simp only[dite_eq_left hi];rfl
      rw[heq]
      apply Measurable.mul _ hwLip.continuous.measurable
      unfold actualSpatialValueGate
      apply Finset.measurable_prod
      intro k hk
      apply (actualSpatialGate_smooth _ _).continuous.measurable.comp
      fin_cases k <;> simp only [actualSpatialScores]
      · exact measurable_const.mul (measurable_const.sub (Q.B i).measurable_value)
      · exact measurable_const.mul ((Q.B i).measurable_value.sub measurable_const)
      · exact ((((G.H i).A.measurable_value.div_const K).sub measurable_const).div_const 3)
      · exact (measurable_const.mul (D.Z.measurable_value.sub measurable_const)).div_const δ
    exact (hηM.pow_const 2).mul ((intrinsicTraceGradient_measurable (Q.hM i) U).norm.pow_const 2)
  let U₀:=actualSpatialClampedLog (F.lower i)∘Dd
  have hU₀: LipschitzWith _ U₀:=(actualSpatial_clampedLog_lipschitz (F.lower_pos i)).comp hDd
  have hE : ∀ᵐ x∂μ,η x^2*‖intrinsicTraceGradient (Q.M i) U x‖^2≤
      ((Real.exp Lc)/(F.lower i))^2 :=by
    filter_upwards [hμ] with x hx
    by_cases hη:η x=0
    · simp[hη];positivity
    · have hxR:=hSupp (subset_closure ⟨hx,hη⟩)
      have hxW:= (show x∈R∩unitSphere n from ⟨hxR,(Q.hM i).2.2.1 x hx⟩)
      rw[hReq] at hxW
      have hlow:=F.lower_contact i hi x hxW.1
      have hxDD:F.lower i<Dd x:=by unfold Dd ActualSpatialCutoffFamily.Ddist;rw[dite_eq_left hi];exact hlow
      have hEq : intrinsicTraceGradient (Q.M i) U x=intrinsicTraceGradient (Q.M i) U₀ x:=by
        apply actualSpatial_intrinsic_local_eq (Q.hM i) (U:={y|F.lower i<Dd y}) (isOpen_lt continuous_const hDd.continuous) _ ⟨hx,hxDD⟩
        intro y hy
        unfold U weightedLogDistance U₀ actualSpatialClampedLog
        change Real.log (Contacts.distance (Q.M i) D.v Lc y)=Real.log (max (F.lower i) (Dd y))
        rw[max_eq_right hy.2.le]
        unfold Dd ActualSpatialCutoffFamily.Ddist;rw[dite_eq_left hi]
      rw[hEq]
      have hb:=intrinsicTraceGradient_lipschitz_bound (Q.hM i) hU₀ x
      change ‖intrinsicTraceGradient (Q.M i) U₀ x‖≤(F.lower i)⁻¹*Real.exp Lc at hb
      have hηRange:0≤η x∧η x≤1:=by
        rw[hTrace hx]
        exact ⟨mul_nonneg (hg.2.1 x).1 (actualSpatialGate_range _ _ _).1,
          (mul_le_of_le_one_right (hg.2.1 x).1 (actualSpatialGate_range _ _ _).2).trans (hg.2.1 x).2⟩
      exact (mul_le_of_le_one_left (sq_nonneg _) ((pow_le_pow_left₀ hηRange.1 hηRange.2 2).trans_eq (one_pow _))).trans
        ((pow_le_pow_left₀ (norm_nonneg _) hb 2).trans_eq (by ring))
  have hEint: Integrable (fun x=>η x^2*‖intrinsicTraceGradient (Q.M i) U x‖^2) μ:=
    (integrable_const _).mono' hUm.aestronglyMeasurable (hE.mono fun x hx=>by simpa only [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))] using hx)
  refine ⟨hEint,hCacc.trans ?_⟩
  have hy := add_le_add (mul_le_mul_of_nonneg_left hηB (by positivity : 0≤2*(1+2*Lc*Λ)/c))
    (mul_le_mul_of_nonneg_left hηgrad (by positivity : 0≤4/c^2))
  refine hy.trans ?_
  -- Uniform scalar budget, independent of all actual surface and scale counts.
  have hfactor : 0≤1+Λ+B:=by positivity
  have hfac1:1≤(1+Λ+B)^2:=by nlinarith [sq_nonneg (Λ+B)]
  have hfac2:Λ≤(1+Λ+B)^2:=by nlinarith [sq_nonneg (Λ+B)]
  have hfac3:1+B≤(1+Λ+B)^2:=by nlinarith [sq_nonneg (Λ+B)]
  dsimp[A]
  calc
    _=2/c*W + (4*Lc/c*W)*Λ + (8/c^2*W)*(1+B)+(8/c^2*Kd^2*W):=by ring
    _≤(2/c*W)*(1+Λ+B)^2+(4*Lc/c*W)*(1+Λ+B)^2+
      (8/c^2*W)*(1+Λ+B)^2+(8/c^2*Kd^2*W)*(1+Λ+B)^2:=
      add_le_add (add_le_add (add_le_add (by simpa using mul_le_mul_of_nonneg_left hfac1 (show 0≤2/c*W by positivity))
        (mul_le_mul_of_nonneg_left hfac2 (by positivity))) (mul_le_mul_of_nonneg_left hfac3 (by positivity)))
        (by simpa using mul_le_mul_of_nonneg_left hfac1 (show 0≤8/c^2*Kd^2*W by positivity))
    _=_:=by ring

end YauGap.Sampling
