module
public import YauGap.Rotation.ProjectorVariableActualSpatialGeometry

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Sampling YauGap.Separation YauGap.Spectral
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2≤n}

/-- The actual spatial family supplies all geometric inputs of
projector removal except the angular pair estimate itself. The latter
is applied on the very same A=1 enlarged neighborhoods. In particular
the gradient-energy estimate is the actual positive band bound for f. -/
theorem projectorVariable_actual_spatial_local (T:ActualSelectedSamplingFrame P hn):
    ∃d g Mass B F:ℝ,0<d∧8*d*Real.exp T.Lc≤1/8∧0<g∧0<Mass∧0<B∧0≤F∧
      let Q:=P.filtered (show 0<n by omega)
      let S:=projectorVariable_spatialS T d
      (∀i j,j∈T.F.I i→∀q∈S i j,q∈unitSphere n→T.F.A i j q=1) ∧
      (∀i j,j∈T.F.I i→∀q∈S i j,q∈unitSphere n→∀l,0<l→l≤g*T.F.r i j→
         (Q.area i) (ball q l)≤ENNReal.ofReal (Mass*(P.σ i/T.F.r i j)*l^n)) ∧
      (∀i q,q∈Q.M i→q∈⋃j∈T.F.I i,S i j→|Q.f i q|≤B) ∧
      (∀i,(∫q in ⋃j∈T.F.I i,S i j,‖surfaceGradient (Q.M i) (Q.f i) q‖^2∂Q.area i)≤F) ∧
      (∀i j,j∈T.F.I i→∀s q,q∈S i j→q∈region (Q.M i) (Q.c i) s→
        |(Q.B i).chambers s q|≤B∧‖roundGradient ((Q.B i).chambers s) q‖≤B/T.F.r i j) ∧
      Tendsto T.F.upper atTop (𝓝 0) := by
  let Q:=P.filtered (show 0<n by omega)
  let T' := projectorVariable_frameContact T
  obtain ⟨b₀,A,hb₀,hA,hχ⟩:=actualSpatial_family_physicalLip hn T.Kpos T.δpos T.a_pos T.Cpos T.Lcpos T.εpos
  have hLocalχ:=hχ T.cap_pos (T.cap_small.trans (by norm_num)) P T.G T.F
    (fun i hi=>T'.lower_Ddist i hi) (fun i hi=>T'.upper_Ddist i hi)
  obtain ⟨τ,g,Mass,hτ,hτ16,hg,hMass,hLocal⟩:=T'.actualSpatial_local_physical hn
    T.a_pos T.Cpos T.Kpos T.δpos T.cap_pos (T.cap_small.trans (by norm_num)) T.εpos
  let d:=min (b₀/16) (1/(64*Real.exp T.Lc))
  have hd:0<d:=lt_min (by positivity) (by positivity)
  have hd₁:d≤b₀/16:=min_le_left _ _
  have hd₂:d≤1/(64*Real.exp T.Lc):=min_le_right _ _
  have hExp:0<Real.exp T.Lc:=Real.exp_pos _
  have hdSmall:8*d*Real.exp T.Lc≤1/8:=by
    have h: d*(64*Real.exp T.Lc)≤1:=(le_div_iff₀ (by positivity)).mp hd₂
    nlinarith only [h]
  obtain ⟨F,hF,hBands⟩:=selectedF_intrinsic_bands P (show 0<n by omega)
  let B:=max 4 Mass
  have hB:0<B:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let S:=projectorVariable_spatialS T d
  have hI i j (hj:j∈T.F.I i):T.G.N ≤ i :=by
    by_contra hc;simp [ActualSpatialCutoffFamily.I,hc] at hj
  have hAone i j (hj:j∈T.F.I i) q (hq:q∈S i j) (hqS:q∈unitSphere n):T.F.A i j q=1:=by
    obtain ⟨x,hx,hqx⟩:=projectorVariable_spatial_near T hd i j hj hq
    change x∈unitSphere n ∧ T.F.chi i j x≠0 at hx
    have hD:dist q x<b₀*T.F.r i j:=hqx.trans_le (by
      have hh:=mul_le_mul_of_nonneg_right hd₁ (T.F.scale i j hj).1.le
      nlinarith only [hh,mul_pos hb₀ (T.F.scale i j hj).1])
    exact (hLocalχ i (hI i j hj) j hj).2 x hx.1 hx.2 q ⟨mem_ball.mpr hD,hqS⟩
  have hAnz i j (hj:j∈T.F.I i) q (hq:q∈S i j) (hqS:q∈unitSphere n):T.F.Aroot i j q≠0:=by
    intro h
    have hh:=hAone i j hj q hq hqS
    rw [ActualSpatialCutoffFamily.A,h,zero_pow (by decide : (2:ℕ)≠0)] at hh
    norm_num at hh
  have hLocal' i j (hj:j∈T.F.I i) q (hq:q∈S i j) (hqS:q∈unitSphere n):=
    hLocal i (hI i j hj) j hj q hqS (Or.inr (hAnz i j hj q hq hqS))
  have hBand i j (hj:j∈T.F.I i) q (hq:q∈S i j) (hqS:q∈unitSphere n):
      (Q.B i).value q∈Icc (1/4:ℝ) 4:=by
    have hh:=hAnz i j hj q hq hqS
    unfold ActualSpatialCutoffFamily.Aroot at hh
    split at hh
    · have hS:∀k,actualSpatialScores T.K T.δ ((Q.B i).value q) ((T.G.H i).A.value q)
          ((T.G.D i (hI i j hj)).Z.value q) k<1:=fun k=>((actualSpatialAroot_margin hh).1 k).trans (by norm_num)
      obtain ⟨h₁,h₂,_,_⟩:=(actualSpatialScores_outer T.Kpos T.δpos).mp hS
      exact ⟨h₁.le,h₂.le⟩
    · exact False.elim (hh rfl)
  refine ⟨d,g,Mass,B,F,hd,hdSmall,hg,hMass,hB,hF,hAone,?_,?_,?_,?_,?_⟩
  · intro i j hj q hq hqS l hl hll
    obtain ⟨Δ,he,hΔ,hΔ',hGrowth,hRest⟩:=hLocal' i j hj q hq hqS
    have h:= (hGrowth q ⟨mem_ball_self (mul_pos hg (T.F.scale i j hj).1),hqS⟩ l hl hll).1
    letI:IsFiniteMeasure (Q.area i):=Q.area_finite i
    have h' := ENNReal.ofReal_le_ofReal h
    rw [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at h'
    exact (measure_mono ball_subset_closedBall).trans h'
  · intro i q hq hqS
    obtain ⟨j,hj⟩:=mem_iUnion.mp hqS
    obtain ⟨hj,hqS⟩:=mem_iUnion.mp hj
    have h:=hBand i j hj q hqS ((Q.hM i).2.2.1 q hq)
    rw [(Q.B i).eqOn_value hq] at h
    rw [abs_of_nonneg (by linarith only [h.1])]
    exact h.2.trans (le_max_left _ _)
  · intro i
    let μ:=Q.area i
    letI:IsFiniteMeasure μ:=Q.area_finite i
    have hI:Integrable (fun q=>‖surfaceGradient (Q.M i) (Q.f i) q‖^2) μ:=
      ((memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))).smul_measure ENNReal.ofReal_ne_top).integrable_norm_pow (by decide)
    have hμ:∀ᵐ q∂μ,q∈Q.M i:=Measure.ae_smul_measure
      (ae_restrict_mem (μ:=(μHE[n]:Measure V)) (Q.hM i).1.measurableSet) _
    have hIncl:∀ᵐ q∂μ,q∈(⋃j∈T.F.I i,S i j)→q∈{q|Q.f i q∈Icc (1/4:ℝ) 4}:=by
      filter_upwards [hμ] with q hq hqS
      obtain ⟨j,hj⟩:=mem_iUnion.mp hqS
      obtain ⟨hj,hqS⟩:=mem_iUnion.mp hj
      have h:=hBand i j hj q hqS ((Q.hM i).2.2.1 q hq)
      rw [(Q.B i).eqOn_value hq] at h
      exact h
    exact (setIntegral_mono_set hI.integrableOn (Eventually.of_forall fun _=>sq_nonneg _) hIncl).trans (hBands i).2
  · intro i j hj side q hq hSide
    have hqS:q∈unitSphere n:=mem_sphere_zero_iff_norm.mp (region_subset _ _ _ hSide).1
    obtain ⟨Δ,he,hΔ,hΔ',hGrowth,hOther,hGrad⟩:=hLocal' i j hj q hq hqS
    have hG: T.F.r i j*‖roundGradient ((Q.B i).chambers side) q‖≤Mass:=
      (hGrad side q hSide (mem_ball_self (mul_pos hg (T.F.scale i j hj).1))).2.1
    have hV:=hBand i j hj q hq hqS
    have hEq: (Q.B i).value q=(Q.B i).chambers side q:=eqOn_glueSphereRegions (Q.B i).chambers side hSide
    rw [hEq] at hV
    refine ⟨?_,?_⟩
    · rw [abs_of_nonneg (by linarith only [hV.1])];exact hV.2.trans (le_max_left _ _)
    · apply (le_div_iff₀ (T.F.scale i j hj).1).mpr
      exact (by rwa [mul_comm] : ‖roundGradient ((Q.B i).chambers side) q‖*T.F.r i j≤Mass) |>.trans (le_max_right _ _)
  · have h:=T.F.u_zero.const_mul (4*T.C)
    simpa only [←T.F.upper_eq,mul_zero] using h

end YauGap.Rotation
