module
public import YauGap.Rotation.ProjectorVariableActualWedgeComponents

@[expose] public noncomputable section
open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace BigOperators Classical NNReal
open YauGap.Geometry YauGap.Limit YauGap.Harmonic YauGap.Hodge YauGap.Normalization
open YauGap.Separation
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M:ℕ→Set (LocalAmbient n)} {hM:∀i,Hypersurface (M i)} {P:SelectedPhysicalData (n:=n) M hM} {hn:2≤n}

theorem projectorVariable_two_errors {ι:Type*} (I:ℕ→Finset ι) (σ:ℕ→ℝ) (hσ:∀i,0<σ i)
    (a b z:ℕ→ι→ℝ)
    (ha:Tendsto (fun i=>(∑k∈I i,a i k^2)/σ i) atTop (𝓝 0))
    (hb:Tendsto (fun i=>(∑k∈I i,b i k^2)/σ i) atTop (𝓝 0))
    (hz:∀i k,k∈I i→(z i k)^2≤2*(a i k^2+b i k^2)):
    Tendsto (fun i=>(∑k∈I i,z i k^2)/σ i) atTop (𝓝 0):=by
  have hT:Tendsto (fun i=>2*((∑k∈I i,a i k^2)/σ i+(∑k∈I i,b i k^2)/σ i)) atTop (𝓝 0):=by
    simpa only [add_zero,mul_zero] using (ha.add hb).const_mul 2
  refine squeeze_zero (fun i=>div_nonneg (Finset.sum_nonneg fun _ _=>sq_nonneg _) (hσ i).le) (fun i=>?_) hT
  calc
    _≤(∑k∈I i,2*(a i k^2+b i k^2))/σ i:=div_le_div_of_nonneg_right (Finset.sum_le_sum (hz i)) (hσ i).le
    _=_:=by rw [←Finset.mul_sum,Finset.sum_add_distrib];ring

set_option maxHeartbeats 3000000 in
/-- Actual signed remainder for the two genuine projected inverse
component tests in the fixed-rotation increment, on the same selected
spatial family and scaled physical measure. The chosen smooth inverse
tests and basis indices may vary arbitrarily across the active radii
and sequence index. Only the independent original angular pair
estimate is required; the Lipschitz cutoff, true physical bands,
finite overlap, tensor coordinates and all test budgets are proved. -/
theorem selected_projectorVariable_actual_component_error (T:ActualSelectedSamplingFrame P hn)
    (Φ:ℝ→ℝ) (hΦ:ContDiff ℝ ∞ Φ) (hc:HasCompactSupport Φ)
    {C:ℝ} (hC:0≤C)
    (b:ℕ→ℤ→SmoothSphereTests n) (c:ℕ→ℤ→ℝ)
    (e v:ℕ→ℤ→Fin (n+2))
    (hTest:∀i j,j∈T.F.I i→IncrementComponentTest (T.F.r i j) C (b i j) (c i j))
    (hAngular:∀d:ℝ,0<d→(∀i j,j∈T.F.I i→∀q∈projectorVariable_spatialS T d i j,q∈unitSphere n→T.F.A i j q=1)→
       ProjectorVariableSpatialPair T d):
    let Q:=P.filtered (show 0<n by omega)
    let Err i j (q:V):= (T.F.chi i j q*(deriv Φ (Q.f i q)-Φ (Q.f i q)/(Q.f i q)))•
      surfaceGradient (Q.M i) (Q.f i) q
    Tendsto (fun i=>(∑j∈T.F.I i,
      (|(∫q,⟪Err i j q,incrementSurfaceWedgeTest (Q.M i) (Q.c i) (coordinateVector (e i j))
          (fun _=>coordinateVector (v i j)) (gradient (b i j).val) q⟫_ℝ∂Q.area i)|+
       |(∫q,incrementScalarDivTest (b i j).val (coordinateVector (v i j)) q*
          ⟪Err i j q,coordinateVector (e i j)⟫_ℝ∂Q.area i)|)^2)/P.σ i) atTop (𝓝 0):=by
  intro Q Err
  let m i j (q:V):=T.F.chi i j q*(deriv Φ (Q.f i q)-Φ (Q.f i q)/(Q.f i q))
  let D i:=surfaceGradient (Q.M i) (Q.f i)
  let Pmat i:=projectorVariableMatrix (Q.M i) (Q.c i)
  let Y i j:=gradient (b i j).val
  let Z (k:Fin (n+2)) i j (q:V):=projectorVariableGradientComponent (b i j).val k q•coordinateVector (v i j)
  let H i j (q:V):=incrementScalarDivTest (b i j).val (coordinateVector (v i j)) q•coordinateVector (e i j)
  have hY i j:ContDiff ℝ ∞ (Y i j):=smooth_gradient_contDiff (b i j).property
  have hZ k i j:ContDiff ℝ ∞ (Z k i j):=(projectorVariable_gradientComponent_smooth (b i j).property k).smul contDiff_const
  have hH i j:ContDiff ℝ ∞ (H i j):=(increment_scalarDivTest_smooth (b i j).property (coordinateVector (v i j))).smul contDiff_const
  obtain ⟨K,hK,hBudget⟩:=projectorVariable_inverse_test_budgets n hC
  have hB i j (hj:j∈T.F.I i):=hBudget (T.F.r i j) (T.F.scale i j hj).1 (T.F.scale i j hj).2
    (b i j) (c i j) (hTest i j hj)
  let a i j k:=∫q,Pmat i q (e i j,k)*m i j q*⟪D i q,radialTangentField (Z k i j) q⟫_ℝ∂Q.area i
  let a₀ i j:=∫q,Pmat i q (e i j,v i j)*m i j q*⟪D i q,radialTangentField (Y i j) q⟫_ℝ∂Q.area i
  let z i j:=∫q,m i j q*⟪D i q,radialTangentField (H i j) q⟫_ℝ∂Q.area i
  have ha k:Tendsto (fun i=>(∑j∈T.F.I i,(a i j k)^2)/P.σ i) atTop (𝓝 0):=
    selected_projectorVariable_actual_varying_entry T Φ hΦ hc (Z k) (hZ k) hK
      (fun i j hj=>((hB i j hj).2.1 k (v i j)).value)
      (fun i j hj=>((hB i j hj).2.1 k (v i j)).jet) (fun i j=>(e i j,k)) hAngular
  have ha₀:Tendsto (fun i=>(∑j∈T.F.I i,(a₀ i j)^2)/P.σ i) atTop (𝓝 0):=
    selected_projectorVariable_actual_varying_entry T Φ hΦ hc Y hY hK
      (fun i j hj=>(hB i j hj).1.value) (fun i j hj=>(hB i j hj).1.jet)
      (fun i j=>(e i j,v i j)) hAngular
  have hz:Tendsto (fun i=>(∑j∈T.F.I i,(z i j)^2)/P.σ i) atTop (𝓝 0):=
    (selected_projectorVariable_actual_profile_error T Φ hΦ hc H hH hK
      (fun i j hj=>((hB i j hj).2.2 (v i j) (e i j)).value)
      (fun i j hj=>((hB i j hj).2.2 (v i j) (e i j)).jet)).1
  have haSum:=projectorVariable_fixed_tensor_components T.F.I P.σ P.hσ a ha
  let W i j:=∫q,⟪Err i j q,incrementSurfaceWedgeTest (Q.M i) (Q.c i) (coordinateVector (e i j))
        (fun _=>coordinateVector (v i j)) (Y i j) q⟫_ℝ∂Q.area i
  let R i j:=∫q,incrementScalarDivTest (b i j).val (coordinateVector (v i j)) q*
        ⟪Err i j q,coordinateVector (e i j)⟫_ℝ∂Q.area i
  obtain ⟨B,hBp,hBval,L,hLip⟩:=projectorVariable_profileError_bounds hΦ hc
  have hMmem i:∀ᵐ q∂Q.area i,q∈Q.M i:=Measure.ae_smul_measure
    (ae_restrict_mem (μ:=(μHE[n]:Measure V)) (Q.hM i).1.measurableSet) _
  have hmMeas i j:Measurable (m i j):=by
    have hd':ContDiff ℝ ∞ (deriv Φ):=ContDiff.deriv' (by simpa using hΦ)
    have hd:=hd'.continuous
    exact (T.F.chi_measurable i j T.Lcpos).mul ((hd.measurable.comp (Q.hf i).continuous.measurable).sub
      ((hΦ.continuous.measurable.comp (Q.hf i).continuous.measurable).div (Q.hf i).continuous.measurable))
  have hmBound i j (hj:j∈T.F.I i):∀ᵐ q∂Q.area i,|m i j q|≤B:=by
    filter_upwards [hMmem i] with q hq
    rw [show m i j q=T.F.chi i j q*projectorVariableProfileError Φ ((Q.B i).value q) from
      (projectorVariable_actual_profile_trace T Φ i j hj q hq).symm,abs_mul,abs_of_nonneg (T.F.chi_range i j q).1]
    exact (mul_le_mul_of_nonneg_left (hBval _) (T.F.chi_range i j q).1).trans
      ((mul_le_mul_of_nonneg_right (T.F.chi_range i j q).2 hBp).trans_eq (one_mul _))
  have hPairInt i j (hj:j∈T.F.I i) {V₀:V→V} (hV₀:ContDiff ℝ ∞ V₀) (kl:Fin (n+2)×Fin (n+2)):
      Integrable (fun q=>Pmat i q kl*m i j q*⟪D i q,radialTangentField V₀ q⟫_ℝ) (Q.area i):=by
    let μ:=Q.area i
    letI:IsFiniteMeasure μ:=Q.area_finite i
    have hD:MemLp (D i) 2 μ:=(memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))).smul_measure ENNReal.ofReal_ne_top
    have hCont:=projectorVariable_radial_continuousOn_sphere hV₀
    have hMeas:=hCont.aestronglyMeasurable (μ:=μ) (isCompact_unitSphere n).measurableSet
    rw [Measure.restrict_eq_self_of_ae_mem (Q.area_ae_sphere i)] at hMeas
    have hV:MemLp (radialTangentField V₀) 2 μ:=
      (memLp_two_iff_integrable_sq_norm hMeas).2 (projectorVariable_integrable_sphere_supported hCont (Q.area_ae_sphere i))
    have hp:Measurable (fun q=>Pmat i q kl):=
      (PiLp.continuous_apply 2 (fun _:Fin (n+2)×Fin (n+2)=>ℝ) kl).measurable.comp
        (projectorVariableMatrix_measurable (Q.hM i) (Q.hc i))
    apply projector_bounded_pairing_integrable (B:=B) hD hV (hp.mul (hmMeas i j)).aestronglyMeasurable
    filter_upwards [hmBound i j hj] with q hq
    change |Pmat i q kl*m i j q|≤B
    rw [abs_mul]
    have hPb:|Pmat i q kl|≤1:=(PiLp.norm_apply_le (Pmat i q) kl).trans (projectorVariableMatrix_bound (Q.hM i) (Q.hc i) q)
    exact (mul_le_mul hPb hq (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hW i j (hj:j∈T.F.I i):W i j=(∑k:Fin (n+2),a i j k)-a₀ i j:=by
    have he:∀ᵐ q∂Q.area i,
      ⟪Err i j q,incrementSurfaceWedgeTest (Q.M i) (Q.c i) (coordinateVector (e i j))
        (fun _=>coordinateVector (v i j)) (Y i j) q⟫_ℝ=
      (∑k:Fin (n+2),Pmat i q (e i j,k)*m i j q*⟪D i q,radialTangentField (Z k i j) q⟫_ℝ)-
      Pmat i q (e i j,v i j)*m i j q*⟪D i q,radialTangentField (Y i j) q⟫_ℝ:=by
      filter_upwards [hMmem i] with q hq
      change ⟪m i j q•D i q,incrementSurfaceWedgeTest (Q.M i) (Q.c i) (coordinateVector (e i j))
        (fun _=>coordinateVector (v i j)) (gradient (b i j).val) q⟫_ℝ=_
      rw [projectorVariable_wedge_components (Q.hM i) (Q.hc i) _ _ _ hq,inner_sub_right,inner_sum]
      simp_rw [real_inner_smul_left,real_inner_smul_right]
      congr 1
      · apply Finset.sum_congr rfl
        intro k _
        change m i j q*(Pmat i q (e i j,k)*⟪D i q,radialTangentField (Z k i j) q⟫_ℝ)=_
        ring
      · change m i j q*(Pmat i q (e i j,v i j)*⟪D i q,radialTangentField (Y i j) q⟫_ℝ)=_
        ring
    unfold W
    rw [integral_congr_ae he,integral_sub (integrable_finsetSum _ (fun k _=>hPairInt i j hj (hZ k i j) (e i j,k)))
      (hPairInt i j hj (hY i j) (e i j,v i j)),integral_finsetSum _ (fun k _=>hPairInt i j hj (hZ k i j) (e i j,k))]
  have hR i j (hj:j∈T.F.I i):R i j=z i j:=by
    apply integral_congr_ae
    filter_upwards [hMmem i] with q hq
    change incrementScalarDivTest (b i j).val (coordinateVector (v i j)) q*
      ⟪m i j q•D i q,coordinateVector (e i j)⟫_ℝ=_
    rw [real_inner_smul_left,show incrementScalarDivTest (b i j).val (coordinateVector (v i j)) q*
       (m i j q*⟪D i q,coordinateVector (e i j)⟫_ℝ)=
       m i j q*(incrementScalarDivTest (b i j).val (coordinateVector (v i j)) q*⟪D i q,coordinateVector (e i j)⟫_ℝ) by ring,
      projectorVariable_scalarDiv_pair (Q.hM i) (Q.f i) (b i j).val (v i j) (e i j) hq]
  have hWlim:=projectorVariable_two_errors T.F.I P.σ P.hσ (fun i j=>∑k:Fin (n+2),a i j k) a₀ W haSum ha₀
    (fun i j hj=>by rw [hW i j hj];nlinarith only [sq_nonneg ((∑k:Fin (n+2),a i j k)+a₀ i j)])
  have hRlim:Tendsto (fun i=>(∑j∈T.F.I i,(R i j)^2)/P.σ i) atTop (𝓝 0):=by
    apply hz.congr
    intro i
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hR i j hj]
  exact projectorVariable_two_errors T.F.I P.σ P.hσ W R (fun i j=>|W i j|+|R i j|) hWlim hRlim
    (fun i j _=>by nlinarith only [sq_nonneg (|W i j|-|R i j|),sq_abs (W i j),sq_abs (R i j)])

end YauGap.Rotation
