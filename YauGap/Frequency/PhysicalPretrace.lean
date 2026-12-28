module

public import YauGap.Frequency.PhysicalPretraceGrowth

/-! # Full uncentered normalized harmonic trace in the actual finite chain -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology ENNReal InnerProductSpace

namespace YauGap.Frequency

open YauGap.Normal Resolvent Intrinsic Normalization Hodge Geometry Harmonic Limit Spectral Separation

variable {n : ℕ}

theorem normalizedFilterChain_weighted_trace_zero (hn : 0<n)
    (M : ℕ→Set (E (n+2))) (hM : ∀ i,Hypersurface (M i))
    (u : ℕ→SmoothPhysicalTrace n) (κ σ : ℕ→ℝ)
    (hκ : ∀ i,0<κ i) (hσ : ∀ i,0<σ i)
    {K : ℝ} (hK : 0≤K) (hNorm : ∀ i,Real.sqrt (κ i)*‖(u i).vec (hM i)‖≤K)
    (hDef : Tendsto (fun i=>centeredIntrinsicDefect (M i)
      (ENNReal.ofReal (κ i)•surfaceMeasure (M i)) ((n:ℝ)/2) (u i).value) atTop (𝓝 0))
    {shift : ℤ} (hs₁ : -2≤shift) (hs₂ : shift≤2)
    (η : ℕ→Measure (BesselTraceSphere (E (n+2)))) (A G : ℝ) (hA : 0≤A) (hG : 0≤G)
    (hMass : ∀ i,η i univ≤ENNReal.ofReal A)
    (hGrowth : ∀ (i:ℕ) (x:BesselTraceSphere (E (n+2))) (r:ℝ), 0 < r → r ≤ 1 → η i (ball x r) ≤ ENNReal.ofReal (G*r^n))
    (hSupp : ∀i,∀ᵐ x∂η i,x.val∈M i) :
    let k i := physicalFilter (hM i) hn (div_pos (hσ i) (hκ i)) (n+8)
      (((n:ℤ)+8+shift).toNat) (((n:ℤ)+8-shift).toNat) (u i)
    Tendsto (fun i=>∫⁻ x:BesselTraceSphere (E (n+2)),
      ENNReal.ofReal ((Real.sqrt (σ i)*(k i).value x.val)^2)∂η i) atTop (𝓝 0) := by
  let v i := (u i).scale (Real.sqrt (κ i))
  let a i := normalizedFilterChain (hM i) hn (div_pos (hσ i) (hκ i)) (v i) shift
  let r i := κ i/σ i
  have hr (i : ℕ) : 0<r i := div_pos (hκ i) (hσ i)
  have hPair (i : ℕ) (j : ℤ) (hj₁ : -((n:ℤ)+4)≤j) (hj₂ : j<(n:ℤ)+4) :
      IsNormalPair (hM i) (embed (hM i) (a i j)).val (r i • (embed (hM i) (a i (j+1))).val) :=
    normalizedFilterChain_pair (hM i) hn (hκ i) (hσ i) (v i) hs₁ hs₂ hj₁ hj₂
  have hN (i : ℕ) (j : ℤ) (hj₁ : -((n:ℤ)+4)≤j) (_hj₂ : j≤(n:ℤ)+4) :
      ‖embed (hM i) (a i j)‖≤(4:ℝ)^(n+8)*K := by
    apply (normalizedFilterChain_norm (hM i) hn _ (v i) hs₁ hs₂ hj₁).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show (v i).vec (hM i)=Real.sqrt (κ i) • (u i).vec (hM i) from SmoothPhysicalTrace.vec_scale _ _ _,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hNorm i
  have hDv : Tendsto (fun i=>B (hM i) (centeredPhysicalTest (hM i) (v i))
      (centeredPhysicalTest (hM i) (v i))) atTop (𝓝 0) := by
    apply hDef.congr
    intro i
    rw [←centeredPhysicalTest_scaled_defect (hM i) (hκ i)]
    change _=B (hM i) (centeredPhysicalTest (hM i) ((u i).scale (Real.sqrt (κ i))))
      (centeredPhysicalTest (hM i) ((u i).scale (Real.sqrt (κ i))))
    rw [centeredPhysicalTest_scale_defect,Real.sq_sqrt (hκ i).le]
  have hD (j : ℤ) : Tendsto (fun i=>B (hM i) (a i j) (a i j)) atTop (𝓝 0) := by
    apply squeeze_zero (fun i=>B_nonneg (hM i) hn _)
      (fun i=>normalizedFilterChain_defect (hM i) hn _ (v i) shift j)
    simpa only [mul_zero] using hDv.const_mul (((4:ℝ)^(n+8))^2)
  let S := BesselTraceSphere (E (n+2))
  let k i := physicalFilter (hM i) hn (div_pos (hσ i) (hκ i)) (n+8)
    (((n:ℤ)+8+shift).toNat) (((n:ℤ)+8-shift).toNat) (u i)
  let J:=((4:ℝ)^(n+8))*K
  have hJ : 0≤J:=by dsimp [J];positivity
  have hClose := normal_chain_finite_bulk_zero hn M hM r hr a hPair J hJ hN hD
  let p i := normalChainBulkJet (hM i) (r i) (a i 1)
  obtain ⟨D,hD₀,hUniform⟩:=normal_chain_bulk_jet_norm_uniform n
  let N:=Real.sqrt (D*J^2)
  have hP (i:ℕ) : ‖p i‖≤N := by
    apply Real.le_sqrt_of_sq_le
    refine (hUniform (hM i) (hr i) (a i 0) (a i 1) (hPair i 0 (by omega) (by omega))).trans ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hN i 0 (by omega) (by omega)) (hN i 1 (by omega) (by omega))
      (norm_nonneg _) hJ) hD₀.le
  let c i := Classical.choose (exists_global_sides (hM i) hn)
  have hc (i:ℕ) : GlobalSides (wall (M i)) (c i) := Classical.choose_spec (exists_global_sides (hM i) hn)
  let Q i := Classical.choice (normal_chain_physical_pair_exists (hM i) (hc i) (hr i) (a i 0) (a i 1)
    (hPair i 0 (by omega) (by omega)))
  have hOffset := normal_chain_offset_tendsto_zero hn M hM r (fun i=>a i 0) p
    (fun i=>(Q i).a) (fun i=>(Q i).v) (fun i=>(Q i).w)
    (fun i=>(Q i).ha.continuous) (fun i=>(Q i).vContinuous) (fun i=>(Q i).wContinuous)
    (fun i=>(Q i).d) (fun i=>(Q i).aRep) (fun i=>(Q i).vEq) (fun i=>(Q i).vTrace)
    (fun i=>(Q i).wRep) N hP hClose
  have hw := bessel_trace_growth_jet_tendsto_zero hn η G hG hGrowth p
    (fun i=>(Q i).w) (fun i=>(Q i).wContinuous) (fun i=>(Q i).wRep) N (Real.sqrt_nonneg _) hP hClose
  have hTrace (i:ℕ) : EqOn (Q i).v (fun x=>Real.sqrt (σ i)*(k i).value x) (M i) := by
    have he : (embed (hM i) (a i 0)).val=Real.sqrt (κ i) • (k i).vec (hM i) := by
      rw [show (embed (hM i) (a i 0)).val=
        (physicalFilter (hM i) hn (div_pos (hσ i) (hκ i)) (n+8)
        (((n:ℤ)+8+shift).toNat) (((n:ℤ)+8-shift).toNat) (v i)).vec (hM i) from by
          simpa only [a,sub_zero,add_zero] using
            normalizedFilterChain_embed (hM i) hn _ (v i) (j:=0) hs₁ hs₂ (by omega)]
      exact physicalFilter_vec_scale_input (hM i) hn _ _ _ _ (u i) _
    let b x := Real.sqrt (κ i)*(k i).value x
    have hb : ContDiff ℝ ∞ b:=contDiff_const.mul (k i).smooth
    have he' : surfaceL2 (hM i) (Q i).a (Q i).ha.continuous=surfaceL2 (hM i) b hb.continuous := by
      rw [←(Q i).aRep,he,surfaceL2_mul (hM i) (k i).smooth.continuous]
      rfl
    have hEq:=eqOn_of_surfaceL2_eq (hM i) (Q i).ha.continuous hb.continuous he'
    have hR : (Real.sqrt (r i))⁻¹*Real.sqrt (κ i)=Real.sqrt (σ i) := by
      dsimp only [r]
      rw [Real.sqrt_div (hκ i).le]
      field_simp [(Real.sqrt_pos.mpr (hκ i)).ne',(Real.sqrt_pos.mpr (hσ i)).ne']
    intro x hx
    have hVx : (Q i).v x=(Real.sqrt (r i))⁻¹*(Q i).a x := (Q i).vTrace hx
    have hAx : (Q i).a x=b x := hEq hx
    rw [hVx,hAx]
    change (Real.sqrt (r i))⁻¹*(Real.sqrt (κ i)*(k i).value x)=_
    rw [←mul_assoc,hR]
  let F i := ∫⁻ x:S,ENNReal.ofReal (((Q i).w x.val)^2)∂η i
  let E i := ENNReal.ofReal 2*F i+ENNReal.ofReal (2*((Q i).d)^2)*ENNReal.ofReal A
  have hD2 : Tendsto (fun i=>ENNReal.ofReal (2*((Q i).d)^2)) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num:2≠0),mul_zero,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal ((hOffset.pow 2).const_mul 2)
  have hE₁ : Tendsto (fun i=>ENNReal.ofReal 2*F i) atTop (𝓝 0) := by
    simpa only [mul_zero,F] using ENNReal.Tendsto.mul tendsto_const_nhds (Or.inr ENNReal.zero_ne_top) hw
      (Or.inr ENNReal.ofReal_ne_top)
  have hE₂ : Tendsto (fun i=>ENNReal.ofReal (2*((Q i).d)^2)*ENNReal.ofReal A) atTop (𝓝 0) := by
    simpa only [zero_mul] using ENNReal.Tendsto.mul hD2 (Or.inr ENNReal.ofReal_ne_top) tendsto_const_nhds
      (Or.inr ENNReal.zero_ne_top)
  have hE : Tendsto E atTop (𝓝 0) := by simpa only [E,zero_add] using hE₁.add hE₂
  have hV (i:ℕ) : (∫⁻ x:S,ENNReal.ofReal ((Real.sqrt (σ i)*(k i).value x.val)^2)∂η i)≤E i := by
    have he : ∀ᵐ x:S∂η i,ENNReal.ofReal ((Real.sqrt (σ i)*(k i).value x.val)^2)≤
        ENNReal.ofReal 2*ENNReal.ofReal (((Q i).w x.val)^2)+ENNReal.ofReal (2*((Q i).d)^2) := by
      filter_upwards [hSupp i] with x hx
      have hx' : (Q i).v x.val=Real.sqrt (σ i)*(k i).value x.val := hTrace i hx
      rw [←hx',(Q i).vEq,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
        ←ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((Q i).w x.val-(Q i).d)])
    have hMeas : Measurable (fun x:S=>ENNReal.ofReal 2*ENNReal.ofReal (((Q i).w x.val)^2)) :=
      measurable_const.mul ((((Q i).wContinuous.pow 2).measurable.comp measurable_subtypeVal).ennreal_ofReal)
    calc
      _≤∫⁻ x:S,ENNReal.ofReal 2*ENNReal.ofReal (((Q i).w x.val)^2)+
          ENNReal.ofReal (2*((Q i).d)^2)∂η i:=lintegral_mono_ae he
      _=ENNReal.ofReal 2*F i+ENNReal.ofReal (2*((Q i).d)^2)*(η i univ):=by
        have hWm : Measurable (fun x:S=>ENNReal.ofReal (((Q i).w x.val)^2)) :=
          (((Q i).wContinuous.pow 2).measurable.comp measurable_subtypeVal).ennreal_ofReal
        rw [lintegral_add_left hMeas,lintegral_const_mul _ hWm,lintegral_const]
      _≤E i:=by dsimp [E];gcongr;exact hMass i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE (.of_forall fun _=>zero_le) (.of_forall hV)

end YauGap.Frequency
