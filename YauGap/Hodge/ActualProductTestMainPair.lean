module
public import YauGap.Hodge.ActualProductTestMainPairFields

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
  YauGap.Resolvent YauGap.Normal YauGap.Frequency YauGap.Normalization YauGap.Intrinsic
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Actual §6.2 differentiated main pairing. The only remaining limits
passed into this bridge are the original two value/trace replacement
estimates. The residual, weak Poisson test, the actual product rule and
the full selected Hodge identity are derived here from their true
physical gradient budgets. -/
theorem actualProduct_selected_mainpair {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:0<n)
    (ι:ℕ→Type*)[∀i,Fintype (ι i)]
    (a bf bw:∀i,ι i→V→ℝ)(d:∀i,ι i→V→V)
    (A:∀i j,ActualProductTraceData (M (P.k i)) (a i j) (d i j))
    (ha:∀i j,∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension (a i j)) x)
    (Kf Kw:∀i,ι i→ℝ≥0)
    (hbf:∀i j,LipschitzOnWith (Kf i j) (bf i j) (unitSphere n))
    (hbw:∀i j,LipschitzOnWith (Kw i j) (bw i j) (unitSphere n))
    {C:ℝ}(hC:0≤C)
    (hTrace:∀i,P.κ i*(∫x,‖actualProductTrace (M (P.k i)) (a i) (bw i) x‖^2 ∂surfaceMeasure (M (P.k i)))≤C)
    (hValue:∀i,P.σ i*(∫x,‖actualProductForm (a i) (bw i) x‖^2 ∂sphereVolume n)≤C)
    (hExterior:∀i,P.σ i*(∫x,actualProductExteriorEnergy (a i) (bw i) x ∂sphereVolume n)≤C)
    (hResid:∀i,P.κ i*(∫x,‖actualProductTrace (M (P.k i)) (a i) (bf i) x+
      actualProductTraceOther (a i) (d i) (bf i) x‖^2∂surfaceMeasure (M (P.k i)))≤C)
    (hReplaceTrace:
      let Q:=P.filtered hn
      Tendsto (fun i=>(∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,actualProductTrace (Q.M i) (a i) (bf i) x⟫_ℝ∂Q.area i)-
        (∫x,⟪surfaceGradient (Q.M i) (Q.a i) x,actualProductTrace (Q.M i) (a i) (bw i) x⟫_ℝ∂Q.area i))
        atTop (𝓝 0))
    (hReplaceValue:
      let Q:=P.filtered hn
      Tendsto (fun i=>(∫x,Q.f i x*actualProductScalarSum (a i) (bf i) x∂Q.area i)-
        (∫x,Q.f i x*actualProductScalarSum (a i) (bw i) x∂Q.area i)) atTop (𝓝 0)):
    let Q:=P.filtered hn
    Tendsto (fun i=>(∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,actualProductTraceOther (a i) (d i) (bf i) x⟫_ℝ∂Q.area i)-
      (n:ℝ)/2*P.σ i*(∫x,⟪glueSphereRegions (Q.M i) (Q.c i)
        (roundGradient∘(Q.A i).chambers) x,actualProductFormOther (a i) (bw i) x⟫_ℝ∂sphereVolume n))
      atTop (𝓝 0):=by
  dsimp only at hReplaceTrace hReplaceValue ⊢
  let Q:=P.filtered hn
  let W(i:ℕ):V→V:=glueSphereRegions (Q.M i) (Q.c i) (roundGradient∘(Q.A i).chambers)
  let Ff(i:ℕ):V→ℝ:=actualProductScalarSum (a i) (bf i)
  let Fw(i:ℕ):V→ℝ:=actualProductScalarSum (a i) (bw i)
  let Yf(i:ℕ):V→V:=actualProductTrace (Q.M i) (a i) (bf i)
  let Yj(i:ℕ):V→V:=actualProductTrace (Q.M i) (a i) (bw i)
  let Xf(i:ℕ):V→V:=actualProductTraceOther (a i) (d i) (bf i)
  let Yw(i:ℕ):V→V:=actualProductForm (a i) (bw i)
  let Xw(i:ℕ):V→V:=actualProductFormOther (a i) (bw i)
  let Bf(i:ℕ):ActualProductTraceData (Q.M i) (Ff i) (fun x=>Yf i x+Xf i x):=Classical.choice
    (actualProduct_scalarSum_data (Q.hM i) (Q.hc i) (a i) (bf i) (d i) (A i) (ha i) (Kf i) (hbf i))
  let Bw(i:ℕ):ActualProductTraceData (Q.M i) (Fw i) (fun x=>Yj i x+actualProductTraceOther (a i) (d i) (bw i) x):=Classical.choice
    (actualProduct_scalarSum_data (Q.hM i) (Q.hc i) (a i) (bw i) (d i) (A i) (ha i) (Kw i) (hbw i))
  have hR:=actualProduct_selected_residual P hn Ff (fun i x=>Yf i x+Xf i x) Bf hC hResid
  have hH:=actualProduct_selected_hodge P hn ι a bw (fun i j=>(A i j).toActualProductWeakCoefficientData) Kw hbw
    hC hTrace hValue hExterior
  have hPo(i:ℕ):(∫x,⟪W i x,gradient (radialExtension (Fw i)) x⟫_ℝ∂sphereVolume n)=
      (P.σ i)⁻¹*(∫x,Q.f i x*Fw i x∂Q.area i):=
    actualProduct_poisson_weak (Q.hM i) (Q.hc i) (Q.ha i) (Q.hf i) (Q.A i)
      (P.hκ i).le (P.hσ i) (Q.pair i) (Bw i).toActualProductWeakCoefficientData
  -- Actual L² of the two differentiated fields ensures no undefined
  -- integrals are used in the splitting of the intrinsic or bulk pair.
  have hY(i:ℕ):MemLp (Yf i) 2 (surfaceMeasure (Q.M i))∧MemLp (Yw i) 2 (sphereVolume n):=by
    let Sf(j:ι i):=Classical.choice (actualProduct_scalar_data_sphere (Q.hM i) (Q.hc i) (bf i j) (hbf i j))
    let Sw(j:ι i):=Classical.choice (actualProduct_scalar_data_sphere (Q.hM i) (Q.hc i) (bw i j) (hbw i j))
    obtain ⟨_,_,_,η,_,hη,_,_,_⟩:=actualProduct_weak_form_approx_data (Q.hM i) (a i) (bf i)
      (fun j=>(A i j).toActualProductWeakCoefficientData) Sf
    obtain ⟨_,_,ζ,_,hζ,_,_,_,_⟩:=actualProduct_weak_form_approx_data (Q.hM i) (a i) (bw i)
      (fun j=>(A i j).toActualProductWeakCoefficientData) Sw
    exact ⟨(memLp_congr_ae hη).mp (Lp.memLp η),(memLp_congr_ae hζ).mp (Lp.memLp ζ)⟩
  have hI(i:ℕ):(∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,Yf i x+Xf i x⟫_ℝ∂Q.area i)=
      (∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,Yf i x⟫_ℝ∂Q.area i)+
      (∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,Xf i x⟫_ℝ∂Q.area i):=by
    let μ:=surfaceMeasure (Q.M i)
    have hf:MemLp (surfaceGradient (Q.M i) (Q.f i)) 2 μ:=
      memLp_surfaceGradient (Q.hM i) ((Q.hf i).of_le (by simp))
    obtain ⟨_,J,_,hJ,_,_⟩:=actualProduct_trace_strong (Q.hM i) (Bf i)
    have hd:MemLp (fun x=>Yf i x+Xf i x) 2 μ:=(memLp_congr_ae hJ).mp (Lp.memLp J)
    have hX:MemLp (Xf i) 2 μ:=(memLp_congr_ae (show (fun x=>Yf i x+Xf i x)-Yf i=ᵐ[μ] Xf i from ae_of_all _ fun x=>by simp)).mp (hd.sub (hY i).1)
    have hA:=actualProduct_memLp_inner_integrable hf (hY i).1
    have hB:=actualProduct_memLp_inner_integrable hf hX
    rw[show Q.area i=ENNReal.ofReal (P.κ i)•μ from rfl]
    simp_rw[inner_add_right]
    exact integral_add (hA.smul_measure ENNReal.ofReal_ne_top) (hB.smul_measure ENNReal.ofReal_ne_top)
  have hV(i:ℕ):(∫x,⟪W i x,gradient (radialExtension (Fw i)) x⟫_ℝ∂sphereVolume n)=
      (∫x,⟪W i x,Yw i x⟫_ℝ∂sphereVolume n)+(∫x,⟪W i x,Xw i x⟫_ℝ∂sphereVolume n):=by
    have hW:MemLp (W i) 2 (sphereVolume n):=
      (memLp_congr_ae (actual_chamber_gradient_poisson_ae (Q.hM i) (Q.hc i) (Q.ha i) (Q.hf i) (Q.A i) (Q.hσ i) (Q.pair i))).mp
        (Lp.memLp (sphereGradientVolume n (spherePoissonJet (Q.hM i) ((Q.κ i/Q.σ i)•surfaceL2 (Q.hM i) (Q.f i) (Q.hf i).continuous))))
    have he:=actualProduct_scalarSum_radial (ha i) (fun j=>actualProduct_sphereLip_radial_diff (hbw i j))
    have hZ:MemLp (fun x=>Yw i x+Xw i x) 2 (sphereVolume n):=
      (memLp_congr_ae he).mp (actualProduct_weak_radial_memLp (Bw i).toActualProductWeakCoefficientData)
    have hX:MemLp (Xw i) 2 (sphereVolume n):=(memLp_congr_ae (show (fun x=>Yw i x+Xw i x)-Yw i=ᵐ[sphereVolume n] Xw i from ae_of_all _ fun x=>by simp)).mp (hZ.sub (hY i).2)
    rw[integral_congr_ae (he.mono (fun x hx=>congrArg (fun v=>⟪W i x,v⟫_ℝ) hx))]
    simp_rw[inner_add_right]
    exact integral_add (actualProduct_memLp_inner_integrable hW (hY i).2) (actualProduct_memLp_inner_integrable hW hX)
  let ℓ:ℝ:=(n:ℝ)/2
  let XF(i:ℕ):ℝ:=∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,Xf i x⟫_ℝ∂Q.area i
  let YF(i:ℕ):ℝ:=∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,Yf i x⟫_ℝ∂Q.area i
  let YJ(i:ℕ):ℝ:=∫x,⟪surfaceGradient (Q.M i) (Q.a i) x,Yj i x⟫_ℝ∂Q.area i
  let XW(i:ℕ):ℝ:=∫x,⟪W i x,Xw i x⟫_ℝ∂sphereVolume n
  let YW(i:ℕ):ℝ:=∫x,⟪W i x,Yw i x⟫_ℝ∂sphereVolume n
  let SF(i:ℕ):ℝ:=∫x,Q.f i x*Ff i x∂Q.area i
  let SW(i:ℕ):ℝ:=∫x,Q.f i x*Fw i x∂Q.area i
  have hR':Tendsto (fun i=>YF i+XF i-ℓ*SF i) atTop (𝓝 0):=by
    apply hR.congr
    intro i
    change (∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,Yf i x+Xf i x⟫_ℝ∂Q.area i)-ℓ*SF i=_
    rw[hI]
  have hH':Tendsto (fun i=>YJ i-ℓ*P.σ i*YW i) atTop (𝓝 0):=hH
  have hTR:Tendsto (fun i=>YF i-YJ i) atTop (𝓝 0):=hReplaceTrace
  have hVR:Tendsto (fun i=>SF i-SW i) atTop (𝓝 0):=hReplaceValue
  have hP'(i:ℕ):SW i=P.σ i*(YW i+XW i):=by
    have he:=hPo i
    rw[hV] at he
    change YW i+XW i=(P.σ i)⁻¹*SW i at he
    calc
      SW i=P.σ i*((P.σ i)⁻¹*SW i):=by field_simp[(P.hσ i).ne']
      _=_:=by rw[←he]
  have h:=((hR'.sub hTR).sub hH').add (hVR.const_mul ℓ)
  simp only[sub_zero,mul_zero,zero_add] at h
  apply h.congr
  intro i
  change YF i+XF i-ℓ*SF i-(YF i-YJ i)-(YJ i-ℓ*P.σ i*YW i)+ℓ*(SF i-SW i)=XF i-ℓ*P.σ i*XW i
  rw[hP']
  ring

end YauGap.Hodge
