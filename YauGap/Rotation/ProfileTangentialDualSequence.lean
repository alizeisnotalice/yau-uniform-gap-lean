module
public import YauGap.Rotation.ProfileTangentialDualMajorant

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Harmonic YauGap.Normalization
open YauGap.Separation YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- The actual source gradient lies in the round tangent plane, hence it
sees precisely the same pairing against an ambient vector and its
radial round tangent representative. -/
theorem profileTangential_gradient_radial_pair {M:Set V}(hM:Hypersurface M)
    {q:V}(hq:q∈M)(f:V→ℝ)(Y:V→V):
    ⟪surfaceGradient M f q,radialTangentField Y q⟫_ℝ=⟪surfaceGradient M f q,Y q⟫_ℝ:=by
  rw [radialTangentField,radialRetraction_eq_self_of_norm_eq_one (hM.2.2.1 q hq),roundProjection]
  have hz:⟪surfaceGradient M f q,q⟫_ℝ=0:=by
    unfold surfaceGradient
    rw [projectedRegular_surfaceTangent_self_adjoint hM hq,surfaceDivergence_tangent_position hM hq,inner_zero_right]
  rw [inner_sub_right,real_inner_smul_right,hz,mul_zero,sub_zero]

/-- Uniform finite-family far signed-kernel cancellation on the actual
selected sequence. It is quantified over arbitrary C¹ surface unit tests,
with the same physical area, f, and harmonic extension V in every slot.
The only multiplier bound is on the support of the actual cutoff. -/
theorem selected_profileFar_dual_negligible {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:2≤n){ι:Type*}
    (I:ℕ→Finset ι)(r:ℕ→ι→ℝ)(hr:∀i j,0<r i j)(hr1:∀i j,r i j≤1)
    {ε b D E B Vc A F:ℝ}(hε:0<ε)(hε1:ε≤1)(hb:0<b)(htπ:∀i j,b*r i j≤π/2)
    (hD:0≤D)(hE:0≤E)(hB:0≤B)(hVc:0≤Vc)(hA:0≤A)(hF:0≤F)
    (hDer:∀ s,|deriv Real.smoothTransition s|≤B)
    (weight:ℕ→ι→ℝ)(k:ℕ→ι→ℝ→ℝ)(hw:∀i j,0<weight i j)
    (hInt:∀i j,IntegrableOn (fun a=>k i j a*(weight i j*Real.sin a^n)) (Icc 0 (b*r i j)))
    (hK:∀i j l,l∈Ioo 0 (b*r i j)→|radialCompactGreen n (weight i j) (b*r i j) (k i j) l|≤D*l^(1-(n:ℝ)))
    (hKd:∀i j l,l∈Ioo 0 (b*r i j)→|deriv (radialCompactGreen n (weight i j) (b*r i j) (k i j)) l|≤E/l^n)
    (O:ℕ→ι→Set V)(hO:∀i j,MeasurableSet (O i j))
    (Z:ℕ→ι→V→V)(hZ:∀i j,ContDiff ℝ 1 (Z i j))
    (hZunit:∀i j,(∫ x,‖Z i j x‖^2∂((P.filtered (by omega)).area i).restrict (O i j))≤1)
    (hRow:∀i j y,(((P.filtered (by omega)).area i).restrict (O i j)) (ball y (b*r i j))≤
      ENNReal.ofReal ((P.σ i/r i j)*(b*r i j)^n))
    (hCol:∀i j x,sphereVolume n (ball x (b*r i j))≤ENNReal.ofReal (Vc*(b*r i j)^(n+1)))
    (χ:ℕ→ι→V→ℝ)(hχ:∀i j,ContDiff ℝ ∞ (χ i j))
    (hχ0:∀i j q,q∈unitSphere n→|χ i j q|≤A)
    (hχ1:∀i j q,q∈unitSphere n→‖roundGradient (χ i j) q‖≤A/r i j)
    (S:ℕ→ι→Set V)(N:ℕ)(hSupp:∀i j,j∈I i→tsupport (χ i j)⊆S i j)
    (hOverlap:∀i q,q∈unitSphere n→((I i).filter fun j=>q∈S i j).card≤N)
    (g:ℕ→ι→ℝ→ℝ)(hg:∀i j,ContDiff ℝ ∞ (g i j))
    (L L':ℕ→ι→ℝ≥0)(hL:∀i j,LipschitzWith (L i j) (g i j))
    (hL':∀i j,LipschitzWith (L' i j) (deriv (g i j)))(hgDer:∀i j t,‖deriv (g i j) t‖≤(L i j:ℝ))
    (hBand:∀ i j s q,q∈region ((P.filtered (by omega)).M i) ((P.filtered (by omega)).c i) s→
      q∈tsupport (χ i j)→
        |g i j (((P.filtered (by omega)).B i).chambers s q)|≤F ∧
        ‖roundGradient (g i j∘((P.filtered (by omega)).B i).chambers s) q‖≤F/r i j):
    let Q:=P.filtered (by omega)
    let Y i j:=profileFarDualTestScaled (Q.M i) (O i j) (P.κ i) (weight i j)
      (b*r i j) (ε*r i j) (k i j) (Z i j)
    Tendsto (fun i=>(∑ j∈I i,(∫ q,(g i j (Q.f i q)*χ i j q)*
      ⟪surfaceGradient (Q.M i) (Q.f i) q,Y i j q⟫_ℝ∂Q.area i)^2)/(P.σ i)^2) atTop (𝓝 0):=by
  classical
  dsimp only
  let Q:=P.filtered (by omega)
  let Y i j:=profileFarDualTestScaled (Q.M i) (O i j) (P.κ i) (weight i j) (b*r i j) (ε*r i j) (k i j) (Z i j)
  let W i j:=profileNormalizedDual (P.σ i) (χ i j) (Y i j)
  let G i j:=profileNormalizedMajorant (P.σ i) (r i j) A F (Y i j)
  let A₀:=3*D/ε^(n-1)
  let C₀:=(3*(2*B*D+E)+4*D)/ε^n
  let R₀:=Vc*b^(2*n+1)
  let U₀:=4*A₀^2*R₀
  let U₁:=(n+2:ℝ)^2*(4*C₀+2*A₀)^2*R₀
  have hU₀:0≤U₀:=by dsimp[U₀,R₀];positivity
  have hU₁:0≤U₁:=by dsimp[U₁,R₀];positivity
  have hBudget (i:ℕ)(j:ι):ContDiff ℝ 1 (Y i j) ∧
      (∫ q,‖radialTangentField (Y i j) q‖^2∂sphereVolume n)≤U₀*P.σ i*(r i j)^2 ∧
      (∫ q,covariantEnergy (Y i j) q∂sphereVolume n)≤U₁*P.σ i:=by
    exact profileFarDualTest_scaled_measure_budget (Q.hM i) (hO i j) hn (P.hκ i) (hw i j) (hr i j)
      (hr1 i j) hε hε1 hb (htπ i j) hD hE hB (P.hσ i) hVc (hInt i j) (hK i j) (hKd i j) hDer
      (hZ i j) (hZunit i j) (hRow i j) (hCol i j)
  have hW(i:ℕ)(j:ι):ContDiff ℝ 1 (W i j):=profileNormalizedDual_C1 (hχ i j) (hBudget i j).1 _
  have hWS(i:ℕ)(j:ι)(hj:j∈I i):tsupport (W i j)⊆S i j:=
    (profileNormalizedDual_support _ _ _).trans (hSupp i j hj)
  have hGi(i:ℕ)(j:ι):Integrable (G i j) (sphereVolume n):=
    profileNormalizedMajorant_integrable (hBudget i j).1 _ _ _ _
  let K₀:=12*F^2*A^2*(2*U₀+U₁)
  have hK₀:0≤K₀:=by dsimp[K₀];positivity
  have hGb(i:ℕ)(j:ι)(hj:j∈I i):(∫ q,G i j q∂sphereVolume n)≤K₀:=
    profileNormalizedMajorant_integral_bound (hBudget i j).1 (P.hσ i) (hr i j) (hr1 i j)
      hA hF hU₀ hU₁ (hBudget i j).2.1 (hBudget i j).2.2
  have hMajor:∀i j s,∀ᵐ q∂sideMeasure (region (Q.M i) (Q.c i) s),
      4*((g i j ((Q.B i).chambers s q))^2*‖oneFormJetRep (W i j) q‖^2+
        ‖roundGradient (g i j∘(Q.B i).chambers s) q‖^2*‖radialTangentField (W i j) q‖^2)≤G i j q:=by
    intro i j s
    filter_upwards [ae_restrict_mem ((Q.hc i).region_measurable (Q.hM i) s)] with q hq
    have hqS:q∈unitSphere n:=by rw [unitSphere_eq_sphere];exact (region_subset (Q.M i) (Q.c i) s hq).1
    have hq1:‖q‖=1:=hqS
    by_cases hC:q∈tsupport (χ i j)
    · obtain ⟨hval,hgrad⟩:=hBand i j s q hq hC
      have h:=profileNormalizedMajorant_pointwise (hχ i j) (hBudget i j).1 (P.hσ i) (hr i j) hA hF
        hq1 (hχ0 i j q hqS) (hχ1 i j q hqS) hval
        (G:=‖roundGradient (g i j∘(Q.B i).chambers s) q‖)
        (by rw [abs_of_nonneg (norm_nonneg _)];exact hgrad)
      exact h
    · have hOff:q∉tsupport (W i j):=fun hh=>hC (profileNormalizedDual_support _ _ _ hh)
      have hJet:=projectorVariable_jet_zero_off_support hq1 hOff
      have hVal:radialTangentField (W i j) q=0:=by
        have hh:=congrArg (WithLp.fstL 2 ℝ V (CovariantTensor n)) hJet
        exact hh
      rw [hJet,hVal,norm_zero,norm_zero]
      simp only [zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero]
      dsimp[G,profileNormalizedMajorant]
      have hpos:= (P.hσ i).le
      positivity
  have hT:=selected_projectorVariable_C1_harmonic_comp_finite P (by omega) I W g hW hg L L' hL hL' hgDer
    S N hWS hOverlap G hGi hK₀ hGb hMajor
  have hEq (i:ℕ)(j:ι):
      (∫ q,g i j (Q.f i q)*⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (W i j) q⟫_ℝ∂Q.area i)=
      (Real.sqrt (P.σ i))⁻¹*(∫ q,(g i j (Q.f i q)*χ i j q)*
      ⟪surfaceGradient (Q.M i) (Q.f i) q,Y i j q⟫_ℝ∂Q.area i):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    have hMe:∀ᵐ q∂Q.area i,q∈Q.M i:=Measure.ae_smul_measure
      (ae_restrict_mem (μ:=(μHE[n]:Measure V)) (Q.hM i).1.measurableSet) _
    filter_upwards [hMe] with q hq
    rw [profileTangential_gradient_radial_pair (Q.hM i) hq]
    unfold W profileNormalizedDual
    rw [real_inner_smul_right]
    ring
  change Tendsto (fun i=>(∑ j∈I i,(∫ q,g i j (Q.f i q)*
    ⟪surfaceGradient (Q.M i) (Q.f i) q,radialTangentField (W i j) q⟫_ℝ∂Q.area i)^2)/P.σ i) atTop (𝓝 0) at hT
  simp_rw [hEq,mul_pow,inv_pow]
    at hT
  have hS (i:ℕ): (Real.sqrt (P.σ i))^2=P.σ i:=Real.sq_sqrt (P.hσ i).le
  simp_rw [hS,←Finset.mul_sum] at hT
  convert hT using 1
  funext i
  change (∑ j∈I i,(∫ q,(g i j (Q.f i q)*χ i j q)*
      ⟪surfaceGradient (Q.M i) (Q.f i) q,Y i j q⟫_ℝ∂Q.area i)^2)/(P.σ i)^2=
    ((P.σ i)⁻¹*(∑ j∈I i,(∫ q,(g i j (Q.f i q)*χ i j q)*
      ⟪surfaceGradient (Q.M i) (Q.f i) q,Y i j q⟫_ℝ∂Q.area i)^2))/P.σ i
  field_simp [(P.hσ i).ne'] <;> ring

end YauGap.Rotation
