module
public import YauGap.Rotation.ProfileTangentialDualLipFarApprox

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Harmonic YauGap.Normalization
open YauGap.Separation YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem selected_profileFar_primal_negligible_lip {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:2≤n){ι:Type*}
    (I:ℕ→Finset ι)(r:ℕ→ι→ℝ)(hr:∀i j,0<r i j)(hr1:∀i j,r i j≤1)
    {ε b D E B Vc A F R:ℝ}(hε:0<ε)(hε1:ε≤1)(hb:0<b)(htπ:∀i j,b*r i j≤π/2)
    (hD:0≤D)(hE:0≤E)(hB:0≤B)(hVc:0≤Vc)(hA:0≤A)(hF:0≤F)
    (hR:0<R)(hDer:∀ s,|deriv Real.smoothTransition s|≤B)
    (weight:ℕ→ι→ℝ)(k:ℕ→ι→ℝ→ℝ)(hw:∀i j,0<weight i j)
    (hInt:∀i j,IntegrableOn (fun a=>k i j a*(weight i j*Real.sin a^n)) (Icc 0 (b*r i j)))
    (hK:∀i j l,l∈Ioo 0 (b*r i j)→|radialCompactGreen n (weight i j) (b*r i j) (k i j) l|≤D*l^(1-(n:ℝ)))
    (hKd:∀i j l,l∈Ioo 0 (b*r i j)→|deriv (radialCompactGreen n (weight i j) (b*r i j) (k i j)) l|≤E/l^n)
    (O:ℕ→ι→Set V)(hO:∀i j,MeasurableSet (O i j))
    (hRow:∀i j y,(((P.filtered (by omega)).area i).restrict (O i j)) (ball y (b*r i j))≤
      ENNReal.ofReal (((R*P.σ i)/r i j)*(b*r i j)^n))
    (hCol:∀i j x,sphereVolume n (ball x (b*r i j))≤ENNReal.ofReal (Vc*(b*r i j)^(n+1)))
    (χ:ℕ→ι→V→ℝ)(hχ:∀i j,LipschitzOnWith (⟨A/r i j,div_nonneg hA (hr i j).le⟩:ℝ≥0) (χ i j) (unitSphere n))
    (hχ0:∀i j q,q∈unitSphere n→|χ i j q|≤A)
    (S:ℕ→ι→Set V)(N:ℕ)(hS:∀i j,IsOpen (S i j))(hSupp:∀i j,closure {x∈unitSphere n|χ i j x≠0}⊆S i j)
    (hOverlap:∀i q,q∈unitSphere n→((I i).filter fun j=>q∈S i j).card≤N)
    (g:ℕ→ι→ℝ→ℝ)(hg:∀i j,ContDiff ℝ ∞ (g i j))
    (L L':ℕ→ι→ℝ≥0)(hL:∀i j,LipschitzWith (L i j) (g i j))
    (hL':∀i j,LipschitzWith (L' i j) (deriv (g i j)))(hgDer:∀i j t,‖deriv (g i j) t‖≤(L i j:ℝ))
    (hBand:∀ i j s q,q∈region ((P.filtered (by omega)).M i) ((P.filtered (by omega)).c i) s→
      q∈S i j→
        |g i j (((P.filtered (by omega)).B i).chambers s q)|≤F ∧
        ‖roundGradient (g i j∘((P.filtered (by omega)).B i).chambers s) q‖≤F/r i j):
    let Q:=P.filtered (by omega)
    let W i j:=fun y=>(g i j (Q.f i y)*χ i j y)•surfaceGradient (Q.M i) (Q.f i) y
    let F i j:=profileFarPrimalScaled (Q.M i) univ (P.κ i) (weight i j) (b*r i j) (ε*r i j) (k i j) (W i j)
    Tendsto (fun i=>(∑ j∈I i,∫ x,‖F i j x‖^2∂(Q.area i).restrict (O i j))/(P.σ i)^2) atTop (𝓝 0):=by
  classical
  dsimp only
  let Q:=P.filtered (by omega)
  let V₀ i j:=fun y=>g i j (Q.f i y)•surfaceGradient (Q.M i) (Q.f i) y
  have hVc₀ i j:ContinuousOn (V₀ i j) (Q.M i):=
    (((hg i j).continuous.comp (Q.hf i).continuous).continuousOn).smul
      (continuousOn_surfaceGradient (Q.hM i).2.2.2.1 ((Q.hf i).of_le (by simp)))
  choose C₀ hC₀ hCA using fun i j=>profileFarPrimal_uniform_coefficient
    (O:=O i j) (Q.hM i) (P.hκ i).le (hw i j) (mul_pos hb (hr i j)) (htπ i j)
    (mul_pos hε (hr i j)) (hInt i j) (hVc₀ i j)
  let e i j:ℝ:=P.σ i/(((i:ℝ)+1)*((I i).card+1)*(C₀ i j+1))
  have hE0 i j:0<e i j:=by dsimp[e];have :=P.hσ i;have :=hC₀ i j;positivity
  choose u hu huSupp huErr huVal huDer using fun i j=>profileLip_smooth_mask_approx
    (χ i j) (hχ i j) (hS i j) (hSupp i j) hA (hχ0 i j) (hE0 i j)
  have huRound(i:ℕ)(j:ι)(q:V)(hq:q∈unitSphere n):‖roundGradient (u i j) q‖≤(2*(A+1))/r i j:=by
    unfold roundGradient
    refine (projectorVariable_roundProjection_norm (show ‖q‖=1 from hq) _).trans ?_
    rw [gradient,LinearIsometryEquiv.norm_map]
    refine (mul_le_mul_of_nonneg_left (huDer i j q hq) (by norm_num : 0≤(2:ℝ))).trans ?_
    change 2*(A/r i j+1)≤_
    apply (le_div_iff₀ (hr i j)).2
    field_simp [(hr i j).ne']
    linarith [hr1 i j]
  have hTu:=selected_profileFar_primal_negligible_growth P hn I r hr hr1 hε hε1 hb htπ hD hE hB hVc
    (show 0≤2*(A+1) by positivity) hF hR hDer weight k hw hInt hK hKd O hO hRow hCol u hu
    (fun i j q hq=>(huVal i j q hq).trans (by linarith)) huRound S N
    (fun i j _=>huSupp i j) hOverlap g hg L L' hL hL' hgDer
    (fun i j s q hq hSu=>hBand i j s q hq (huSupp i j hSu))
  let F i j:=profileFarPrimalScaled (Q.M i) univ (P.κ i) (weight i j) (b*r i j) (ε*r i j) (k i j)
    (fun y=>(g i j (Q.f i y)*χ i j y)•surfaceGradient (Q.M i) (Q.f i) y)
  let F' i j:=profileFarPrimalScaled (Q.M i) univ (P.κ i) (weight i j) (b*r i j) (ε*r i j) (k i j)
    (fun y=>(g i j (Q.f i y)*u i j y)•surfaceGradient (Q.M i) (Q.f i) y)
  have hBnd(i:ℕ)(j:ι):(∫ x,‖F i j x‖^2∂(Q.area i).restrict (O i j))≤
      2*(∫ x,‖F' i j x‖^2∂(Q.area i).restrict (O i j))+2*C₀ i j*(e i j)^2:=by
    have hCχ:ContinuousOn (χ i j) (Q.M i):=(hχ i j).continuousOn.mono (fun y hy=>(Q.hM i).2.2.1 y hy)
    have hh:=hCA i j (χ i j) (u i j) hCχ (hu i j).continuous.continuousOn (e i j) (hE0 i j).le
      (fun y hy=>by rw [abs_sub_comm];exact huErr i j y ((Q.hM i).2.2.1 y hy))
    dsimp[V₀] at hh
    simp_rw [smul_smul,mul_comm (χ i j _),mul_comm (u i j _)] at hh
    exact hh
  have hEbound(i:ℕ)(j:ι):C₀ i j*(e i j)^2≤(P.σ i)^2/(((i:ℝ)+1)^2*((I i).card+1)^2):=by
    have hC1:0<C₀ i j+1:=by linarith [hC₀ i j]
    have he:0≤C₀ i j/(C₀ i j+1)^2:=div_nonneg (hC₀ i j) (sq_nonneg _)
    have hle:C₀ i j/(C₀ i j+1)^2≤1:=by
      apply (div_le_one (sq_pos_of_pos hC1)).2
      nlinarith [hC₀ i j,sq_nonneg (C₀ i j)]
    have h:=mul_le_mul_of_nonneg_right hle (show 0≤(P.σ i)^2/(((i:ℝ)+1)^2*((I i).card+1)^2) by positivity)
    refine le_trans ?_ (h.trans_eq (one_mul _))
    dsimp[e]
    apply le_of_eq
    field_simp [hC1.ne'] <;> ring
  have hSum(i:ℕ):(∑ j∈I i,∫ x,‖F i j x‖^2∂(Q.area i).restrict (O i j))/(P.σ i)^2≤
      2*((∑ j∈I i,∫ x,‖F' i j x‖^2∂(Q.area i).restrict (O i j))/(P.σ i)^2)+2/((i:ℝ)+1)^2:=by
    have hAll:(∑ j∈I i,∫ x,‖F i j x‖^2∂(Q.area i).restrict (O i j))≤
      ∑ j∈I i,(2*(∫ x,‖F' i j x‖^2∂(Q.area i).restrict (O i j))+2*(C₀ i j*(e i j)^2)):=by
      apply Finset.sum_le_sum
      intro j _
      exact (hBnd i j).trans_eq (by ring)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hAll
    have hErrSum:(∑ j∈I i,C₀ i j*(e i j)^2)≤(P.σ i)^2/((i:ℝ)+1)^2:=by
      calc
        _≤∑ _j∈I i,(P.σ i)^2/(((i:ℝ)+1)^2*((I i).card+1)^2):=Finset.sum_le_sum (fun j _=>hEbound i j)
        _=(I i).card*((P.σ i)^2/(((i:ℝ)+1)^2*((I i).card+1)^2)):=by rw [Finset.sum_const,nsmul_eq_mul]
        _≤_:=by
          have hC:((I i).card:ℝ)≤((I i).card+1)^2:=by nlinarith [Nat.cast_nonneg (α:=ℝ) (I i).card,sq_nonneg ((I i).card:ℝ)]
          have hD:0<((I i).card+1:ℝ)^2:=by positivity
          have hLe:((I i).card:ℝ)/((I i).card+1)^2≤1:=(div_le_one hD).2 hC
          have h:=mul_le_mul_of_nonneg_right hLe (by positivity : 0≤(P.σ i)^2/((i:ℝ)+1)^2)
          refine le_trans ?_ (h.trans_eq (one_mul _))
          apply le_of_eq
          field_simp <;> ring
    apply (div_le_iff₀ (sq_pos_of_pos (P.hσ i))).2
    refine (hAll.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hErrSum (by norm_num)))).trans_eq ?_
    field_simp [(P.hσ i).ne'] <;> ring
  have hInv:Tendsto (fun i:ℕ=>(1:ℝ)/((i:ℝ)+1)) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hDecay:Tendsto (fun i:ℕ=>2/((i:ℝ)+1)^2) atTop (𝓝 0):=by
    have h:= (hInv.pow 2).const_mul (2:ℝ)
    simpa only [div_pow,one_pow,mul_one_div,zero_pow (by decide : (2:ℕ)≠0),mul_zero] using h
  have hTu':Tendsto (fun i=>(∑ j∈I i,∫ x,‖F' i j x‖^2∂(Q.area i).restrict (O i j))/(P.σ i)^2) atTop (𝓝 0):=hTu
  apply squeeze_zero (fun i=>div_nonneg (Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _) (sq_nonneg _)) hSum
  simpa only [mul_zero,zero_add] using (hTu'.const_mul 2).add hDecay

end YauGap.Rotation
