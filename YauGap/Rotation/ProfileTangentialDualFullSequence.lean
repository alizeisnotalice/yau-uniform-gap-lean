module
public import YauGap.Rotation.ProfileTangentialDualFullNorm

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Harmonic YauGap.Normalization
open YauGap.Separation YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem selected_profileFull_primal_negligible {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:2≤n){ι:Type*}
    (I:ℕ→Finset ι)(r:ℕ→ι→ℝ)(hr:∀i j,0<r i j)(hr1:∀i j,r i j≤1)
    {b D E B Vc A F R:ℝ}(hb:0<b)(htπ:∀i j,b*r i j≤π/2)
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
        ‖roundGradient (g i j∘((P.filtered (by omega)).B i).chambers s) q‖≤F/r i j)
    (U:ℕ→ι→Set V)(hU:∀i j,MeasurableSet (U i j))
    (hUχ:∀i j q,q∉U i j→χ i j q=0)
    (hRsrc:∀i j x s,0<s→s≤2*b*r i j→((P.filtered (by omega)).area i).restrict (U i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/r i j)*s^n))
    (hRout:∀i j x s,0<s→s≤2*b*r i j→((P.filtered (by omega)).area i).restrict (O i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/r i j)*s^n))
    {K:ℝ}(hK0:0≤K)
    (hWsum:∀i,(∑ j∈I i,∫ y,‖(g i j ((P.filtered (by omega)).f i y)*χ i j y)•
      surfaceGradient ((P.filtered (by omega)).M i) ((P.filtered (by omega)).f i) y‖^2∂
      ((P.filtered (by omega)).area i).restrict (U i j))≤K):
    let Q:=P.filtered (by omega)
    let W i j:=fun y=>(g i j (Q.f i y)*χ i j y)•surfaceGradient (Q.M i) (Q.f i) y
    let F i j:=profileFullPrimalScaled (Q.M i) (U i j) (P.κ i) (weight i j) (b*r i j) (k i j) (W i j)
    Tendsto (fun i=>(∑ j∈I i,∫ x,‖F i j x‖^2∂(Q.area i).restrict (O i j))/(P.σ i)^2) atTop (𝓝 0):=by
  classical
  dsimp only
  let Q:=P.filtered (by omega)
  let W i j:=fun y=>(g i j (Q.f i y)*χ i j y)•surfaceGradient (Q.M i) (Q.f i) y
  let F i j:=profileFullPrimalScaled (Q.M i) (U i j) (P.κ i) (weight i j) (b*r i j) (k i j) (W i j)
  let C₀:=2*(3*D)^2*(4*(2:ℝ)^(n-1))^2*R^2
  have hC₀:0≤C₀:=by dsimp[C₀];positivity
  have hWc (i:ℕ)(j:ι):ContinuousOn (W i j) (Q.M i):=
    ((((hg i j).comp (Q.hf i)).mul (hχ i j)).continuous.continuousOn).smul
      (continuousOn_surfaceGradient (Q.hM i).2.2.2.1 ((Q.hf i).of_le (by simp)))
  apply profile_near_far_limit (C:=C₀*K) (mul_nonneg hC₀ hK0) hb
    (fun i=>div_nonneg (Finset.sum_nonneg fun _ _=>integral_nonneg (fun _=>sq_nonneg _)) (sq_nonneg _))
  intro ε hε hε1 hεb
  let T i j:=profileFarPrimalScaled (Q.M i) univ (P.κ i) (weight i j) (b*r i j) (ε*r i j) (k i j) (W i j)
  let B₀ i:ℝ:=(∑ j∈I i,∫ x,‖T i j x‖^2∂(Q.area i).restrict (O i j))/(P.σ i)^2
  have hT:=selected_profileFar_primal_negligible_growth P hn I r hr hr1 hε hε1 hb htπ hD hE hB hVc hA hF hR hDer
    weight k hw hInt hK hKd O hO hRow hCol χ hχ hχ0 hχ1 S N hSupp hOverlap g hg L L' hL hL' hgDer hBand
  refine ⟨B₀,hT,?_⟩
  intro i
  have hBnd(j:ι):(∫ x,‖F i j x‖^2∂(Q.area i).restrict (O i j))≤
      C₀*ε^2*(P.σ i)^2*(∫ y,‖W i j y‖^2∂(Q.area i).restrict (U i j))+
      2*(∫ x,‖T i j x‖^2∂(Q.area i).restrict (O i j)):=by
    have hFC:ContDiff ℝ 1 (T i j):=profileFarPrimalScaled_intrinsic_C1 (Q.hM i) MeasurableSet.univ
      (P.hκ i).le (hw i j) (mul_pos hb (hr i j)) (htπ i j) (mul_pos hε (hr i j)) (hInt i j)
      (Q.hf i) (((hg i j).comp (Q.hf i)).mul (hχ i j))
    have hRpos:0≤R*P.σ i/r i j:=div_nonneg (mul_nonneg hR.le (P.hσ i).le) (hr i j).le
    have hRR:(2*ε*r i j)≤2*b*r i j:=by nlinarith [mul_le_mul_of_nonneg_right hεb (hr i j).le]
    have hBR:b*r i j≤2*b*r i j:=by nlinarith [mul_pos hb (hr i j)]
    have hSmax:max (b*r i j) (2*(ε*r i j))≤2*b*r i j:=max_le hBR (by linarith)
    have hh:=profileFullPrimalScaled_norm_bound (Q.hM i) (hU i j) hn (P.hκ i) (hw i j)
      (mul_pos hb (hr i j)) (htπ i j) (mul_pos hε (hr i j)) hD hRpos hRpos
      (hInt i j) (hK i j) (hWc i j)
      (fun x s hs ht=>hRsrc i j x s hs (ht.trans hSmax))
      (fun x s hs ht=>hRout i j x s hs (ht.trans (by linarith)))
      (fun y hy hU'=>by simp [W,hUχ i j y hU']) hFC
    change (∫ x,‖F i j x‖^2∂(Q.area i).restrict (O i j))≤_ at hh
    refine hh.trans_eq ?_
    change 2*(((3*D)^2*(4*(2:ℝ)^(n-1)*(ε*r i j))^2*(R*P.σ i/r i j)*(R*P.σ i/r i j))*
      (∫ y,‖W i j y‖^2∂(Q.area i).restrict (U i j)))+2*(∫ x,‖T i j x‖^2∂(Q.area i).restrict (O i j))=_
    dsimp[C₀]
    field_simp [(hr i j).ne'] <;> ring
  have hAll:(∑ j∈I i,∫ x,‖F i j x‖^2∂(Q.area i).restrict (O i j))≤
      ∑ j∈I i,(C₀*ε^2*(P.σ i)^2*(∫ y,‖W i j y‖^2∂(Q.area i).restrict (U i j))+
      2*(∫ x,‖T i j x‖^2∂(Q.area i).restrict (O i j))):=Finset.sum_le_sum (fun j _=>hBnd j)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hAll
  have hWS:(∑ j∈I i,∫ y,‖W i j y‖^2∂(Q.area i).restrict (U i j))≤K:=hWsum i
  have hh:=hAll.trans (add_le_add (mul_le_mul_of_nonneg_left hWS (by positivity :
    0≤C₀*ε^2*(P.σ i)^2)) le_rfl)
  change (∑ j∈I i,∫ x,‖F i j x‖^2∂(Q.area i).restrict (O i j))/(P.σ i)^2≤C₀*K*ε^2+2*B₀ i
  apply (div_le_iff₀ (sq_pos_of_pos (P.hσ i))).2
  refine hh.trans_eq ?_
  dsimp[B₀]
  field_simp [(P.hσ i).ne'] <;> ring

end YauGap.Rotation
