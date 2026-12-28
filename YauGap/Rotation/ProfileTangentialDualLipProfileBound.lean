module
public import YauGap.Rotation.ProfileTangentialDualLipIntegrable

@[expose] public noncomputable section
open MeasureTheory Set Filter Function Metric Real
open YauGap.Geometry YauGap.Hodge YauGap.Sampling YauGap.Harmonic YauGap.Normalization
open YauGap.Separation YauGap.Limit
open scoped Topology ContDiff InnerProductSpace ENNReal NNReal Classical
namespace YauGap.Rotation
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem selected_profileLipTangent_leading_bound {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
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
    (χ:ℕ→ι→V→ℝ)(hχ:∀i j,LipschitzOnWith (⟨A/r i j,div_nonneg hA (hr i j).le⟩:ℝ≥0) (χ i j) (unitSphere n))
    (hχm:∀i j,Measurable (χ i j))(hχpos:∀i j q,0≤χ i j q)
    (hχ0:∀i j q,q∈unitSphere n→|χ i j q|≤A)
    (S:ℕ→ι→Set V)(N:ℕ)(hS:∀i j,IsOpen (S i j))(hSupp:∀i j,closure {x∈unitSphere n|χ i j x≠0}⊆S i j)
    (hOverlap:∀i q,q∈unitSphere n→((I i).filter fun j=>q∈S i j).card≤N)
    (Φ:ℕ→ι→ℝ→ℝ)(hΦ:∀i j,ContDiff ℝ ∞ (Φ i j))
    (L L':ℕ→ι→ℝ≥0)(hL:∀i j,LipschitzWith (L i j) (deriv (Φ i j)))
    (hL':∀i j,LipschitzWith (L' i j) (deriv (deriv (Φ i j))))(hgDer:∀i j t,‖deriv (deriv (Φ i j)) t‖≤(L i j:ℝ))
    (hBand:∀ i j s q,q∈region ((P.filtered (by omega)).M i) ((P.filtered (by omega)).c i) s→
      q∈S i j→
        |deriv (Φ i j) (((P.filtered (by omega)).B i).chambers s q)|≤F ∧
        ‖roundGradient (deriv (Φ i j)∘((P.filtered (by omega)).B i).chambers s) q‖≤F/r i j)
    (U:ℕ→ι→Set V)(hU:∀i j,MeasurableSet (U i j))
    (hUχ:∀i j q,q∉U i j→χ i j q=0)
    (hRsrc:∀i j x s,0<s→s≤2*b*r i j→((P.filtered (by omega)).area i).restrict (U i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/r i j)*s^n))
    (hRout:∀i j x s,0<s→s≤2*b*r i j→((P.filtered (by omega)).area i).restrict (O i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/r i j)*s^n))
    {K:ℝ}(hK0:0≤K)
    (hWsum:∀i,(∑ j∈I i,∫ y,‖(deriv (Φ i j) ((P.filtered (by omega)).f i y)*χ i j y)•
      surfaceGradient ((P.filtered (by omega)).M i) ((P.filtered (by omega)).f i) y‖^2∂
      ((P.filtered (by omega)).area i).restrict (U i j))≤K)
    {K₀ K₁:ℝ}(hK₀:0≤K₀)(hK₁:0≤K₁)
    (hGsum:∀i,(∑ j∈I i,∫ y,‖χ i j y*Φ i j ((P.filtered (by omega)).f i y)‖^2∂
      ((P.filtered (by omega)).area i).restrict (U i j))≤K₀)
    (hUsum:∀i,(∑ j∈I i,∫ y,‖Φ i j ((P.filtered (by omega)).f i y)•
      intrinsicTraceGradient ((P.filtered (by omega)).M i) (χ i j) y‖^2∂
      ((P.filtered (by omega)).area i).restrict (U i j))≤K₁):
    let Q:=P.filtered (by omega)
    let G i j:=fun y=>χ i j y*Φ i j (Q.f i y)
    let C₀:=3*(((3*(n:ℝ)+3)*D)^2*(2*(2:ℝ)^(n-1))^2*R^2)*K₀+
      3*((3*D)^2*(4*(2:ℝ)^(n-1))^2*R^2)*K₁
    ∃ a:ℕ→ℝ,(∀i,0≤a i)∧Tendsto a atTop (𝓝 0)∧∀i,
      (∑ j∈I i,∫ x,‖P.κ i•actualCompactLipTangent (Q.M i) (weight i j) (b*r i j) (k i j) (G i j) (intrinsicTraceGradient (Q.M i) (G i j)) x‖^2∂
        (Q.area i).restrict (O i j))≤(C₀*b^2+3*a i)*(P.σ i)^2:=by
  classical
  dsimp only
  let Q:=P.filtered (by omega)
  let G i j:=fun y=>χ i j y*Φ i j (Q.f i y)
  let A i j:=fun y=>Φ i j (Q.f i y)•intrinsicTraceGradient (Q.M i) (χ i j) y
  let W i j:=fun y=>(deriv (Φ i j) (Q.f i y)*χ i j y)•surfaceGradient (Q.M i) (Q.f i) y
  let T i j:=profileFullPrimalScaled (Q.M i) (U i j) (P.κ i) (weight i j) (b*r i j) (k i j) (W i j)
  let a i:ℝ:=(∑ j∈I i,∫ x,‖T i j x‖^2∂(Q.area i).restrict (O i j))/(P.σ i)^2
  have hg:∀i j,ContDiff ℝ ∞ (deriv (Φ i j)):=fun i j=>ContDiff.deriv' (by simpa using hΦ i j)
  have ht:=selected_profileFull_primal_negligible_lip P hn I r hr hr1 hb htπ hD hE hB hVc hA hF hR hDer
    weight k hw hInt hK hKd O hO hRow hCol χ hχ hχ0 S N hS hSupp hOverlap
    (fun i j=>deriv (Φ i j)) hg L L' hL hL' hgDer hBand U hU hUχ hRsrc hRout hK0 hWsum
  refine ⟨a,fun i=>div_nonneg (Finset.sum_nonneg fun _ _=>integral_nonneg (fun _=>sq_nonneg _)) (sq_nonneg _),ht,?_⟩
  intro i
  let Cg:=3*(((3*(n:ℝ)+3)*D)^2*(2*(2:ℝ)^(n-1))^2*R^2)
  let Ca:=3*((3*D)^2*(4*(2:ℝ)^(n-1))^2*R^2)
  have hCg:0≤Cg:=by dsimp[Cg];positivity
  have hCa:0≤Ca:=by dsimp[Ca];positivity
  have hBound (j:ι):(∫ x,‖P.κ i•actualCompactLipTangent (Q.M i) (weight i j) (b*r i j) (k i j) (G i j) (intrinsicTraceGradient (Q.M i) (G i j)) x‖^2∂
      (Q.area i).restrict (O i j))≤
      Cg*b^2*(P.σ i)^2*(∫ y,‖G i j y‖^2∂(Q.area i).restrict (U i j))+
      Ca*b^2*(P.σ i)^2*(∫ y,‖A i j y‖^2∂(Q.area i).restrict (U i j))+
      3*(∫ x,‖T i j x‖^2∂(Q.area i).restrict (O i j)):=by
    have hRpos:0≤R*P.σ i/r i j:=div_nonneg (mul_nonneg hR.le (P.hσ i).le) (hr i j).le
    have hRes:=(profileLipTangentScaled_integrable_bound (Q.hM i) hn (P.hκ i) (hw i j) (mul_pos hb (hr i j)) (htπ i j)
      hD hRpos hRpos (hInt i j) (hK i j) (hχ i j) (hχm i j) (hχpos i j) (Q.hf i)
      (hΦ i j) (hU i j)
      (fun y hy hU'=>hUχ i j y hU')
      (fun x s hs ht=>hRsrc i j x s hs (by linarith))
      (fun x s hs ht=>hRout i j x s hs (by linarith))).2.2
    dsimp only at hRes
    simp_rw [mul_comm (χ i j _) (deriv (Φ i j) _)] at hRes
    refine hRes.trans_eq ?_
    change 3*((((3*(n:ℝ)+3)*D)^2*(2*(2:ℝ)^(n-1)*(b*r i j))^2*(R*P.σ i/r i j)*(R*P.σ i/r i j))*
      (∫ y,‖G i j y‖^2∂(Q.area i).restrict (U i j)))+
      3*(((3*D)^2*(4*(2:ℝ)^(n-1)*(b*r i j))^2*(R*P.σ i/r i j)*(R*P.σ i/r i j))*
      (∫ y,‖A i j y‖^2∂(Q.area i).restrict (U i j)))+
      3*(∫ x,‖T i j x‖^2∂(Q.area i).restrict (O i j))=_
    dsimp[Cg,Ca]
    field_simp [(hr i j).ne'] <;> ring
  have hSum:(∑ j∈I i,∫ x,‖P.κ i•actualCompactLipTangent (Q.M i) (weight i j) (b*r i j) (k i j) (G i j) (intrinsicTraceGradient (Q.M i) (G i j)) x‖^2∂
      (Q.area i).restrict (O i j))≤
      ∑ j∈I i,(Cg*b^2*(P.σ i)^2*(∫ y,‖G i j y‖^2∂(Q.area i).restrict (U i j))+
      Ca*b^2*(P.σ i)^2*(∫ y,‖A i j y‖^2∂(Q.area i).restrict (U i j))+
      3*(∫ x,‖T i j x‖^2∂(Q.area i).restrict (O i j))):=Finset.sum_le_sum fun j _=>hBound j
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum] at hSum
  have hGS:(∑ j∈I i,∫ y,‖G i j y‖^2∂(Q.area i).restrict (U i j))≤K₀:=hGsum i
  have hAS:(∑ j∈I i,∫ y,‖A i j y‖^2∂(Q.area i).restrict (U i j))≤K₁:=hUsum i
  refine hSum.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left hGS (by positivity :
    0≤Cg*b^2*(P.σ i)^2)) (mul_le_mul_of_nonneg_left hAS (by positivity :
    0≤Ca*b^2*(P.σ i)^2))) le_rfl).trans_eq ?_)
  dsimp[a,Cg,Ca]
  field_simp [(P.hσ i).ne'] <;> ring

end YauGap.Rotation
