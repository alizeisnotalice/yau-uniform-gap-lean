module
public import YauGap.Rotation.ProfileTangentialDualLiteralScale

@[expose] public noncomputable section
open Filter Function Metric Set MeasureTheory MeasureTheory.Measure Real Finset
open scoped ContDiff ENNReal Topology InnerProductSpace NNReal Classical
namespace YauGap.Rotation
open Geometry Hodge YauGap.Limit YauGap.Sampling YauGap.Harmonic YauGap.Normalization YauGap.Separation
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Actual two-index selected family. Overlap is proved on the product
from the spatial overlap, not postulated as a count of the list.
The list factor occurs only in the vanishing far-pairing remainder. -/
theorem selected_profileLipTangent_grouped {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:2≤n){ι jι:Type*}
    (I:ℕ→Finset ι)(J:Finset jι)(r:ℕ→ι→ℝ)(hr:∀i j,0<r i j)(hr1:∀i j,r i j≤1)
    {b D E B Vc A F R:ℝ}(hb:0<b)(htπ:∀i j,b*r i j≤π/2)
    (hD:0≤D)(hE:0≤E)(hB:0≤B)(hVc:0≤Vc)(hA:0≤A)(hF:0≤F)
    (hR:0<R)(hDer:∀ s,|deriv Real.smoothTransition s|≤B)
    (weight:ℕ→ι→ℝ)(k:ℕ→ι→ℝ→ℝ)(hw:∀i j,0<weight i j)
    (hInt:∀i j,IntegrableOn (fun a=>k i j a*(weight i j*Real.sin a^n)) (Icc 0 (b*r i j)))
    (hK:∀i j l,l∈Ioo 0 (b*r i j)→|radialCompactGreen n (weight i j) (b*r i j) (k i j) l|≤D*l^(1-(n:ℝ)))
    (hKd:∀i j l,l∈Ioo 0 (b*r i j)→|deriv (radialCompactGreen n (weight i j) (b*r i j) (k i j)) l|≤E/l^n)
    (O U S:ℕ→ι→Set V)(hO:∀i j,MeasurableSet (O i j))(hU:∀i j,MeasurableSet (U i j))(hS:∀i j,IsOpen (S i j))
    (hCol:∀i j x,sphereVolume n (ball x (b*r i j))≤ENNReal.ofReal (Vc*(b*r i j)^(n+1)))
    (χ:ℕ→ι→V→ℝ)(hχ:∀i j,LipschitzOnWith (⟨A/r i j,div_nonneg hA (hr i j).le⟩:ℝ≥0) (χ i j) (unitSphere n))
    (hχm:∀i j,Measurable (χ i j))(hχpos:∀i j q,0≤χ i j q)
    (hχ0:∀i j q,q∈unitSphere n→|χ i j q|≤A)
    (N:ℕ)(hSupp:∀i j,closure {x∈unitSphere n|χ i j x≠0}⊆S i j)
    (hOverlap:∀i q,q∈unitSphere n→((I i).filter fun j=>q∈S i j).card≤N)
    (Φ:jι→ℝ→ℝ)(hΦ:∀m,ContDiff ℝ ∞ (Φ m))
    (L L':jι→ℝ≥0)(hL:∀m,LipschitzWith (L m) (deriv (Φ m)))
    (hL':∀m,LipschitzWith (L' m) (deriv (deriv (Φ m))))(hgDer:∀m s,‖deriv (deriv (Φ m)) s‖≤(L m:ℝ))
    (hBand:∀ i j m s q,q∈region ((P.filtered (by omega)).M i) ((P.filtered (by omega)).c i) s→
      q∈S i j→
        |deriv (Φ m) (((P.filtered (by omega)).B i).chambers s q)|≤F ∧
        ‖roundGradient (deriv (Φ m)∘((P.filtered (by omega)).B i).chambers s) q‖≤F/r i j)
    (hUχ:∀i j q,q∉U i j→χ i j q=0)
    (hRsrc:∀i j x s,0<s→s≤2*b*r i j→((P.filtered (by omega)).area i).restrict (U i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/r i j)*s^n))
    (hRout:∀i j x s,0<s→s≤2*b*r i j→((P.filtered (by omega)).area i).restrict (O i j) (ball x s)≤ENNReal.ofReal (((R*P.σ i)/r i j)*s^n))
    {K K₀ K₁:ℝ}(hK0:0≤K)(hK₀:0≤K₀)(hK₁:0≤K₁)
    (hWsum:∀i,(∑ j∈I i,∑m∈J,∫ y,‖(deriv (Φ m) ((P.filtered (by omega)).f i y)*χ i j y)•
      surfaceGradient ((P.filtered (by omega)).M i) ((P.filtered (by omega)).f i) y‖^2∂
      ((P.filtered (by omega)).area i).restrict (U i j))≤K)
    (hGsum:∀i,(∑ j∈I i,∑m∈J,∫ y,‖χ i j y*Φ m ((P.filtered (by omega)).f i y)‖^2∂
      ((P.filtered (by omega)).area i).restrict (U i j))≤K₀)
    (hUsum:∀i,(∑ j∈I i,∑m∈J,∫ y,‖Φ m ((P.filtered (by omega)).f i y)•
      intrinsicTraceGradient ((P.filtered (by omega)).M i) (χ i j) y‖^2∂
      ((P.filtered (by omega)).area i).restrict (U i j))≤K₁):
    let Q:=P.filtered (by omega)
    let G i j m:=fun y=>χ i j y*Φ m (Q.f i y)
    let C₀:=3*(((3*(n:ℝ)+3)*D)^2*(2*(2:ℝ)^(n-1))^2*R^2)*K₀+
      3*((3*D)^2*(4*(2:ℝ)^(n-1))^2*R^2)*K₁
    ∃ a:ℕ→ℝ,(∀i,0≤a i)∧Tendsto a atTop (𝓝 0)∧∀i,
      (∑ j∈I i,∑m∈J,∫ x,‖P.κ i•actualCompactLipTangent (Q.M i) (weight i j) (b*r i j) (k i j)
        (G i j m) (intrinsicTraceGradient (Q.M i) (G i j m)) x‖^2∂(Q.area i).restrict (O i j))≤
        (C₀*b^2+a i)*(P.σ i)^2:=by
  classical
  let I' i:Finset (ι×jι):=(I i) ×ˢ J
  have hOvl i q (hq:q∈unitSphere n):((I' i).filter fun j=>q∈S i j.1).card≤N*J.card:=by
    change (((I i) ×ˢ J).filter fun j=>q∈S i j.1).card≤_
    have he:(((I i) ×ˢ J).filter fun j=>q∈S i j.1)=((I i).filter fun j=>q∈S i j) ×ˢ J:=by
      ext j; simp [Finset.mem_filter,Finset.mem_product];tauto
    rw [he,Finset.card_product]
    exact Nat.mul_le_mul_right _ (hOverlap i q hq)
  have h:=selected_profileLipTangent_leading_bound P hn I' (fun i j=>r i j.1)
    (fun i j=>hr i j.1) (fun i j=>hr1 i j.1) hb (fun i j=>htπ i j.1)
    hD hE hB hVc hA hF hR hDer (fun i j=>weight i j.1) (fun i j=>k i j.1)
    (fun i j=>hw i j.1) (fun i j=>hInt i j.1) (fun i j=>hK i j.1) (fun i j=>hKd i j.1)
    (fun i j=>O i j.1) (fun i j=>hO i j.1)
    (fun i j y=>hRout i j.1 y (b*r i j.1) (mul_pos hb (hr i j.1)) (by nlinarith [mul_pos hb (hr i j.1)]))
    (fun i j=>hCol i j.1)
    (fun i j=>χ i j.1) (fun i j=>hχ i j.1) (fun i j=>hχm i j.1) (fun i j=>hχpos i j.1)
    (fun i j=>hχ0 i j.1) (fun i j=>S i j.1) (N*J.card) (fun i j=>hS i j.1) (fun i j=>hSupp i j.1)
    hOvl (fun i j=>Φ j.2) (fun i j=>hΦ j.2) (fun i j=>L j.2) (fun i j=>L' j.2)
    (fun i j=>hL j.2) (fun i j=>hL' j.2) (fun i j=>hgDer j.2)
    (fun i j=>hBand i j.1 j.2) (fun i j=>U i j.1) (fun i j=>hU i j.1) (fun i j=>hUχ i j.1)
    (fun i j=>hRsrc i j.1) (fun i j=>hRout i j.1) hK0
    (fun i=>by rw [show I' i=(I i) ×ˢ J from rfl,Finset.sum_product];exact hWsum i)
    hK₀ hK₁
    (fun i=>by rw [show I' i=(I i) ×ˢ J from rfl,Finset.sum_product];exact hGsum i)
    (fun i=>by rw [show I' i=(I i) ×ˢ J from rfl,Finset.sum_product];exact hUsum i)
  obtain ⟨a,ha0,ha,hBnd⟩:=h
  refine ⟨fun i=>3*a i,fun i=>mul_nonneg (by norm_num) (ha0 i),?_,?_⟩
  · simpa only [mul_zero] using ha.const_mul (3:ℝ)
  · intro i
    have hh:=hBnd i
    rw [show I' i=(I i) ×ˢ J from rfl,Finset.sum_product] at hh
    exact hh
end YauGap.Rotation
