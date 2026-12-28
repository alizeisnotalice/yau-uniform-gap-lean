module
public import YauGap.Limit.ActualPoissonCanonicalTensor

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n

/-- Same fixed-M constant as the true smooth compensated estimate, now
valid for the actual canonical regular Hessians of every pair of smooth
charges. Their compensation difference is retained explicitly. -/
theorem actualCanonicalPoissonT_difference_bound
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n):
    ∃ C:ℝ,0<C ∧ ∀ (b g:V→ℝ)(hb:ContDiff ℝ ∞ b)(hg:ContDiff ℝ ∞ g),
      ‖actualCanonicalPoissonT hM hc hn b hb-actualCanonicalPoissonT hM hc hn g hg‖^2≤
        2*((∫q,b q∂surfaceMeasure M)/(sphereVolume n).real univ-
            (∫q,g q∂surfaceMeasure M)/(sphereVolume n).real univ)^2*(sphereVolume n).real univ+
          C*‖surfaceGradientL2 hM b (hb.of_le (by simp))-
             surfaceGradientL2 hM g (hg.of_le (by simp))‖^2:=by
  obtain ⟨C,hC,hE⟩:=ActualSmoothPoissonCharge.actual_compensated_difference_bound hM hc hn
  refine ⟨C,hC,fun b g hb hg=>?_⟩
  obtain ⟨F,hb',hJ,hP,hT⟩:=actualCanonicalPoissonT_approx hM hc hn hb
  obtain ⟨G,hg',hK,hQ,hU⟩:=actualCanonicalPoissonT_approx hM hc hn hg
  let d:=(∫q,b q∂surfaceMeasure M)/(sphereVolume n).real univ
  let e:=(∫q,g q∂surfaceMeasure M)/(sphereVolume n).real univ
  have hL:∀j,‖(F j).T hM hc-(G j).T hM hc‖^2≤
      2*(d-e)^2*(sphereVolume n).real univ+C*‖(F j).J hM-(G j).J hM‖^2:=fun j=>
    (le_add_of_nonneg_left (sq_nonneg _)).trans (hE (F j) (G j))
  exact le_of_tendsto_of_tendsto' ((hT.sub hU).norm.pow 2)
    ((hJ.sub hK).norm.pow 2 |>.const_mul C |>.const_add (2*(d-e)^2*(sphereVolume n).real univ)) hL

/-- The canonical regular Hessian of a difference is the difference of the
canonical Hessians. The source is recovered from the literal difference
of the same actual approximating potentials. -/
theorem actualCanonicalPoissonT_sub
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {b g:V→ℝ}(hb:ContDiff ℝ ∞ b)(hg:ContDiff ℝ ∞ g):
    actualCanonicalPoissonT hM hc hn (b-g) (hb.sub hg)=
      actualCanonicalPoissonT hM hc hn b hb-actualCanonicalPoissonT hM hc hn g hg:=by
  obtain ⟨F,_,hJ,_,hT⟩:=actualCanonicalPoissonT_approx hM hc hn hb
  obtain ⟨G,_,hK,_,hU⟩:=actualCanonicalPoissonT_approx hM hc hn hg
  obtain ⟨R,_,hR,_,hV⟩:=actualCanonicalPoissonT_approx hM hc hn (hb.sub hg)
  let d:=(∫q,b q∂surfaceMeasure M)/(sphereVolume n).real univ
  let e:=(∫q,g q∂surfaceMeasure M)/(sphereVolume n).real univ
  have hd:((∫q,(b-g) q∂surfaceMeasure M)/(sphereVolume n).real univ)=d-e:=by
    dsimp [d,e]
    rw [integral_sub (integrable_surface_of_continuous hM hb.continuous)
      (integrable_surface_of_continuous hM hg.continuous)]
    exact sub_div _ _ _
  let Z(j:ℕ):ActualSmoothPoissonCharge M c (d-e):=(F j).sub hM hc (G j)
  let Q(j:ℕ):ActualSmoothPoissonCharge M c ((∫q,(b-g) q∂surfaceMeasure M)/(sphereVolume n).real univ):=
    hd.symm ▸ Z j
  have hJcast : ∀ {d e:ℝ}(h:d=e)(P:ActualSmoothPoissonCharge M c d),
      (h ▸ P :ActualSmoothPoissonCharge M c e).J hM=P.J hM:=by intro d' e' h P; cases h; rfl
  have hTcast : ∀ {d e:ℝ}(h:d=e)(P:ActualSmoothPoissonCharge M c d),
      (h ▸ P :ActualSmoothPoissonCharge M c e).T hM hc=P.T hM hc:=by intro d' e' h P; cases h; rfl
  have hQJ(j:ℕ):(Q j).J hM=(F j).J hM-(G j).J hM:=
    (hJcast hd.symm (Z j)).trans (ActualSmoothPoissonCharge.sub_J hM hc (F j) (G j))
  have hQT(j:ℕ):(Q j).T hM hc=(F j).T hM hc-(G j).T hM hc:=
    (hTcast hd.symm (Z j)).trans (ActualSmoothPoissonCharge.sub_T hM hc (F j) (G j))
  have hKJ : Tendsto (fun j=>(Q j).J hM) atTop
      (𝓝 (surfaceGradientL2 hM (b-g) ((hb.sub hg).of_le (by simp)))):=by
    change Tendsto (fun j=>(Q j).J hM) atTop (𝓝 (surfaceGradientL2 hM (fun x=>b x-g x) ((hb.sub hg).of_le (by simp))))
    rw [surfaceGradientL2_sub hM (hb.of_le (by simp)) (hg.of_le (by simp))]
    exact (hJ.sub hK).congr' (Eventually.of_forall fun j=>(hQJ j).symm)
  have hKT : Tendsto (fun j=>(Q j).T hM hc) atTop
      (𝓝 (actualCanonicalPoissonT hM hc hn b hb-actualCanonicalPoissonT hM hc hn g hg)):=
    (hT.sub hU).congr' (Eventually.of_forall fun j=>(hQT j).symm)
  exact ActualSmoothPoissonCharge.tensor_limit_unique hM hc hn R Q hR hKJ hV hKT

end YauGap.Limit
