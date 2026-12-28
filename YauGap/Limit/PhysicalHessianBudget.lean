module

public import YauGap.Limit.ActualBlowupAssembly
public import YauGap.Limit.PhysicalPackingWeight

@[expose] public noncomputable section

open scoped ENNReal Topology BigOperators ContDiff Classical InnerProductSpace
open Filter MeasureTheory Metric Set Finset Function
namespace YauGap.Limit
open Harmonic Sampling Geometry Separation

variable {n:ℕ} {M:Set (E (n+2))}{hM:Hypersurface M}{c:Round n→Bool}
  {hc:GlobalSides (wall M) c}{a:E (n+2)→ℝ}{ha:ContDiff ℝ ∞ a}
  (A:ActualChamberExtension hM hc a ha)

private theorem physical_continuousAt_sphereHessianSquared {f:E (n+2)→ℝ}{q:E (n+2)}
    (hf:ContDiffAt ℝ ∞ f q): ContinuousAt (sphereHessianSquared f) q:=by
  let b:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  have hDir (u v:E (n+2)):
      ContinuousAt (directionalDerivative (directionalDerivative f u) v) q:=
    (contDiffAt_directionalDerivative
      (contDiffAt_directionalDerivative hf (k:=1) (by simp) u) (k:=0) (by simp) v).continuousAt
  have hF:ContinuousAt (frameHessianSquared b f) q:=by
    unfold frameHessianSquared
    exact tendsto_finsetSum _ fun j _=>tendsto_finsetSum _ fun i _=>(hDir (b i) (b j)).pow 2
  have hg:=(contDiffAt_sphereGradient_of_contDiffAt hf).continuousAt
  exact hF.sub (continuousAt_const.mul (hg.norm.pow 2))

theorem ActualChamberExtension.integrable_hessianEnergyDensity:
    Integrable A.hessianEnergyDensity (sphereVolume n):=by
  rw[←sphereVolume_eq_twoSided hM]
  unfold ActualChamberExtension.hessianEnergyDensity
  refine integrableOn_glueSphereRegions hM hc (fun s q hq=>?_ )
  have hS:‖q‖=1:=mem_sphere_zero_iff_norm.mp (closure_minimal
    ((region_subset M c s).trans sdiff_subset) isClosed_sphere hq)
  have hq0:q≠0:=fun he=>by simp[he] at hS
  have hSmooth:ContDiffAt ℝ ∞ (radialExtension (A.chambers s)) q:=by
    apply contDiffAt_radialExtension hq0
    exact (A.smooth s).contDiffAt
  exact (physical_continuousAt_sphereHessianSquared hSmooth).continuousWithinAt

theorem ActualChamberExtension.hessianEnergyDensity_nonneg {q:E (n+2)}(hq:q∈unitSphere n):
    0≤A.hessianEnergyDensity q:=by
  have hq0:q≠0:=fun he=>by simp[unitSphere,he] at hq
  have hPos (s:Bool):0≤sphereHessianSquared (radialExtension (A.chambers s)) q:=
    sphereHessianSquared_nonneg hq
      ((contDiffAt_radialExtension hq0 (A.smooth s).contDiffAt).of_le (by simp))
      (Eventually.of_forall (fderiv_radialExtension_self _))
  unfold ActualChamberExtension.hessianEnergyDensity glueSphereRegions
  by_cases hs:q∈region M c false
  · rw[piecewise_eq_of_mem _ _ _ hs]
    exact hPos false
  · rw[piecewise_eq_of_notMem _ _ _ hs]
    exact hPos true

theorem ActualChamberExtension.ae_hessianEnergyDensity_nonneg:
    ∀ᵐ q∂sphereVolume n,0≤A.hessianEnergyDensity q:=
  (ae_restrict_mem (μ:=(μHE[n+1]:Measure (E (n+2)))) (isCompact_unitSphere n).measurableSet).mono
    (fun _ hq=>A.hessianEnergyDensity_nonneg hq)

/-- The full regular Hessian energy of the actual smooth chamber normal
pair is the genuine weighted Reilly pairing from the earlier theorem. -/
theorem ActualChamberExtension.normalPair_hessianEnergy
    {b:E (n+2)→ℝ}{hb:ContDiff ℝ ∞ b}(B:ActualChamberExtension hM hc b hb)
    {κ σ:ℝ}(hκ:0≤κ)(hσ:0<σ)
    (hPair:Normal.IsNormalPair hM (surfaceL2 hM a ha.continuous)
      ((κ/σ) • surfaceL2 hM b hb.continuous)):
    σ*(∫ q,A.hessianEnergyDensity q∂sphereVolume n)=2*(κ*thresholdForm M a b):=by
  obtain ⟨D,hDi,hDs,_,_,hDch,_,_,_,_,_,hReilly⟩:=
    physicalNormalData_of_extensions hM hc ha hb A B hκ hσ hPair
  have hD:D.hessianEnergyDensity=A.hessianEnergyDensity:=by
    unfold SphericalPoissonData.hessianEnergyDensity ActualChamberExtension.hessianEnergyDensity
    rw[hDch,hDi,hDs]
  rwa[hD] at hReilly

/-- The actual finite weighted local regular Hessian sum in §6.4 has
the factor sigma times the square of the radius, not an unscaled term. -/
theorem actual_local_hessian_weight_sum (hn:0<n)
    (s:Finset (E (n+2)))(d:E (n+2)→ℝ){σ θ δ L:ℝ}
    (hσ:0<σ)(hδ:0<δ)
    (hd:∀x∈s,0<d x∧d x≤δ)
    (hO:∀q∈unitSphere n,∑ x∈s,(ball x (15*θ*d x)).indicator (fun _=>(1:ℝ)) q≤L):
    ∑ x∈s,(σ*d x^(n-1))*(d x^((3:ℤ)-n)*
      ∫ q in ball x (15*θ*d x),A.hessianEnergyDensity q∂sphereVolume n)
      ≤δ^2*L*(σ*∫ q,A.hessianEnergyDensity q∂sphereVolume n):=by
  have hSphere:∀ᵐ q∂sphereVolume n,q∈unitSphere n:=
    ae_restrict_mem (μ:=(μHE[n+1]:Measure (E (n+2)))) (isCompact_unitSphere n).measurableSet
  have hSum:=sum_setIntegral_le_of_ae_overlap s (sphereVolume n) (fun x=>ball x (15*θ*d x))
    A.hessianEnergyDensity L (fun _ _=>measurableSet_ball)
    A.integrable_hessianEnergyDensity A.ae_hessianEnergyDensity_nonneg
    (hSphere.mono (fun q hq=>hO q hq))
  have hNon (x:E (n+2)):0≤∫ q in ball x (15*θ*d x),A.hessianEnergyDensity q∂sphereVolume n:=
    integral_nonneg_of_ae (ae_mono Measure.restrict_le_self A.ae_hessianEnergyDensity_nonneg)
  calc
    _=∑ x∈s,σ*(d x)^2*(∫ q in ball x (15*θ*d x),A.hessianEnergyDensity q∂sphereVolume n):=by
      apply sum_congr rfl
      intro x hx
      have hN:((n-1:ℕ):ℤ)=(n:ℤ)-1:=by omega
      rw[←zpow_natCast,show (σ*d x^((↑(n-1)):ℤ))*(d x^((3:ℤ)-n)*
        (∫ q in ball x (15*θ*d x),A.hessianEnergyDensity q∂sphereVolume n))=
        σ*(d x^((↑(n-1)):ℤ)*d x^((3:ℤ)-n))*
        (∫ q in ball x (15*θ*d x),A.hessianEnergyDensity q∂sphereVolume n) by ring,
        ←zpow_add₀ (hd x hx).1.ne',hN,show ((n:ℤ)-1)+(3-(n:ℤ))=2 by ring]
      norm_num
    _≤∑ x∈s,σ*δ^2*(∫ q in ball x (15*θ*d x),A.hessianEnergyDensity q∂sphereVolume n):=by
      apply sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hd x hx).1.le (hd x hx).2 _) hσ.le) (hNon x)
    _≤_:=by
      rw[←mul_sum]
      exact (mul_le_mul_of_nonneg_left hSum (mul_nonneg hσ.le (sq_nonneg _))).trans_eq (by ring)

end YauGap.Limit
