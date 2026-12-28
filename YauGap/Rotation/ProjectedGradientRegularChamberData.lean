module
public import YauGap.Rotation.ProjectedGradientRegularChamberSmooth

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory MeasureTheory.Measure Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Limit

variable {n:ℕ}
local notation "V" => LocalAmbient n
variable {M : Set (LocalAmbient n)} {hM : Hypersurface M} {c : Round n→Bool} {hc : GlobalSides (wall M) c}
  {a : LocalAmbient n→ℝ} {ha : ContDiff ℝ ∞ a} (A : ActualChamberExtension hM hc a ha)

def projectedRegularChambers (s:Bool):V→ℝ:=projectedRegularSmoothRadial (A.chambers s)

theorem projectedRegular_chambers_smooth : ∀s,ContDiff ℝ ∞ (projectedRegularChambers A s):=
  fun s=>projectedRegular_smoothRadial_contDiff (A.smooth s)

theorem projectedRegular_chambers_trace : ∀s,EqOn (projectedRegularChambers A s) a M:=by
  intro s q hq
  unfold projectedRegularChambers
  rw [(projectedRegular_smoothRadial_germ (A.chambers s) (hM.2.2.1 q hq)).self_of_nhds,
    radialExtension_eq_on_unit _ (hM.2.2.1 q hq)]
  exact A.eqOn_chambers s hq

theorem projectedRegular_chambers_value : EqOn A.value (glueSphereRegions M c (projectedRegularChambers A)) (unitSphere n):=by
  intro q hq
  have he(s:Bool):projectedRegularChambers A s q=A.chambers s q:=
    (projectedRegular_smoothRadial_germ (A.chambers s) hq).self_of_nhds.trans (radialExtension_eq_on_unit _ hq)
  classical
  unfold ActualChamberExtension.value glueSphereRegions
  by_cases h:q∈region M c false
  · rw [piecewise_eq_of_mem _ _ _ h,piecewise_eq_of_mem _ _ _ h];exact (he false).symm
  · rw [piecewise_eq_of_notMem _ _ _ h,piecewise_eq_of_notMem _ _ _ h];exact (he true).symm

theorem projectedRegular_chambers_charge {b:V→ℝ}(hb:ContDiff ℝ ∞ b)
    (hPair:YauGap.Normal.IsNormalPair hM (surfaceL2 hM a ha.continuous) (surfaceL2 hM b hb.continuous)):
    EqOn b (sphereTraceCharge M c (projectedRegularChambers A)) M:=by
  intro q hq
  rw [eqOn_sphereTraceCharge_of_normalPair hM hc ha hb A.smooth A.rep hPair hq]
  unfold sphereTraceCharge projectedRegularChambers
  rw [(projectedRegular_smoothRadial_germ (A.chambers false) (hM.2.2.1 q hq)).fderiv_eq,
    (projectedRegular_smoothRadial_germ (A.chambers true) (hM.2.2.1 q hq)).fderiv_eq]
  rfl

theorem projectedRegular_chambers_surfaceGradient {q:V}(hq:q∈M):
    surfaceGradient M (projectedRegularChambers A true) q=surfaceGradient M a q:=
  surfaceGradient_congr hM.2.2.2.1 ((projectedRegular_chambers_smooth A true).differentiable (by simp))
    (ha.differentiable (by simp)) (projectedRegular_chambers_trace A true) hq

theorem projectedRegular_chambers_hessian_eq {q:V}(hq:q∈unitSphere n):
    (projectedRegular_hessianSize M c (projectedRegularChambers A) q)^2=A.hessianEnergyDensity q:=by
  have hq0:q≠0:=by intro h;simp [h] at hq
  have hE(s:Bool):Real.sqrt (tensorNormSquared (covariantDerivative (gradient (projectedRegularChambers A s)) q))^2=
      sphereHessianSquared (radialExtension (A.chambers s)) q:=by
    unfold projectedRegularChambers
    rw [projectedRegular_smoothRadial_covariant (A.chambers s) hq,Real.sq_sqrt (tensorNormSquared_nonneg _)]
    exact covariantGradientEnergy_eq_sphereHessianSquared hq
      ((contDiffAt_radialExtension hq0 (A.smooth s).contDiffAt).of_le (by simp))
      (Eventually.of_forall (fderiv_radialExtension_self _))
  classical
  unfold projectedRegular_hessianSize ActualChamberExtension.hessianEnergyDensity glueSphereRegions
  by_cases h:q∈region M c false
  · rw [piecewise_eq_of_mem _ _ _ h,piecewise_eq_of_mem _ _ _ h];exact hE false
  · rw [piecewise_eq_of_notMem _ _ _ h,piecewise_eq_of_notMem _ _ _ h];exact hE true

end YauGap.Rotation
