module

public import YauGap.Spectral.NormalChainPhysicalBudget
public import YauGap.Geometry.ReillyMixedEnergy
public import YauGap.Spectral.NormalChainFullValue

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Set (E (n+2))} {c : Separation.Round n → Bool}
variable {hM : Hypersurface M} {hc : Separation.GlobalSides (Separation.wall M) c}
variable {r : ℝ} {g q u v : testSpace hM}

theorem normal_chain_physical_bulk_test (P : NormalChainPhysicalPair hM hc r g q)
    (Z : Bool → E (n+2) → ℝ) (a : E (n+2) → ℝ)
    (hZ : ∀ s y,y∈closure (Separation.region M c s) → ContDiffAt ℝ ∞ (Z s) y)
    (hTrace : ∀ s,EqOn (Z s) a M) :
    (∫ y,glueSphereRegions M c (fun s z=>⟪gradient (Z s) z,gradient (P.f s) z⟫_ℝ) y ∂sphereVolume n) =
      ∫ y,a y*(Real.sqrt r*P.b y) ∂surfaceMeasure M := by
  have h := classical_twoSided_mixedEnergy hM hc hZ P.fSmooth
    (fun s _ _=>Eventually.of_forall (P.fEuler s)) P.fHarmonic hTrace
  rw [← sphereVolume_eq_twoSided hM]
  refine h.trans ?_
  apply setIntegral_congr_fun hM.1.measurableSet
  intro y hy
  change a y*sphereTraceCharge M c P.f y=a y*(Real.sqrt r*P.b y)
  rw [← P.fCharge hy]

/-- True piecewise-smooth product test. The bulk weak gradient of the
other potential and its continuous physical trace are used on their
respective measures. -/
theorem normal_chain_physical_product_test (P : NormalChainPhysicalPair hM hc r g q)
    (Q : NormalChainPhysicalPair hM hc r u v) (hr : 0<r)
    (φ : E (n+2)→ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∫ y,φ y*⟪P.bulkGradient y,Q.bulkGradient y⟫_ℝ+
      Q.v y*⟪P.bulkGradient y,gradient φ y⟫_ℝ ∂sphereVolume n) =
      ∫ y,φ y*P.b y*Q.a y ∂surfaceMeasure M := by
  let Z s y := φ y*Q.f s y
  let a y := φ y*((Real.sqrt r)⁻¹*Q.a y)
  have hZ (s:Bool) (y:E (n+2)) (hy:y∈closure (Separation.region M c s)) :
      ContDiffAt ℝ ∞ (Z s) y := hφ.contDiffAt.mul (Q.fSmooth s y hy)
  have ha (s:Bool) : EqOn (Z s) a M := by
    intro y hy
    change φ y*Q.f s y=_
    rw [Q.fTrace s hy]
  have h := normal_chain_physical_bulk_test P Z a hZ ha
  have hL : (∫ y,glueSphereRegions M c (fun s z=>⟪gradient (Z s) z,gradient (P.f s) z⟫_ℝ) y ∂sphereVolume n) =
      ∫ y,φ y*⟪P.bulkGradient y,Q.bulkGradient y⟫_ℝ+
        Q.v y*⟪P.bulkGradient y,gradient φ y⟫_ℝ ∂sphereVolume n := by
    apply integral_congr_ae
    have hAE : ∀ᵐ y ∂sphereVolume n,y∈sphere (0:E (n+2)) 1 \ M := by
      rw [← sphereVolume_eq_twoSided hM]
      exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
    filter_upwards [hAE] with y hy
    rw [← Separation.region_union M c] at hy
    have hSide (s:Bool) (hs:y∈Separation.region M c s) :
        glueSphereRegions M c (fun s z=>⟪gradient (Z s) z,gradient (P.f s) z⟫_ℝ) y =
        φ y*⟪P.bulkGradient y,Q.bulkGradient y⟫_ℝ+Q.v y*⟪P.bulkGradient y,gradient φ y⟫_ℝ := by
      have hSphere : y∈unitSphere n := by rw [unitSphere_eq_sphere];exact (Separation.region_subset M c s hs).1
      have hV : Q.v y=Q.f s y := (Q.vChambers hSphere).trans (eqOn_glueSphereRegions Q.f s hs)
      rw [eqOn_glueSphereRegions (fun s z=>⟪gradient (Z s) z,gradient (P.f s) z⟫_ℝ) s hs,hV]
      change ⟪gradient (Z s) y,gradient (P.f s) y⟫_ℝ =
        φ y*⟪glueSphereRegions M c (gradient ∘ P.f) y,glueSphereRegions M c (gradient ∘ Q.f) y⟫_ℝ+
        Q.f s y*⟪glueSphereRegions M c (gradient ∘ P.f) y,gradient φ y⟫_ℝ
      rw [eqOn_glueSphereRegions (gradient ∘ P.f) s hs,eqOn_glueSphereRegions (gradient ∘ Q.f) s hs]
      simp only [Function.comp_apply]
      rw [← real_inner_comm (gradient (P.f s) y) (gradient (Q.f s) y),
        ← real_inner_comm (gradient (P.f s) y) (gradient φ y)]
      simp only [inner_gradient_left]
      change fderiv ℝ (fun z=>φ z*Q.f s z) y (gradient (P.f s) y)=_
      rw [fderiv_fun_mul (hφ.differentiable (by simp) y) ((Q.fSmooth s y (subset_closure hs)).differentiableAt (by simp))]
      simp
    exact hy.elim (hSide false) (hSide true)
  rw [← hL,h]
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by dsimp [a];field_simp [(Real.sqrt_pos.mpr hr).ne']

/-- True nonlinear composition of the next physical potential gives
the exact bounded cubic-test quotient identity, with no formal division
by a value that can be zero. -/
theorem normal_chain_physical_composition_test (P : NormalChainPhysicalPair hM hc r g q)
    (Q : NormalChainPhysicalPair hM hc r u v) (hr : 0<r)
    (F H : ℝ→ℝ) (hF : ContDiff ℝ ∞ F) (hFactor : ∀ z,F z=z*H z) :
    (∫ y,deriv F (Q.v y)*⟪P.bulkGradient y,Q.bulkGradient y⟫_ℝ ∂sphereVolume n) =
      ∫ y,H (Q.v y)*P.b y*Q.a y ∂surfaceMeasure M := by
  let Z s y := F (Q.f s y)
  let a y := F ((Real.sqrt r)⁻¹*Q.a y)
  have hZ (s:Bool) (y:E (n+2)) (hy:y∈closure (Separation.region M c s)) :
      ContDiffAt ℝ ∞ (Z s) y := hF.contDiffAt.comp y ((Q.fSmooth s y hy))
  have ha (s:Bool) : EqOn (Z s) a M := by
    intro y hy
    change F (Q.f s y)=_
    rw [Q.fTrace s hy]
  have h := normal_chain_physical_bulk_test P Z a hZ ha
  have hL : (∫ y,glueSphereRegions M c (fun s z=>⟪gradient (Z s) z,gradient (P.f s) z⟫_ℝ) y ∂sphereVolume n) =
      ∫ y,deriv F (Q.v y)*⟪P.bulkGradient y,Q.bulkGradient y⟫_ℝ ∂sphereVolume n := by
    apply integral_congr_ae
    have hAE : ∀ᵐ y ∂sphereVolume n,y∈sphere (0:E (n+2)) 1 \ M := by
      rw [← sphereVolume_eq_twoSided hM]
      exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
    filter_upwards [hAE] with y hy
    rw [← Separation.region_union M c] at hy
    have hSide (s:Bool) (hs:y∈Separation.region M c s) :
        glueSphereRegions M c (fun s z=>⟪gradient (Z s) z,gradient (P.f s) z⟫_ℝ) y =
        deriv F (Q.v y)*⟪P.bulkGradient y,Q.bulkGradient y⟫_ℝ := by
      have hSphere : y∈unitSphere n := by rw [unitSphere_eq_sphere];exact (Separation.region_subset M c s hs).1
      have hV : Q.v y=Q.f s y := (Q.vChambers hSphere).trans (eqOn_glueSphereRegions Q.f s hs)
      rw [eqOn_glueSphereRegions (fun s z=>⟪gradient (Z s) z,gradient (P.f s) z⟫_ℝ) s hs,hV]
      change ⟪gradient (Z s) y,gradient (P.f s) y⟫_ℝ =
        deriv F (Q.f s y)*⟪glueSphereRegions M c (gradient ∘ P.f) y,glueSphereRegions M c (gradient ∘ Q.f) y⟫_ℝ
      rw [eqOn_glueSphereRegions (gradient ∘ P.f) s hs,eqOn_glueSphereRegions (gradient ∘ Q.f) s hs]
      simp only [Function.comp_apply]
      rw [← real_inner_comm (gradient (P.f s) y) (gradient (Q.f s) y)]
      simp only [inner_gradient_left]
      change fderiv ℝ (F ∘ Q.f s) y (gradient (P.f s) y)=_
      rw [((hF.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt y ((Q.fSmooth s y (subset_closure hs)).differentiableAt (by simp)).hasFDerivAt).fderiv]
      simp
    exact hy.elim (hSide false) (hSide true)
  rw [← hL,h]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=(μHE[n]:Measure (E (n+2)))) hM.1.measurableSet] with y hy
  change a y*(Real.sqrt r*P.b y)=_
  rw [Q.vTrace hy]
  dsimp [a]
  rw [hFactor]
  field_simp [(Real.sqrt_pos.mpr hr).ne']

end YauGap.Spectral
