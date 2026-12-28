module

public import YauGap.Spectral.NormalChainMeanLimit
public import YauGap.Spectral.NormalChainBulkRadial

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace MeasureTheory Topology
open YauGap.Geometry YauGap.Harmonic YauGap.Limit YauGap.Normal YauGap.Resolvent

namespace YauGap.Spectral

variable {n : ℕ} {M : Set (E (n+2))} {c : Separation.Round n → Bool}

theorem normal_chain_pair_normalize (hM : Hypersurface M) {r : ℝ} (hr : 0<r)
    (g q : testSpace hM) (hPair : IsNormalPair hM (embed hM g).val (r • (embed hM q).val)) :
    IsNormalPair hM (embed hM ((Real.sqrt r)⁻¹ • g)).val (embed hM (Real.sqrt r • q)).val := by
  obtain ⟨p,hp,hEq⟩ := hPair
  let κ := (Real.sqrt r)⁻¹
  refine ⟨κ • p,?_,?_⟩
  · rw [map_smul]
    change κ • p.val = Real.sqrt r • (embed hM q).val
    rw [hp,smul_smul]
    congr 1
    have hS := Real.sq_sqrt hr.le
    dsimp only [κ]
    field_simp [(Real.sqrt_pos.mpr hr).ne']
    nlinarith
  · rw [map_smul,hEq,map_smul]
    change κ • (centered hM).orthogonalProjectionOnto (embed hM g).val =
      (centered hM).orthogonalProjectionOnto (κ • (embed hM g).val)
    rw [map_smul]

/-- A genuine normalized Dirichlet pair on any fixed global separation.
The physical fields and the representative of the exact weak jet use
the same chamber solution. The trace values are normalized on M only;
the gradient and Hessian use the true round volume. -/
structure NormalChainPhysicalPair (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    (r : ℝ) (g q : testSpace hM) where
  a : E (n+2) → ℝ
  b : E (n+2) → ℝ
  ha : ContDiff ℝ ∞ a
  hb : ContDiff ℝ ∞ b
  aRep : (embed hM g).val = surfaceL2 hM a ha.continuous
  bRep : (embed hM q).val = surfaceL2 hM b hb.continuous
  f : Bool → E (n+2) → ℝ
  fSmooth : ∀ s y, y ∈ closure (Separation.region M c s) → ContDiffAt ℝ ∞ (f s) y
  fEuler : ∀ s y, fderiv ℝ (f s) y y = 0
  fHarmonic : ∀ s y, y∈Separation.region M c s → Laplacian.laplacian (f s) y=0
  fTrace : ∀ s, EqOn (f s) (fun y=>(Real.sqrt r)⁻¹*a y) M
  fCharge : EqOn (fun y=>Real.sqrt r*b y) (sphereTraceCharge M c f) M
  v : E (n+2) → ℝ
  w : E (n+2) → ℝ
  d : ℝ
  vContinuous : Continuous v
  wContinuous : Continuous w
  vEq : ∀ y,v y=w y+d
  vChambers : EqOn v (glueSphereRegions M c f) (unitSphere n)
  vTrace : EqOn v (fun y=>(Real.sqrt r)⁻¹*a y) M
  wRep : (sphereValueL2 n (normalChainBulkJet hM r q).val : E (n+2) → ℝ) =ᵐ[sphereVolume n] w
  gradientRep : (sideGradientL2 (unitSphere n) (normalChainBulkJet hM r q).val :
    E (n+2) → E (n+2)) =ᵐ[sphereVolume n] glueSphereRegions M c (gradient ∘ f)
  hessianEnergy : (∫ y,glueSphereRegions M c (sphereHessianSquared ∘ f) y ∂sphereVolume n)=2*B hM g q

/-- Normalize the variational input itself, so both weak graph and
pointwise PDE normalization are obtained without a formal division
of an already chosen independent representative. -/
theorem normal_chain_physical_pair_exists (hM : Hypersurface M)
    (hc : Separation.GlobalSides (Separation.wall M) c)
    {r : ℝ} (hr : 0<r) (g q : testSpace hM)
    (hPair : IsNormalPair hM (embed hM g).val (r • (embed hM q).val)) :
    Nonempty (NormalChainPhysicalPair hM hc r g q) := by
  classical
  obtain ⟨a,ha,haR⟩ := represent hM g
  obtain ⟨b,hb,hbR⟩ := represent hM q
  have hga : (embed hM g).val = surfaceL2 hM a ha.continuous := by
    change g.val.fst = _
    rw [haR,smoothPair_fst]
  have hqb : (embed hM q).val = surfaceL2 hM b hb.continuous := by
    change q.val.fst = _
    rw [hbR,smoothPair_fst]
  let a₀ y := (Real.sqrt r)⁻¹*a y
  let b₀ y := Real.sqrt r*b y
  have ha₀ : ContDiff ℝ ∞ a₀ := contDiff_const.mul ha
  have hb₀ : ContDiff ℝ ∞ b₀ := contDiff_const.mul hb
  have hga₀ : (embed hM ((Real.sqrt r)⁻¹ • g)).val = surfaceL2 hM a₀ ha₀.continuous := by
    rw [map_smul]
    change (Real.sqrt r)⁻¹ • (embed hM g).val = _
    rw [hga,surfaceL2_mul hM ha.continuous]
  have hqb₀ : (embed hM (Real.sqrt r • q)).val = surfaceL2 hM b₀ hb₀.continuous := by
    rw [map_smul]
    change Real.sqrt r • (embed hM q).val = _
    rw [hqb,surfaceL2_mul hM hb.continuous]
  have hP : IsNormalPair hM (surfaceL2 hM a₀ ha₀.continuous) (surfaceL2 hM b₀ hb₀.continuous) := by
    rw [← hga₀,← hqb₀]
    exact normal_chain_pair_normalize hM hr g q hPair
  obtain ⟨A⟩ := exists_actualChamberExtension hM hc ha₀
  let f := radialExtension ∘ A.chambers
  obtain ⟨hFs,hFe,hFH,hFt⟩ := radial_sides_of_ae_valueSlot hM hc ha₀ A.smooth A.rep
  have hFC := eqOn_sphereTraceCharge_of_normalPair hM hc ha₀ hb₀ A.smooth A.rep hP
  obtain ⟨w,hw,hWs,hWv,hWt⟩ := normal_chain_centered_continuous_value hM hc hb₀ A hP
  let d := sphereJetAverage n (gluedHarmonicSideJet hM hc a₀ ha₀)
  let v y := w y+d
  have hJet : normalChainBulkJet hM r q = spherePoissonJet hM (surfaceL2 hM b₀ hb₀.continuous) := by
    rw [normalChainBulkJet,surfaceL2_mul hM hb.continuous,hqb]
  have hGradient := (normalPair_of_ae_valueSlot hM hc ha₀ hb₀ A.smooth A.rep hFC).2
  obtain ⟨B₀,hB₀,_,hBP,_,_,hBEn,_⟩ := normalPair_reilly_of_ae_valueSlot hM hc ha₀ A.smooth A.rep
  have hEqB := Reciprocal.unique (centered hM) (inverseNormal hM) hBP hP
  have hB₁ : ((Real.sqrt r)⁻¹ • g).val = smoothPair hM a₀ ha₀ :=
    repr_of_value hM _ ha₀ hga₀
  have hB₂ : (Real.sqrt r • q).val = smoothPair hM B₀ hB₀ :=
    repr_of_value hM _ hB₀ (hqb₀.trans hEqB.symm)
  have hB : thresholdForm M a₀ B₀ = B hM g q := by
    rw [← B_eq hM hB₁ hB₂,map_smul]
    have hS : B hM ((Real.sqrt r)⁻¹ • g) q = (Real.sqrt r)⁻¹ • B hM g q := by
      rw [map_smul]
      rfl
    rw [hS,smul_smul,mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne',one_smul]
  refine ⟨⟨a,b,ha,hb,hga,hqb,f,hFs,hFe,hFH,hFt,hFC,v,w,d,
    hw.add continuous_const,hw,fun _=>rfl,?_,?_,?_,?_,?_⟩⟩
  · intro y hy
    change w y+d = glueSphereRegions M c f y
    rw [hWs hy,sub_add_cancel]
    have hy₁ : ‖y‖=1 := hy
    by_cases hys : y∈Separation.region M c false
    · rw [ActualChamberExtension.value,glueSphereRegions,glueSphereRegions,
        piecewise_eq_of_mem _ _ _ hys,piecewise_eq_of_mem _ _ _ hys]
      exact (radialExtension_eq_on_unit _ hy₁).symm
    · rw [ActualChamberExtension.value,glueSphereRegions,glueSphereRegions,
        piecewise_eq_of_notMem _ _ _ hys,piecewise_eq_of_notMem _ _ _ hys]
      exact (radialExtension_eq_on_unit _ hy₁).symm
  · intro y hy
    change w y + d = a₀ y
    rw [hWt hy,sub_add_cancel]
  · rw [hJet]
    exact hWv
  · rw [hJet]
    exact hGradient
  · rw [hBEn,hB]

end YauGap.Spectral
