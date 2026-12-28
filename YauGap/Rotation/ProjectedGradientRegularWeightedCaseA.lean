module
public import YauGap.Rotation.ProjectedGradientRegularPatchScale
public import YauGap.Rotation.ProjectedGradientRegularWeightedHessian

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Limit

theorem projectedRegular_case_a_hessian_patch_custom (n:ℕ) (hn:1≤n) (V:ℝ) (hV:0≤V) :
    ∃ C:ℝ,0<C ∧
    ∀ (M:Set (E (n+2))) (c:Round n→Bool) (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    (f:Bool→E (n+2)→ℝ) (hf:∀s,ContDiff ℝ ∞ (f s))
    (a b ψ:E (n+2)→ℝ) (hTrace:∀s,EqOn (f s) a M) (hCharge:EqOn b (sphereTraceCharge M c f) M)
    (hRep:EqOn ψ (glueSphereRegions M c f) (unitSphere n))
    (S Q:Set (E (n+2))) (hS:MeasurableSet S) (hQ:MeasurableSet Q)
    {h L κ κ₀ T:ℝ},0<h→6*h≤1→0≤L→0≤κ→0≤κ₀→0≤T→
    (∀y∈S,ball y (6*h)⊆Q)→
    (∀x∈Q∩(unitSphere n\M),‖gradient (radialExtension ψ) x‖≤L)→
    ∀ (τS:Measure (RoundSphere n)) [SFinite τS],(∀ᵐ y:RoundSphere n ∂τS,y.val∈S∩M)→
    let τ:=τS.map Subtype.val
    let μ:=(surfaceMeasure M).restrict Q
    let ν:=(sphereVolume n).restrict Q
    (∀x s,0<s→s≤5*h→ν (ball x s)≤ENNReal.ofReal (V*s^(n+1)))→
    (∀x s,0<s→s≤5*h→μ (ball x s)≤ENNReal.ofReal (κ*s^n))→
    (∀x s,0<s→s≤5*h→τ (ball x s)≤ENNReal.ofReal (κ₀*s^n))→
    ∀ (g F H:E (n+2)→ℝ≥0∞) (A:E (n+2)→E (n+2)→ℝ≥0∞),
    Measurable g→Measurable F→Measurable H→Measurable (Function.uncurry A)→
    (∀y∈M,g y=ENNReal.ofReal ‖surfaceGradient M (f true) y‖)→
    (∀z∈unitSphere n\M,F z=ENNReal.ofReal (projectedRegular_bulkSize M c f z))→
    (∀z∈unitSphere n\M,H z=ENNReal.ofReal (projectedRegular_hessianSize M c f z))→
    (∀y∈M,∀z∈M,A y z=ENNReal.ofReal (projectedRegular_jumpSize M c b y z))→
    ((∫⁻ x,(∫⁻ y,rootWedgeMetricTruncated n (5*h) x y*A x y∂μ)^2∂τ)≤
      12*ENNReal.ofReal (((2:ℝ)^n)^2*κ*T*(5*h)))→
    (projectedRegular_pairMass μ τ A (h+5*h)≤ENNReal.ofReal (T*(h+5*h)^(n+1)))→
      (∫⁻ y,ENNReal.ofReal (projectedGradientBallEnergy M ψ y h)∂τS)≤
      ENNReal.ofReal C*((∫⁻ y,g y^2∂τ)+
        (ENNReal.ofReal ((2+10*V*(2:ℝ)^(n+1))*h*L))^2*τ univ+
        ENNReal.ofReal (κ₀*h)*(∫⁻ z,H z^2∂ν)+ENNReal.ofReal (κ*T*h)) := by
  obtain ⟨C,D,hC,hD,hLit⟩:=projectedRegular_literal_hessian_patch_custom n hn
  let K:=((2:ℝ)^n)^2
  let U:=360*K*V^2
  let J:=60*K*V*(1+(6:ℝ)^(n+1))
  let B:=1+V+U+J
  have hB:0<B:=by dsimp [B,U,J,K]; positivity
  let L₀:=8*C*D^2*B
  have hL₀:0<L₀:=by dsimp [L₀]; positivity
  refine ⟨L₀,hL₀,?_⟩
  intro M c hM hc f hf a b ψ hTrace hCharge hRep S Q hS hQ h L κ κ₀ T hh hh1 hL hκ hκ₀ hT hLocal hGrad τS _ hAE
  dsimp only
  intro hVol hArea hCenter g F H A hg hF hH hA hgE hFE hHE hAE' hAngularCenter hAngularFar
  let τ:=τS.map Subtype.val
  let ν:Measure (E (n+2)):=(sphereVolume n).restrict Q
  let e:=ENNReal.ofReal (2*h*L)+2*ENNReal.ofReal L*ENNReal.ofReal (V*(2:ℝ)^(n+1)*(5*h))
  have he:e=ENNReal.ofReal ((2+10*V*(2:ℝ)^(n+1))*h*L):=by
    dsimp [e]
    rw [←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),←ENNReal.ofReal_mul (by positivity),
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  let R:=projectedRegular_patchRHS τ ν n h κ κ₀ V T g H e
  have hP:=hLit M c hM hc f hf a b ψ hTrace hCharge hRep S Q hS hQ hh hh1 hL hκ hκ₀ hV hT hLocal hGrad
    τS hAE hVol hArea hCenter g F H A hg hF hH hA hgE hFE hHE hAE' hAngularCenter hAngularFar
  have hU:0≤U:=by dsimp [U,K];positivity
  have hJ:0≤J:=by dsimp [J,K];positivity
  have hVb:V≤B:=by dsimp [B];linarith
  have hUb:U≤B:=by dsimp [B];linarith
  have hJb:J≤B:=by dsimp [B];linarith
  have hScale:=projectedRegular_patchRHS_normalized τ ν n hh hκ hκ₀ hV hT g H e
  calc
    _≤ENNReal.ofReal (C/h^(n+1))*(8*(ENNReal.ofReal D)^2*R):=hP
    _=ENNReal.ofReal (8*C*D^2)*(ENNReal.ofReal (1/h^(n+1))*R):=by
      rw [←ENNReal.ofReal_pow hD.le,←ENNReal.ofReal_ofNat 8]
      rw [←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8)]
      calc
        _=ENNReal.ofReal ((C/h^(n+1))*(8*D^2))*R:=by
          rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
        _=ENNReal.ofReal ((8*C*D^2)*(1/h^(n+1)))*R:=by congr 2;ring
        _=_:=by rw [ENNReal.ofReal_mul (by positivity),mul_assoc]
    _=ENNReal.ofReal (8*C*D^2)*(ENNReal.ofReal V*((∫⁻ y,g y^2∂τ)+e^2*τ univ)+
        ENNReal.ofReal U*ENNReal.ofReal (κ₀*h)*(∫⁻ z,H z^2∂ν)+ENNReal.ofReal J*ENNReal.ofReal (κ*T*h)):=by
      exact congrArg (fun z=>ENNReal.ofReal (8*C*D^2)*z) hScale
    _≤ENNReal.ofReal (8*C*D^2)*(ENNReal.ofReal B*((∫⁻ y,g y^2∂τ)+e^2*τ univ)+
        ENNReal.ofReal B*ENNReal.ofReal (κ₀*h)*(∫⁻ z,H z^2∂ν)+ENNReal.ofReal B*ENNReal.ofReal (κ*T*h)):=by
      exact mul_le_mul_right (add_le_add (add_le_add
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hVb) _)
        (mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal hUb) _) _))
        (mul_le_mul_left (ENNReal.ofReal_le_ofReal hJb) _)) _
    _=_:=by
      rw [←he]
      dsimp [L₀]
      rw [ENNReal.ofReal_mul (by positivity : 0≤8*C*D^2)]
      ring

end YauGap.Rotation
