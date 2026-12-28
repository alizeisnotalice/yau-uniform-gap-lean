module
public import YauGap.Hodge.ActualProductTestProfileLip

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
variable {n:ℕ}
local notation "V" => LocalAmbient n

theorem actualProduct_potential_congr_source {M:Set V}(hM:Hypersurface M)
    (weight t:ℝ)(k:ℝ→ℝ){G H:V→ℝ}(h:EqOn G H M):
    wedgeActualPotential M weight t k G=wedgeActualPotential M weight t k H:=by
  funext x
  unfold wedgeActualPotential
  apply integral_congr_ae
  filter_upwards[ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with y hy
  rw[h hy]

/-- Source cutoff can be a true sphere-Lipschitz scalar, without an
ambient smooth extension. Its McShane extension has the identical
literal compact integral at every ambient point. -/
theorem actualProduct_literal_lip_coefficient {M:Set V}(hM:Hypersurface M)(hn:2≤n)
    {weight t D E₀:ℝ}{k:ℝ→ℝ}(hw:0<weight)(ht:0<t)(htπ:t≤Real.pi/2)
    (hD:0≤D)(hE:0≤E₀)
    (hI:IntegrableOn (fun a=>k a*(weight*Real.sin a^n)) (Icc 0 t))
    (hK:∀l∈Ioo 0 t,|radialCompactGreen n weight t k l|≤D*l^(1-(n:ℝ)))
    (hKd:∀l∈Ioo 0 t,|deriv (radialCompactGreen n weight t k) l|≤E₀/l^n)
    {G:V→ℝ}{K:ℝ≥0}(hG:LipschitzOnWith K G (unitSphere n))
    (s e:ℝ)(a:V→ℝ)
    (hEq:EqOn (fun x=>s*wedgeActualPotential M weight t k G x+e) a (unitSphere n)):
    Nonempty (ActualProductWeakCoefficientData M a):=by
  obtain ⟨H,hH,he⟩:=hG.extend_real
  have hU:=actualProduct_potential_congr_source hM weight t k (fun x hx=>he (hM.2.2.1 x hx))
  apply actualProduct_literal_coefficient hM hn hw ht htπ hD hE hI hK hKd hH.continuous s e a
  simpa only[←hU] using hEq

/-- Actual finite profile family at fixed surface: the spatial cutoffs
are Lipschitz on the actual sphere; source and test profiles use the
literal smooth trace f and common-trace glued w. The exact physical
normalized compact potentials may include their true mean correction.
All approximations and the final Hodge budgets are actually produced. -/
theorem actualProduct_literal_profile_family {ι:Type*}[Fintype ι]
    {M:Set V}(hM:Hypersurface M){c:Round n→Bool}(hc:GlobalSides (wall M) c)(hn:2≤n)
    {f w:V→ℝ}(hf:ContDiff ℝ ∞ f)(hw:ContDiff ℝ ∞ w)
    (A:ActualChamberExtension hM hc w hw)
    (χ:ι→V→ℝ)(Kχ:ι→ℝ≥0)(hχ:∀i,LipschitzOnWith (Kχ i) (χ i) (unitSphere n))
    (φ:ι→ℝ→ℝ)(hφ:∀i,ContDiff ℝ ∞ (φ i))
    (weight t D E₀:ι→ℝ)(k:ι→ℝ→ℝ)
    (hweight:∀i,0<weight i)(ht:∀i,0<t i)(htπ:∀i,t i≤Real.pi/2)
    (hD:∀i,0≤D i)(hE:∀i,0≤E₀ i)
    (hI:∀i,IntegrableOn (fun a=>k i a*(weight i*Real.sin a^n)) (Icc 0 (t i)))
    (hK:∀i,∀l∈Ioo 0 (t i),|radialCompactGreen n (weight i) (t i) (k i) l|≤D i*l^(1-(n:ℝ)))
    (hKd:∀i,∀l∈Ioo 0 (t i),|deriv (radialCompactGreen n (weight i) (t i) (k i)) l|≤E₀ i/l^n)
    (s e:ι→ℝ)(a:ι→V→ℝ)
    (hEq:∀i,EqOn (fun x=>s i*wedgeActualPotential M (weight i) (t i) (k i) (fun y=>χ i y*φ i (f y)) x+e i)
      (a i) (unitSphere n))
    {κ σ C:ℝ}(hκ:0<κ)(hσ:0<σ)(hC:0≤C)
    (hTrace:κ*(∫x,‖actualProductTrace M a (fun i y=>χ i y*deriv (φ i) (A.value y)) x‖^2 ∂surfaceMeasure M)≤C)
    (hValue:σ*(∫x,‖actualProductForm a (fun i y=>χ i y*deriv (φ i) (A.value y)) x‖^2 ∂sphereVolume n)≤C)
    (hExterior:σ*(∫x,actualProductExteriorEnergy a (fun i y=>χ i y*deriv (φ i) (A.value y)) x ∂sphereVolume n)≤C):
    let b:ι→V→ℝ:=fun i y=>χ i y*deriv (φ i) (A.value y)
    ∃(F:ℕ→V→V) (hF:∀j,ContDiff ℝ ∞ (F j))
      (ζ:Lp V 2 (sphereVolume n)) (η:Lp V 2 (surfaceMeasure M)),
      (ζ:V→V)=ᵐ[sphereVolume n] actualProductForm a b ∧
      (η:V→V)=ᵐ[surfaceMeasure M] actualProductTrace M a b ∧
      Tendsto (fun j=>oneFormValueL2 n (oneFormJetL2 (F j) (hF j))) atTop (𝓝 ζ) ∧
      Tendsto (fun j=>surfaceTangentFieldL2 hM (F j) (hF j)) atTop (𝓝 η) ∧
      (∀ᶠ j in atTop,physicalHodgeBudget hM κ σ (hF j)≤actualTangentialApproxBudget n C)∧
      (∀ᶠ j in atTop,Real.sqrt (σ*(∫x,exteriorEnergy (F j) x ∂sphereVolume n))≤actualTangentialApproxBudget n C)∧
      (∀ᶠ j in atTop,Real.sqrt σ*‖oneFormValueL2 n (oneFormJetL2 (F j) (hF j))‖≤actualTangentialApproxBudget n C):=by
  dsimp only
  let b (i:ι)(x:V):ℝ:=χ i x*deriv (φ i) (A.value x)
  have hLip(i:ι):=(actualProduct_profile_cutoff_factors (hf:=hf) A (χ i) (hχ i) (hφ i))
  choose K₁ hK₁ using fun i=>(hLip i).1
  choose K₂ hK₂ using fun i=>(hLip i).2
  let P(i:ι):ActualProductWeakCoefficientData M (a i):=Classical.choice
    (actualProduct_literal_lip_coefficient hM hn (hweight i) (ht i) (htπ i) (hD i) (hE i) (hI i)
      (hK i) (hKd i) (hK₁ i) (s i) (e i) (a i) (hEq i))
  exact actualProduct_weak_form_sphere_physical hM hc a b P K₂ hK₂ hκ hσ hC hTrace hValue hExterior

end YauGap.Hodge
