module
public import YauGap.Hodge.ActualProductTestTraceBudgetSequence

@[expose] public noncomputable section
open Filter Function Finset Set Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace BigOperators ContDiff Topology NNReal
namespace YauGap.Hodge
open YauGap.Geometry YauGap.Rotation YauGap.Limit YauGap.Harmonic YauGap.Separation YauGap.Sampling
  YauGap.Resolvent YauGap.Normal YauGap.Frequency YauGap.Normalization YauGap.Intrinsic
variable {n:ℕ}
local notation "V" => LocalAmbient n

/-- Complete differentiated profile pairing for the literal compact
kernel coefficients: neither weak graph data, radial differentiability,
intrinsic trace/residual budgets, nor replacement errors are premises.
Only the actual §5/§6.1 size and derivative estimates of the physical
cutoff/kernel family enter. -/
theorem actualProduct_compact_physical_mainpair {M:ℕ→Set V}{hM:∀i,Hypersurface (M i)}
    (P:SelectedPhysicalData M hM)(hn:2≤n)
    (ι:ℕ→Type*)[∀i,Fintype (ι i)]
    (χ:∀i,ι i→V→ℝ)(K:∀i,ι i→ℝ≥0)(hχ:∀i k,LipschitzOnWith (K i k) (χ i k) (unitSphere n))
    (φ:∀i,ι i→ℝ→ℝ)(hφ:∀i k,ContDiff ℝ ∞ (φ i k))
    (weight t D E:∀i,ι i→ℝ)(k:∀i,ι i→ℝ→ℝ)
    (hw:∀i j,0<weight i j)(ht:∀i j,0<t i j)(htπ:∀i j,t i j≤Real.pi/2)
    (hD:∀i j,0≤D i j)(hE:∀i j,0≤E i j)
    (hI:∀i j,IntegrableOn (fun l=>k i j l*(weight i j*Real.sin l^n)) (Icc 0 (t i j)))
    (hK:∀i j,∀l∈Ioo 0 (t i j),|radialCompactGreen n (weight i j) (t i j) (k i j) l|≤D i j*l^(1-(n:ℝ)))
    (hKd:∀i j,∀l∈Ioo 0 (t i j),|deriv (radialCompactGreen n (weight i j) (t i j) (k i j)) l|≤E i j/l^n)
    (s e:∀i,ι i→ℝ)
    {C L W₀:ℝ}(hC:0≤C)(hL:0≤L)(hW₀:0≤W₀)(N:ℕ)
    (hRange:∀i j x,0≤χ i j x∧χ i j x≤1)
    (hOverlap:∀i,∀x∈M (P.k i),((univ:Finset (ι i)).filter (fun j=>χ i j x≠0)).card≤N)
    (hBand:∀i,∀x∈M (P.k i),∀j,χ i j x≠0→(P.filtered (by omega:0<n)).f i x∈Icc (1/4:ℝ) 4)
    (hp:∀i j u,|deriv (φ i j) u|≤L)
    (hq:∀i j u,|deriv (deriv (φ i j)) u|≤L)
    (hP:∀i j (v u:ℝ),|deriv (φ i j) v-deriv (φ i j) u|≤L*min 1 |v-u|)
    (hQ:∀i j (v u:ℝ),|deriv (deriv (φ i j)) v-deriv (deriv (φ i j)) u|≤L*min 1 |v-u|)
    (hCutGrad:∀ᶠ i in atTop,∑j,∫x,‖intrinsicTraceGradient (M (P.k i)) (χ i j) x‖^2∂(P.filtered (by omega:0<n)).area i≤W₀)
    (hCutVal:∀ᶠ i in atTop,∑j,∫x,(χ i j x)^2∂(P.filtered (by omega:0<n)).area i≤W₀):
    let Q:=P.filtered (by omega:0<n)
    let G(i:ℕ)(j:ι i)(x:V):=χ i j x*φ i j (Q.f i x)
    let a(i:ℕ)(j:ι i)(x:V):=s i j*wedgeActualPotential (Q.M i) (weight i j) (t i j) (k i j) (G i j) x+e i j
    let d(i:ℕ)(j:ι i)(x:V):=s i j•actualCompactLipTrace (Q.M i) (Q.c i) (weight i j) (t i j) (k i j)
      (G i j) (intrinsicTraceGradient (Q.M i) (G i j)) x
    let bf(i:ℕ)(j:ι i)(x:V):=χ i j x*deriv (φ i j) (Q.f i x)
    let bw(i:ℕ)(j:ι i)(x:V):=χ i j x*deriv (φ i j) ((Q.A i).value x)
    (∀i,∀x∈M (P.k i),∀j,χ i j x≠0→|a i j x|≤C)→
    (∀ᶠ i in atTop,∑j,∫x,‖d i j x‖^2∂Q.area i≤W₀)→
    (∀ᶠ i in atTop,P.σ i*(∫x,‖actualProductForm (a i) (bw i) x‖^2∂sphereVolume n)≤W₀)→
    (∀ᶠ i in atTop,P.σ i*(∫x,actualProductExteriorEnergy (a i) (bw i) x∂sphereVolume n)≤W₀)→
    Tendsto (fun i=>(∫x,⟪surfaceGradient (Q.M i) (Q.f i) x,actualProductTraceOther (a i) (d i) (bf i) x⟫_ℝ∂Q.area i)-
      (n:ℝ)/2*P.σ i*(∫x,⟪glueSphereRegions (Q.M i) (Q.c i) (roundGradient∘(Q.A i).chambers) x,
        actualProductFormOther (a i) (bw i) x⟫_ℝ∂sphereVolume n)) atTop (𝓝 0):=by
  let Q:=P.filtered (by omega:0<n)
  let G(i:ℕ)(j:ι i)(x:V):=χ i j x*φ i j (Q.f i x)
  let a(i:ℕ)(j:ι i)(x:V):=s i j*wedgeActualPotential (Q.M i) (weight i j) (t i j) (k i j) (G i j) x+e i j
  let d(i:ℕ)(j:ι i)(x:V):=s i j•actualCompactLipTrace (Q.M i) (Q.c i) (weight i j) (t i j) (k i j)
      (G i j) (intrinsicTraceGradient (Q.M i) (G i j)) x
  let bf(i:ℕ)(j:ι i)(x:V):=χ i j x*deriv (φ i j) (Q.f i x)
  let bw(i:ℕ)(j:ι i)(x:V):=χ i j x*deriv (φ i j) ((Q.A i).value x)
  change (∀i,∀x∈M (P.k i),∀j,χ i j x≠0→|a i j x|≤C)→
    (∀ᶠ i in atTop,∑j,∫x,‖d i j x‖^2∂Q.area i≤W₀)→
    (∀ᶠ i in atTop,P.σ i*(∫x,‖actualProductForm (a i) (bw i) x‖^2∂sphereVolume n)≤W₀)→
    (∀ᶠ i in atTop,P.σ i*(∫x,actualProductExteriorEnergy (a i) (bw i) x∂sphereVolume n)≤W₀)→_
  intro hSize hGrad hBulk hExt
  choose Kg hKg using fun i j=>(actualProduct_profile_cutoff_factors (hf:=Q.hf i) (Q.A i) (χ i j) (hχ i j) (hφ i j)).1
  have hData(i:ℕ)(j:ι i):
    Nonempty (ActualProductTraceData (Q.M i) (a i j) (d i j))∧
    (∀ᵐ x∂sphereVolume n,DifferentiableAt ℝ (radialExtension (a i j)) x):=
    actualProduct_sphereLip_affine_trace (Q.hM i) hn (Q.hc i) (hw i j) (ht i j) (htπ i j) (hD i j) (hE i j)
      (hI i j) (hK i j) (hKd i j) (hKg i j) (s i j) (e i j)
  let A(i:ℕ)(j:ι i):ActualProductTraceData (Q.M i) (a i j) (d i j):=Classical.choice (hData i j).1
  obtain ⟨R,hR,hRT⟩:=actualProduct_selected_trace_budgets P (by omega:0<n) ι a χ d A (fun i j=>(hData i j).2) K hχ φ hφ
    hC hL hW₀ N hRange hOverlap hBand hSize hp hq hCutGrad hGrad
  obtain ⟨B,hB,hBB⟩:=actualProduct_eventual_uniform_bound _ hBulk
  obtain ⟨D₀,hD₀,hDD⟩:=actualProduct_eventual_uniform_bound _ hExt
  let T:=max W₀ (max R (max B D₀))
  have hT:0≤T:=hW₀.trans (le_max_left _ _)
  have hWT:W₀≤T:=le_max_left _ _
  have hRT':R≤T:=(le_max_left _ _).trans (le_max_right _ _)
  have hBT:B≤T:=(le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hDT:D₀≤T:=(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact actualProduct_literal_mainpair P (by omega:0<n) ι a χ d A (fun i j=>(hData i j).2) K hχ φ hφ
    hC hL hT N hRange hOverlap hBand hSize hP hQ hq
    (hCutGrad.mono fun _ h=>h.trans hWT) (hCutVal.mono fun _ h=>h.trans hWT)
    (fun i=>(hRT i).1.trans hRT') (fun i=>(hBB i).trans hBT) (fun i=>(hDD i).trans hDT)
    (fun i=>(hRT i).2.trans hRT')

end YauGap.Hodge
