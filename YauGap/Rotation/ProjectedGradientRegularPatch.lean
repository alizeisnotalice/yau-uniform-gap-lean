module
public import YauGap.Rotation.ProjectedGradientRegularCompleteBudget

@[expose] public noncomputable section
open scoped ENNReal Topology BigOperators ContDiff InnerProductSpace
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Limit

variable {X:Type*}[PseudoMetricSpace X][SecondCountableTopology X][MeasurableSpace X][BorelSpace X]

theorem projectedRegular_kernel_localize (η:Measure X) (d:ℕ) (r:ℝ) (Q E:Set X)
    (hQ:MeasurableSet Q) (hη:∀ᵐ z∂η,z∈E) (w:X)
    (hLoc:ball w r⊆Q) (f g:X→ℝ≥0∞) (hEq:∀z∈E∩Q,f z=g z) :
    localKernelAction η (localInversePower (d:ℝ) (r/2)) f w=
      ∫⁻ z,rootWedgeMetricTruncated d r w z*g z∂η.restrict Q := by
  unfold localKernelAction
  simp_rw [projectedRegular_kernel_eq]
  rw [←lintegral_indicator hQ]
  apply lintegral_congr_ae
  filter_upwards [hη] with z hz
  by_cases h:z∈Q
  · rw [indicator_of_mem h,hEq z ⟨hz,h⟩]
  · have hFar:¬dist w z<r:=fun hh=>h (hLoc (mem_ball.mpr (by simpa only [dist_comm] using hh)))
    simp [indicator_of_notMem h,rootWedgeMetricTruncated,hFar]

variable {n:ℕ}
local notation "V" => E (n+2)

/-- Exact original local pointwise estimate on measurable enlarged patches.
Only actual equality of measurable bulk/charge representatives on their
respective supports is required. Crucially those equalities are not inferred
from ambient almost-everywhere equality of the surface trace. -/
theorem projectedRegular_patch_point (n:ℕ) (hn:1≤n) :
    ∃ C>0,∀ (M:Set (E (n+2))) (c:Round n→Bool) (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    (f:Bool→E (n+2)→ℝ) (hf:∀s,ContDiff ℝ ∞ (f s))
    (a b ψ:E (n+2)→ℝ) (hTrace:∀s,EqOn (f s) a M) (hCharge:EqOn b (sphereTraceCharge M c f) M)
    (hRep:EqOn ψ (glueSphereRegions M c f) (unitSphere n))
    (S Q:Set (E (n+2))) (hQ:MeasurableSet Q)
    {h L:ℝ},0<h→6*h≤1→0≤L→(∀y∈S,ball y (6*h)⊆Q)→
    (∀x∈Q∩(unitSphere n\M),‖gradient (radialExtension ψ) x‖≤L)→
    ∀ (g F:E (n+2)→ℝ≥0∞) (A:E (n+2)→E (n+2)→ℝ≥0∞),
    (∀y∈S∩M,g y=ENNReal.ofReal ‖surfaceGradient M (f true) y‖)→
    (∀z∈(unitSphere n\M)∩Q,F z=ENNReal.ofReal (projectedRegular_bulkSize M c f z))→
    (∀y∈S∩M,∀z∈M∩Q,A y z=ENNReal.ofReal (projectedRegular_jumpSize M c b y z))→
    ∀y∈S∩M,∀x∈ball y h∩(unitSphere n\M),
      ENNReal.ofReal ‖surfaceTangent M y (directSphereTransport x y (gradient (radialExtension ψ) x))‖≤
        ENNReal.ofReal C*(∑ i:Fin 6,projectedRegular_six ((surfaceMeasure M).restrict Q)
          ((sphereVolume n).restrict Q) n (5*h) g F (ENNReal.ofReal (2*h*L)) A i y x) := by
  obtain ⟨C,hC,hPhysical⟩:=projectedRegular_physical_point n hn
  let D:=max 1 (4*C)
  have hD:0<D:=(zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨D,hD,?_⟩
  intro M c hM hc f hf a b ψ hTrace hCharge hRep S Q hQ h L hh hh1 hL hLocal hGrad g F A hg hF hA y hy x hx
  have hxy:dist x y≤h:=(mem_ball.mp hx.1).le
  have hxQ:x∈Q:=hLocal y hy.1 (mem_ball.mpr (by linarith [mem_ball.mp hx.1]))
  have hLocY:ball y (5*h)⊆Q:=fun z hz=>hLocal y hy.1 (mem_ball.mpr (by linarith [mem_ball.mp hz]))
  have hLocX:ball x (5*h)⊆Q:=fun z hz=>hLocal y hy.1
    (mem_ball.mpr (by linarith [dist_triangle z x y,mem_ball.mp hz,mem_ball.mp hx.1]))
  let μ:Measure (E (n+2)):=(surfaceMeasure M).restrict Q
  let ν:Measure (E (n+2)):=(sphereVolume n).restrict Q
  let K:=rootWedgeMetricTruncated (X:=E (n+2)) n (5*h)
  let B:=fun w=>∫⁻ z,K w z*F z∂ν
  let J:=fun w=>∫⁻ z,K w z*A y z∂μ
  have hAreaOn:∀ᵐ z∂surfaceMeasure M,z∈M:=ae_restrict_mem hM.1.measurableSet
  have hVolOn:∀ᵐ z∂sphereVolume n,z∈unitSphere n\M:=by
    rw [←sphereVolume_eq_twoSided hM]
    filter_upwards [ae_restrict_mem (μ:=(μHE[n+1]:Measure (E (n+2)))) (isClosed_sphere.measurableSet.diff hM.1.measurableSet)] with z hz
    exact ⟨mem_sphere_zero_iff_norm.mp hz.1,hz.2⟩
  have hPot (w:E (n+2)) (hLoc:ball w (5*h)⊆Q):
      projectedRegular_vectorPotential M c f b h y w=4*B w+4*J w:=by
    unfold projectedRegular_vectorPotential
    rw [projectedRegular_kernel_localize (sphereVolume n) n (5*h) Q _ hQ hVolOn w hLoc _ F (fun z hz=>(hF z hz).symm),
      projectedRegular_kernel_localize (surfaceMeasure M) n (5*h) Q _ hQ hAreaOn w hLoc _ (A y) (fun z hz=>(hA y hy z hz).symm)]
  have hP:=hPhysical M c hM hc f hf a b ψ hTrace hCharge hRep y x hy.2 hx.2 hh hh1 hxy
  rw [hPot y hLocY,hPot x hLocX,←hg y hy] at hP
  have hP':ENNReal.ofReal ‖surfaceTangent M y (directSphereTransport x y (gradient (radialExtension ψ) x))‖≤
      g y+ENNReal.ofReal (2*h*L)+ENNReal.ofReal C*(4*B y+4*J y+(4*B x+4*J x)) :=
    hP.trans (by gcongr; exact hGrad x ⟨hxQ,hx.2⟩)
  have hD1:(1:ℝ≥0∞)≤ENNReal.ofReal D:=by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hDC:ENNReal.ofReal C*4≤ENNReal.ofReal D:=by
    rw [←ENNReal.ofReal_ofNat 4,←ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (by dsimp [D]; linarith [le_max_right 1 (4*C)])
  refine hP'.trans ?_
  have he:(∑ i:Fin 6,projectedRegular_six μ ν n (5*h) g F (ENNReal.ofReal (2*h*L)) A i y x)=
      g y+ENNReal.ofReal (2*h*L)+B y+B x+J y+J x:=by
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,add_zero]
    change g y+(ENNReal.ofReal (2*h*L)+(B y+(B x+(J y+J x))))=_
    ac_rfl
  rw [he]
  calc
    _=1*(g y+ENNReal.ofReal (2*h*L))+(ENNReal.ofReal C*4)*(B y+B x+J y+J x):=by ring
    _≤ENNReal.ofReal D*(g y+ENNReal.ofReal (2*h*L))+ENNReal.ofReal D*(B y+B x+J y+J x):=by gcongr
    _=_:=by ring

end YauGap.Rotation
