module
public import YauGap.Rotation.ProjectedGradientRegularVector
public import YauGap.Rotation.ProjectedGradientDistanceAveraging

@[expose] public noncomputable section
open scoped ENNReal Topology ContDiff InnerProductSpace Classical
open Filter MeasureTheory Metric Set Function
namespace YauGap.Rotation
open Geometry Harmonic Hodge Separation Sampling Spectral Limit

variable {n : ℕ} {M : Set (E (n+2))} {c : Round n→Bool}

theorem projectedRegular_radialGradient_region (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    {f:Bool→E (n+2)→ℝ} (hf:∀s,ContDiff ℝ ∞ (f s))
    (ψ:E (n+2)→ℝ) (hRep:EqOn ψ (glueSphereRegions M c f) (unitSphere n))
    (s:Bool) {q:E (n+2)} (hq:q∈region M c s) :
    gradient (radialExtension ψ) q=radialTangentField (gradient (f s)) q := by
  have hUnit:‖q‖=1:=mem_sphere_zero_iff_norm.mp (region_subset M c s hq).1
  have hq0:q≠0:=by intro h;simp [h] at hUnit
  obtain ⟨O,hO,hR⟩:=hc.region_open hM s
  have hOp:q∈O:=(hR ▸ hq).2
  have hRet:ContinuousAt (radialRetraction : E (n+2)→E (n+2)) q:=(contDiffAt_radialRetraction (k:=1) hq0).continuousAt
  have hqR:radialRetraction q=q:=radialRetraction_eq_self_of_norm_eq_one hUnit
  have hNearO:∀ᶠ y in 𝓝 q,radialRetraction y∈O:=by
    apply hRet.tendsto.eventually
    rw [hqR]
    exact hO.mem_nhds hOp
  have hNearNZ:∀ᶠ y in 𝓝 q,y≠0:=isOpen_compl_singleton.mem_nhds hq0
  have hE:radialExtension ψ=ᶠ[𝓝 q] radialExtension (f s):=by
    filter_upwards [hNearO,hNearNZ] with y hy hy0
    have hY:‖radialRetraction y‖=1:=by
      unfold radialRetraction
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
    have hRegion:radialRetraction y∈region M c s:=by
      rw [hR]
      exact ⟨mem_sphere_zero_iff_norm.mpr hY,hy⟩
    change ψ (radialRetraction y)=f s (radialRetraction y)
    exact (hRep hY).trans (eqOn_glueSphereRegions f s hRegion)
  have he:=hE.fderiv_eq (𝕜:=ℝ)
  unfold gradient
  rw [he]
  change gradient (radialExtension (f s)) q=radialTangentField (gradient (f s)) q
  rw [gradient_radialExtension_eq_sphereProjectedGradient hUnit ((hf s).differentiable (by simp) q),
    radialTangentField,radialRetraction_eq_self_of_norm_eq_one hUnit]
  rfl

theorem projectedRegular_radialGradient_eq (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    {f:Bool→E (n+2)→ℝ} (hf:∀s,ContDiff ℝ ∞ (f s))
    (ψ:E (n+2)→ℝ) (hRep:EqOn ψ (glueSphereRegions M c f) (unitSphere n))
    {x:E (n+2)} (hx:x∈unitSphere n\M) :
    gradient (radialExtension ψ) x=projectedRegular_vectorField M c f x := by
  have hxS : x∈region M c false ∨ x∈region M c true:=by
    have hx':x∈Round n\M:=⟨mem_sphere_zero_iff_norm.mpr hx.1,hx.2⟩
    rw [←region_union M c] at hx'
    exact hx'
  rcases hxS with h|h
  · exact (projectedRegular_radialGradient_region hM hc hf ψ hRep false h).trans
      (eqOn_glueSphereRegions (fun s=>radialTangentField (gradient (f s))) false h).symm
  · exact (projectedRegular_radialGradient_region hM hc hf ψ hRep true h).trans
      (eqOn_glueSphereRegions (fun s=>radialTangentField (gradient (f s))) true h).symm

/-- Real original transported gradient at the physical volume point, with
the actual common-trace tangential derivative, the O(h/r) connection
error, and the true regular and angular potentials. -/
theorem projectedRegular_physical_point (n:ℕ) (hn:1≤n) :
    ∃ C>0,∀ (M:Set (E (n+2))) (c:Round n→Bool) (hM:Hypersurface M) (hc:GlobalSides (wall M) c)
    (f:Bool→E (n+2)→ℝ) (hf:∀s,ContDiff ℝ ∞ (f s))
    (a b ψ:E (n+2)→ℝ) (hTrace:∀s,EqOn (f s) a M) (hCharge:EqOn b (sphereTraceCharge M c f) M)
    (hRep:EqOn ψ (glueSphereRegions M c f) (unitSphere n))
    (y x:E (n+2)),y∈M→x∈unitSphere n\M→
    ∀ {h:ℝ},0<h→6*h≤1→dist x y≤h→
    ENNReal.ofReal ‖surfaceTangent M y (directSphereTransport x y (gradient (radialExtension ψ) x))‖≤
      ENNReal.ofReal ‖surfaceGradient M (f true) y‖+
      ENNReal.ofReal (2*h*‖gradient (radialExtension ψ) x‖)+
      ENNReal.ofReal C*(projectedRegular_vectorPotential M c f b h y y+
        projectedRegular_vectorPotential M c f b h y x) := by
  obtain ⟨C,hC,hPair⟩:=projectedRegular_vector_pair n hn
  refine ⟨C,hC,?_⟩
  intro M c hM hc f hf a b ψ hTrace hCharge hRep y x hy hx h hh hh1 hxy
  let W:=projectedRegular_vectorField M c f
  let P:=surfaceTangent M y
  let T:=directSphereTransport x y (gradient (radialExtension ψ) x)
  have hwx:gradient (radialExtension ψ) x=W x:=projectedRegular_radialGradient_eq hM hc hf ψ hRep hx
  have hwy:W y=radialTangentField (gradient (f true)) y:=by
    have hy':y∉region M c false:=fun h=>(region_subset M c false h).2 hy
    simp [W,projectedRegular_vectorField,glueSphereRegions,hy']
  have hTraceGrad:P (W y)=surfaceGradient M (f true) y:=by
    rw [hwy]
    exact surfaceTangent_radialRoundGradient hM hy _
  have hErr:‖P (T-W x)‖≤2*h*‖gradient (radialExtension ψ) x‖:=by
    refine (surfaceTangent_norm_le hM hy _).trans ?_
    rw [←hwx]
    exact (projectedRegular_transport_error hx.1 (hM.2.2.1 y hy) (radialGradient_tangent_projDist ψ x)
      (hxy.trans (by linarith))).trans (by gcongr)
  have hNorm:‖P T‖≤‖surfaceGradient M (f true) y‖+
      2*h*‖gradient (radialExtension ψ) x‖+‖P (W x-W y)‖:=by
    have he:P T=P (W y)+P (T-W x)+P (W x-W y):=by
      rw [map_sub,map_sub];abel
    rw [he]
    calc
      _≤‖P (W y)+P (T-W x)‖+‖P (W x-W y)‖:=norm_add_le _ _
      _≤_:=by rw [hTraceGrad];gcongr;exact (norm_add_le _ _).trans (by gcongr)
  have hE:=ENNReal.ofReal_le_ofReal hNorm
  rw [ENNReal.ofReal_add (by positivity) (norm_nonneg _),ENNReal.ofReal_add (norm_nonneg _) (by positivity)] at hE
  exact hE.trans (add_le_add le_rfl (hPair M c hM hc f hf a b hTrace hCharge y x hy hx hh hh1 hxy))

end YauGap.Rotation
