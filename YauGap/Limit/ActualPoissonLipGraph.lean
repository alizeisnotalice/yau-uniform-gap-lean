module
public import YauGap.Limit.ActualPoissonH1
public import YauGap.Hodge.ActualProductTestL2
public import YauGap.Hodge.ActualProductTestSphereExtension
public import YauGap.Hodge.ActualProductTestProfileLip
public import YauGap.Resolvent.Closability

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent

namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n

/-- The two strong Sobolev slots of the actual bounded smooth approximation.
In particular the intrinsic limit is the genuine chart trace derivative,
not a volume-a.e. derivative restricted to M. -/
theorem actualProductScalarData_graph (hM:Hypersurface M)
    {f:V→ℝ}(P:ActualProductScalarData M f):
    ∃ B:graphClosure hM,(B.val.fst:V→ℝ)=ᵐ[surfaceMeasure M] f ∧
      (B.val.snd:V→V)=ᵐ[surfaceMeasure M] intrinsicTraceGradient M f ∧
      Tendsto (fun j=>surfaceL2 hM (P.u j) (P.smooth j).continuous) atTop (𝓝 B.val.fst) ∧
      Tendsto (fun j=>surfaceGradientL2 hM (P.u j) ((P.smooth j).of_le (by simp))) atTop (𝓝 B.val.snd):=by
  letI:IsFiniteMeasure (surfaceMeasure M):=surfaceMeasure_finite hM.1 hM.2.2.2.1
  have hMem:∀ᵐ x∂surfaceMeasure M,x∈M:=ae_restrict_mem hM.1.measurableSet
  let v(j:ℕ):ScalarL2 M:=surfaceL2 hM (P.u j) (P.smooth j).continuous
  let J(j:ℕ):VectorL2 M:=surfaceGradientL2 hM (P.u j) ((P.smooth j).of_le (by simp))
  have hvRep:∀ᵐ x∂surfaceMeasure M,∀j,v j x=P.u j x:=
    ae_all_iff.mpr fun j=>surfaceL2_ae hM _ (P.smooth j).continuous
  have hJRep:∀ᵐ x∂surfaceMeasure M,∀j,J j x=intrinsicTraceGradient M (P.u j) x:=by
    apply ae_all_iff.mpr
    intro j
    filter_upwards [hMem,surfaceGradientL2_ae hM _ ((P.smooth j).of_le (by simp))] with x hx hJ
    exact hJ.trans (YauGap.Sampling.actualSpatial_intrinsic_smooth_eq hM (P.smooth j) hx).symm
  obtain ⟨v0,hv0,hv⟩:=actualProduct_L2_of_uniform_ae v f
    (by filter_upwards [hvRep,hMem] with x hx hM';
        exact (P.value_limit x (hM.2.2.1 x hM')).congr (fun j=>(hx j).symm))
    (C:=P.B) (by intro j;filter_upwards [hvRep,hMem] with x hx hM';rw [hx];exact P.value_bound j x (hM.2.2.1 x hM'))
  obtain ⟨J0,hJ0,hJ⟩:=actualProduct_L2_of_uniform_ae J (intrinsicTraceGradient M f)
    (by filter_upwards [hJRep,P.trace_limit] with x hx hP;exact hP.congr (fun j=>(hx j).symm))
    (C:=P.B) (by intro j;filter_upwards [hJRep,hMem] with x hx hM';rw [hx];exact P.trace_bound j x hM')
  let q:PairL2 M:=WithLp.toLp 2 (v0,J0)
  have hT:Tendsto (fun j=>smoothPair hM (P.u j) (P.smooth j)) atTop (𝓝 q):=
    ((WithLp.prod_continuous_toLp 2 (ScalarL2 M) (VectorL2 M)).tendsto _).comp (hv.prodMk_nhds hJ)
  have hq:q∈graphClosure hM:=
    (smoothGraph hM).isClosed_topologicalClosure.mem_of_tendsto hT
      (Eventually.of_forall fun j=>(smoothGraph hM).le_topologicalClosure ⟨P.u j,P.smooth j,rfl⟩)
  exact ⟨⟨q,hq⟩,hv0,hJ0,hv,hJ⟩

theorem exists_actualLipschitzGraph (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (f:V→ℝ){K:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n)):
    ∃ B:graphClosure hM,(B.val.fst:V→ℝ)=ᵐ[surfaceMeasure M] f ∧
      (B.val.snd:V→V)=ᵐ[surfaceMeasure M] intrinsicTraceGradient M f:=by
  obtain ⟨P⟩:=actualProduct_scalar_data_sphere hM hc f hf
  obtain ⟨B,hv,hJ,_,_⟩:=actualProductScalarData_graph hM P
  exact ⟨B,hv,hJ⟩

def actualLipschitzGraph (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    (f:V→ℝ){K:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n)):graphClosure hM:=
  (exists_actualLipschitzGraph hM hc f hf).choose

theorem actualLipschitzGraph_ae (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:V→ℝ}{K:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n)):
    ((actualLipschitzGraph hM hc f hf).val.fst:V→ℝ)=ᵐ[surfaceMeasure M] f ∧
    ((actualLipschitzGraph hM hc f hf).val.snd:V→V)=ᵐ[surfaceMeasure M] intrinsicTraceGradient M f:=
  (exists_actualLipschitzGraph hM hc f hf).choose_spec

theorem actualLipschitzGraph_eq_of_value (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:V→ℝ}{K:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n))
    (B:graphClosure hM)(hB:(B.val.fst:V→ℝ)=ᵐ[surfaceMeasure M] f):
    B=actualLipschitzGraph hM hc f hf:=
  injective_Jambient hM (Lp.ext (hB.trans (actualLipschitzGraph_ae hM hc hf).1.symm))

theorem actualLipschitzGraph_approx (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:V→ℝ}{K:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n))
    (P:ActualProductScalarData M f):
    Tendsto (fun j=>surfaceL2 hM (P.u j) (P.smooth j).continuous) atTop
      (𝓝 (actualLipschitzGraph hM hc f hf).val.fst) ∧
    Tendsto (fun j=>surfaceGradientL2 hM (P.u j) ((P.smooth j).of_le (by simp))) atTop
      (𝓝 (actualLipschitzGraph hM hc f hf).val.snd):=by
  obtain ⟨B,hv,_,hV,hJ⟩:=actualProductScalarData_graph hM P
  rw [←actualLipschitzGraph_eq_of_value hM hc hf B hv]
  exact ⟨hV,hJ⟩

theorem actualLipschitzGraph_smooth (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f:V→ℝ}{K:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n))(hs:ContDiff ℝ ∞ f):
    actualLipschitzGraph hM hc f hf=smoothGraphVector hM f hs:=
  (actualLipschitzGraph_eq_of_value hM hc hf (smoothGraphVector hM f hs) (surfaceL2_ae hM f hs.continuous)).symm

end YauGap.Limit
