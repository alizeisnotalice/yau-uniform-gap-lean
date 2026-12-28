module
public import YauGap.Limit.ActualPoissonH1Weak
public import YauGap.Limit.ActualPoissonLipGraph
public import YauGap.Rotation.IncrementSelectedCanonicalHessian

@[expose] public noncomputable section
open Filter Set MeasureTheory Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal NNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation YauGap.Resolvent
namespace YauGap.Limit
variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}
local notation "V" => LocalAmbient n
local notation "E2" => Lp (CovariantTensor n) 2 (sphereVolume n)

namespace ActualSmoothPoissonCharge

theorem smul_J (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {d:ℝ}(F:ActualSmoothPoissonCharge M c d)(k:ℝ):
    (F.smul hM hc k).J hM=k•F.J hM:=
  surfaceGradientL2_mul hM (F.hb.of_le (by simp)) k

theorem smul_T (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {d:ℝ}(F:ActualSmoothPoissonCharge M c d)(k:ℝ):
    (F.smul hM hc k).T hM hc=k•F.T hM hc:=by
  apply Lp.ext
  have hAE:∀ᵐ q∂sphereVolume n,q∈region M c false ∪ region M c true:=by
    rw [sphereVolume_eq_hausdorff_restrict,←restrict_sphere_sdiff_hypersurface hM,region_union]
    exact ae_restrict_mem (isClosed_sphere.measurableSet.diff hM.1.measurableSet)
  filter_upwards [hAE,actualChamberTL2_ae hM hc (F.smul hM hc k).hf,
    actualChamberTL2_ae hM hc F.hf,Lp.coeFn_smul k (F.T hM hc)] with q hq h1 h2 h3
  change (F.smul hM hc k).T hM hc q=(k•F.T hM hc) q
  rw [h3,Pi.smul_apply]
  change (actualChamberTL2 hM hc (F.smul hM hc k).hf) q=k•actualChamberTL2 hM hc F.hf q
  rw [h1,h2]
  have hOne(s:Bool)(hs:q∈region M c s):actualChamberT M c (F.smul hM hc k).f q=
      k•actualChamberT M c F.f q:=by
    unfold actualChamberT
    rw [eqOn_glueSphereRegions _ s hs,eqOn_glueSphereRegions _ s hs]
    exact increment_hessian_constant_scale (mem_sphere_zero_iff_norm.mp (region_subset M c s hs).1)
      (F.hf s q (subset_closure hs)) k
  exact hq.elim (hOne false) (hOne true)

end ActualSmoothPoissonCharge

/-- Actual physical smooth-charge Hessian homogeneity. Scale the
genuine fixed-compensation smooth profiles and use their uniqueness. -/
theorem actualCanonicalPoissonT_smul
    (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    {f:V→ℝ}(hf:ContDiff ℝ ∞ f)(k:ℝ):
    actualCanonicalPoissonT hM hc hn (fun x=>k*f x) (contDiff_const.mul hf)=
      k•actualCanonicalPoissonT hM hc hn f hf:=by
  obtain ⟨F,_,hJ,_,hT⟩:=actualCanonicalPoissonT_approx hM hc hn hf
  obtain ⟨R,_,hR,_,hV⟩:=actualCanonicalPoissonT_approx hM hc hn (contDiff_const.mul hf : ContDiff ℝ ∞ (fun x=>k*f x))
  let d:=(∫q,f q∂surfaceMeasure M)/(sphereVolume n).real univ
  have hd:(∫q,k*f q∂surfaceMeasure M)/(sphereVolume n).real univ=k*d:=by
    rw [integral_const_mul]
    dsimp [d]
    ring
  let Z(j:ℕ):ActualSmoothPoissonCharge M c (k*d):=(F j).smul hM hc k
  let P(j:ℕ):ActualSmoothPoissonCharge M c ((∫q,k*f q∂surfaceMeasure M)/(sphereVolume n).real univ):=hd.symm ▸ Z j
  have hJcast:∀{d e:ℝ}(h:d=e)(P:ActualSmoothPoissonCharge M c d),
      (h ▸ P :ActualSmoothPoissonCharge M c e).J hM=P.J hM:=by intro d e h P;cases h;rfl
  have hTcast:∀{d e:ℝ}(h:d=e)(P:ActualSmoothPoissonCharge M c d),
      (h ▸ P :ActualSmoothPoissonCharge M c e).T hM hc=P.T hM hc:=by intro d e h P;cases h;rfl
  have hPJ(j:ℕ):(P j).J hM=k•(F j).J hM:=
    (hJcast hd.symm (Z j)).trans (ActualSmoothPoissonCharge.smul_J hM hc (F j) k)
  have hPT(j:ℕ):(P j).T hM hc=k•(F j).T hM hc:=
    (hTcast hd.symm (Z j)).trans (ActualSmoothPoissonCharge.smul_T hM hc (F j) k)
  have hKJ:Tendsto (fun j=>(P j).J hM) atTop
      (𝓝 (surfaceGradientL2 hM (fun x=>k*f x) ((contDiff_const.mul hf).of_le (by simp)))):=by
    rw [surfaceGradientL2_mul hM (hf.of_le (by simp)) k]
    exact (hJ.const_smul k).congr (fun j=>(hPJ j).symm)
  have hKT:Tendsto (fun j=>(P j).T hM hc) atTop
      (𝓝 (k•actualCanonicalPoissonT hM hc hn f hf)):=
    (hT.const_smul k).congr (fun j=>(hPT j).symm)
  exact ActualSmoothPoissonCharge.tensor_limit_unique hM hc hn R P hR hKJ hV hKT

/-- Actual H¹ closed-graph extension preserves arbitrary real
amplitudes. No linearity of a noncanonical chosen representative. -/
theorem actualPoissonH1T_smul (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    (B:graphClosure hM)(k:ℝ):
    actualPoissonH1T hM hc hn (k•B)=k•actualPoissonH1T hM hc hn B:=by
  obtain ⟨f,hf,hv,hJ,hT⟩:=actualPoissonH1T_approx hM hc hn B
  let g(j:ℕ)(x:V):ℝ:=k*f j x
  have hg(j:ℕ):ContDiff ℝ ∞ (g j):=contDiff_const.mul (hf j)
  have hv':Tendsto (fun j=>surfaceL2 hM (g j) (hg j).continuous) atTop (𝓝 (k•B).val.fst):=by
    have he(j:ℕ):surfaceL2 hM (g j) (hg j).continuous=k•surfaceL2 hM (f j) (hf j).continuous:=
      surfaceL2_mul hM (hf j).continuous k
    exact (hv.const_smul k).congr fun j=>(he j).symm
  have hJ':Tendsto (fun j=>surfaceGradientL2 hM (g j) ((hg j).of_le (by simp))) atTop (𝓝 (k•B).val.snd):=by
    have he(j:ℕ):surfaceGradientL2 hM (g j) ((hg j).of_le (by simp))=
        k•surfaceGradientL2 hM (f j) ((hf j).of_le (by simp)):=
      surfaceGradientL2_mul hM ((hf j).of_le (by simp)) k
    exact (hJ.const_smul k).congr fun j=>(he j).symm
  have hU:=actualPoissonH1T_tendsto hM hc hn (k•B) hg hv' hJ'
  have he(j:ℕ):actualCanonicalPoissonT hM hc hn (g j) (hg j)=k•actualCanonicalPoissonT hM hc hn (f j) (hf j):=
    actualCanonicalPoissonT_smul hM hc hn (hf j) k
  exact tendsto_nhds_unique hU ((hT.const_smul k).congr fun j=>(he j).symm)

/-- True normalization commutes with real scalar multiplication. -/
theorem normalizedVolumeL2_smul_actual {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]
    (T:Lp H 2 (sphereVolume n))(k:ℝ):
    normalizedVolumeL2 (k•T)=k•normalizedVolumeL2 T:=by
  apply Lp.ext
  have he:=normalizedPullback_transfer measurable_subtypeVal (sphericalProbability_map_ambient (n:=n))
    (Lp.coeFn_smul k T)
  filter_upwards [normalizedVolumeL2_ae (k•T),normalizedVolumeL2_ae T,he,Lp.coeFn_smul k (normalizedVolumeL2 T)] with x h1 h2 h3 h4
  rw [h1,h4,Pi.smul_apply,h2]
  exact h3

theorem actualPoissonH1TN_smul (hM:Hypersurface M)(hc:GlobalSides (wall M) c)(hn:0<n)
    (B:graphClosure hM)(k:ℝ):
    actualPoissonH1TN hM hc hn (k•B)=k•actualPoissonH1TN hM hc hn B:=by
  unfold actualPoissonH1TN
  rw [actualPoissonH1T_smul hM hc hn B k,normalizedVolumeL2_smul_actual]

/-- If the actual Lipschitz trace is scaled on the wall, its
canonical graph and therefore Hessian obtain exactly the same
scaling. No derivative agreement is assumed separately. -/
theorem actualLipschitzGraph_smul (hM:Hypersurface M)(hc:GlobalSides (wall M) c)
    {f g:V→ℝ}{K L:ℝ≥0}(hf:LipschitzOnWith K f (unitSphere n))
    (hg:LipschitzOnWith L g (unitSphere n))(k:ℝ)(he:EqOn g (fun x=>k*f x) M):
    actualLipschitzGraph hM hc g hg=k•actualLipschitzGraph hM hc f hf:=by
  apply injective_Jambient hM
  rw [map_smul]
  apply Lp.ext
  filter_upwards [(actualLipschitzGraph_ae hM hc hg).1,(actualLipschitzGraph_ae hM hc hf).1,
    Lp.coeFn_smul k ((actualLipschitzGraph hM hc f hf).val.fst),
    ae_restrict_mem (μ:=(μHE[n]:Measure V)) hM.1.measurableSet] with x h1 h2 h3 hx
  change (actualLipschitzGraph hM hc g hg).val.fst x=(k•(actualLipschitzGraph hM hc f hf).val.fst) x
  rw [h1,h3,Pi.smul_apply,h2]
  exact he hx

end YauGap.Limit
