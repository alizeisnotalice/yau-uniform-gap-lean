module
public import YauGap.Limit.ActualPoissonSmoothChargeApprox

@[expose] public noncomputable section
open Filter Set MeasureTheory MeasureTheory.Measure Function Metric
open scoped ContDiff Topology InnerProductSpace MeasureTheory ENNReal
open YauGap.Geometry YauGap.Harmonic YauGap.Hodge YauGap.Separation YauGap.Rotation

namespace YauGap.Limit

section Measure

variable {X Y H:Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {μ:Measure X} {ν:Measure Y} {c:ℝ≥0∞} {ι:Y→X}

theorem normalizedPullback_mem (hm:Measurable ι)(he:ν.map ι=c•μ)(hc:c≠⊤)
    (u:Lp H 2 μ):MemLp (u ∘ ι) 2 ν:=
  ((Lp.memLp u).smul_measure hc).comp_measurePreserving ⟨hm,he⟩

def normalizedPullback (hm:Measurable ι)(he:ν.map ι=c•μ)(hc:c≠⊤)
    (u:Lp H 2 μ):Lp H 2 ν:=(normalizedPullback_mem hm he hc u).toLp _

theorem normalizedPullback_ae (hm:Measurable ι)(he:ν.map ι=c•μ)(hc:c≠⊤)
    (u:Lp H 2 μ):
    (normalizedPullback hm he hc u : Y→H)=ᵐ[ν] u ∘ ι:=
  (normalizedPullback_mem hm he hc u).coeFn_toLp

theorem normalizedPullback_transfer (hm:Measurable ι)(he:ν.map ι=c•μ)
    {u v:X→H}(h:u=ᵐ[μ]v) : u ∘ ι=ᵐ[ν]v ∘ ι:=
  (show MeasurePreserving ι ν (c•μ) from ⟨hm,he⟩).quasiMeasurePreserving.ae_eq_comp
    (ae_smul_measure h c)

theorem normalizedPullback_sub (hm:Measurable ι)(he:ν.map ι=c•μ)(hc:c≠⊤)
    (u v:Lp H 2 μ):
    normalizedPullback hm he hc (u-v)=normalizedPullback hm he hc u-normalizedPullback hm he hc v:=by
  apply Lp.ext
  filter_upwards [normalizedPullback_ae hm he hc (u-v),normalizedPullback_ae hm he hc u,
    normalizedPullback_ae hm he hc v,Lp.coeFn_sub (normalizedPullback hm he hc u) (normalizedPullback hm he hc v),
    normalizedPullback_transfer hm he (Lp.coeFn_sub u v)] with y h1 h2 h3 h4 h5
  rw [h1,h4,Pi.sub_apply,h2,h3]
  exact h5

theorem normalizedPullback_norm_sq (hm:Measurable ι)(he:ν.map ι=c•μ)(hc:c≠⊤)
    (u:Lp H 2 μ):
    ‖normalizedPullback hm he hc u‖^2=c.toReal*‖u‖^2:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  have hNorm : ∫y,⟪normalizedPullback hm he hc u y,normalizedPullback hm he hc u y⟫_ℝ∂ν =
      ∫y,‖u (ι y)‖^2∂ν:=by
    apply integral_congr_ae
    filter_upwards [normalizedPullback_ae hm he hc u] with y hy
    rw [hy,Function.comp_apply,real_inner_self_eq_norm_sq]
  rw [hNorm]
  have hM : AEStronglyMeasurable (fun x=>‖u x‖^2) (ν.map ι):=by
    rw [he]
    exact ((Lp.aestronglyMeasurable u).norm.pow 2).smul_measure _
  have hI:=integral_map hm.aemeasurable hM
  rw [he,integral_smul_measure,smul_eq_mul] at hI
  rw [←hI]
  congr 1
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem normalizedPullback_norm (hm:Measurable ι)(he:ν.map ι=c•μ)(hc:c≠⊤)
    (u:Lp H 2 μ):
    ‖normalizedPullback hm he hc u‖=Real.sqrt c.toReal*‖u‖:=by
  have hh:=normalizedPullback_norm_sq hm he hc u
  have hR : (Real.sqrt c.toReal*‖u‖)^2=c.toReal*‖u‖^2:=by
    rw [mul_pow,Real.sq_sqrt ENNReal.toReal_nonneg]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (hh.trans hR.symm)

theorem normalizedPullback_continuous (hm:Measurable ι)(he:ν.map ι=c•μ)(hc:c≠⊤) :
    Continuous (normalizedPullback hm he hc : Lp H 2 μ→Lp H 2 ν):=by
  apply LipschitzWith.continuous (K:=⟨Real.sqrt c.toReal,Real.sqrt_nonneg _⟩)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,dist_eq_norm,←normalizedPullback_sub hm he hc,normalizedPullback_norm hm he hc]
  rfl

end Measure

variable {n:ℕ} {M:Set (LocalAmbient n)} {c:Round n→Bool}

def normalizedVolumeL2 {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H] :
    Lp H 2 (sphereVolume n) → Lp H 2 (sphericalProbability (LocalAmbient n)) :=
  normalizedPullback measurable_subtypeVal sphericalProbability_map_ambient
    (ENNReal.inv_ne_top.mpr (by exact (ENNReal.toReal_pos_iff.mp (roundVolume_mass_pos n)).1.ne'))

def normalizedSurfaceL2 {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]
    (hM:Hypersurface M) : Lp H 2 (surfaceMeasure M) → Lp H 2 (sphericalSurfaceMeasure M) :=
  normalizedPullback measurable_subtypeVal (sphericalSurfaceMeasure_map hM)
    (ENNReal.inv_ne_top.mpr (by exact (ENNReal.toReal_pos_iff.mp (roundVolume_mass_pos n)).1.ne'))

theorem normalizedVolumeL2_continuous {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H] :
    Continuous (normalizedVolumeL2 (n:=n) (H:=H)):=normalizedPullback_continuous _ _ _

theorem normalizedSurfaceL2_continuous {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]
    (hM:Hypersurface M):Continuous (normalizedSurfaceL2 hM (H:=H)):=normalizedPullback_continuous _ _ _

theorem normalizedVolumeL2_ae {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]
    (u:Lp H 2 (sphereVolume n)) :
    (normalizedVolumeL2 u : RoundSphere n→H)=ᵐ[sphericalProbability (LocalAmbient n)]
      fun x:RoundSphere n=>u x:=normalizedPullback_ae _ _ _ u

theorem normalizedSurfaceL2_ae {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℝ H]
    (hM:Hypersurface M)(u:Lp H 2 (surfaceMeasure M)) :
    (normalizedSurfaceL2 hM u : RoundSphere n→H)=ᵐ[sphericalSurfaceMeasure M]
      fun x:RoundSphere n=>u x:=normalizedPullback_ae _ _ _ u

namespace ActualSmoothPoissonCharge

def pNormalized {d:ℝ}(hM:Hypersurface M)(hc:GlobalSides (wall M) c)(F:ActualSmoothPoissonCharge M c d) :=
  normalizedVolumeL2 (F.p hM hc)
def TNormalized {d:ℝ}(hM:Hypersurface M)(hc:GlobalSides (wall M) c)(F:ActualSmoothPoissonCharge M c d) :=
  normalizedVolumeL2 (F.T hM hc)
def JNormalized {d:ℝ}(hM:Hypersurface M)(F:ActualSmoothPoissonCharge M c d) :=
  normalizedSurfaceL2 hM (F.J hM)
def bNormalized {d:ℝ}(hM:Hypersurface M)(F:ActualSmoothPoissonCharge M c d) :=
  normalizedSurfaceL2 hM (F.bL2 hM)

theorem pNormalized_ae {d:ℝ}(hM:Hypersurface M)(hc:GlobalSides (wall M) c)(F:ActualSmoothPoissonCharge M c d):
    (F.pNormalized hM hc:RoundSphere n→LocalAmbient n)=ᵐ[sphericalProbability (LocalAmbient n)]
      poissonVectorField M c F.f:=
  (normalizedVolumeL2_ae (F.p hM hc)).trans
    (normalizedPullback_transfer measurable_subtypeVal sphericalProbability_map_ambient
      (actualChamberPL2_ae hM hc F.hf))

theorem TNormalized_ae {d:ℝ}(hM:Hypersurface M)(hc:GlobalSides (wall M) c)(F:ActualSmoothPoissonCharge M c d):
    (F.TNormalized hM hc:RoundSphere n→CovariantTensor n)=ᵐ[sphericalProbability (LocalAmbient n)]
      fun x=>covariantCoordinates (poissonTensorField M c F.f x):=by
  refine (normalizedVolumeL2_ae (F.T hM hc)).trans ?_
  refine (normalizedPullback_transfer measurable_subtypeVal sphericalProbability_map_ambient
    (actualChamberTL2_ae hM hc F.hf)).trans (ae_of_all _ fun x=>?_ )
  unfold actualChamberT poissonTensorField glueSphereRegions Set.piecewise
  dsimp only [Function.comp_apply]
  split <;> rfl

theorem JNormalized_ae {d:ℝ}(hM:Hypersurface M)(F:ActualSmoothPoissonCharge M c d):
    (F.JNormalized hM:RoundSphere n→LocalAmbient n)=ᵐ[sphericalSurfaceMeasure M]
      physicalSurfaceGradient M F.b:=by
  refine (normalizedSurfaceL2_ae hM (F.J hM)).trans ?_
  refine (normalizedPullback_transfer measurable_subtypeVal (sphericalSurfaceMeasure_map hM)
    (surfaceGradientL2_ae hM F.b (F.hb.of_le (by simp)))).trans ?_
  filter_upwards [sphericalSurfaceMeasure_ae hM] with x hx
  simp [physicalSurfaceGradient,hx]

theorem bNormalized_ae {d:ℝ}(hM:Hypersurface M)(F:ActualSmoothPoissonCharge M c d):
    (F.bNormalized hM:RoundSphere n→ℝ)=ᵐ[sphericalSurfaceMeasure M]
      fun x=>F.b x:=
  (normalizedSurfaceL2_ae hM (F.bL2 hM)).trans
    (normalizedPullback_transfer measurable_subtypeVal (sphericalSurfaceMeasure_map hM)
      (surfaceL2_ae hM F.b F.hb.continuous))

end ActualSmoothPoissonCharge
end YauGap.Limit
