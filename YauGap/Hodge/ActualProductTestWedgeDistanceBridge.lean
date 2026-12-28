module
public import YauGap.Hodge.ActualProductTestWedgeDistanceSelected

@[expose] public noncomputable section
open MeasureTheory MeasureTheory.Measure Set Filter Metric Real Function Finset
open YauGap.Geometry YauGap.Hodge YauGap.Harmonic YauGap.Spectral YauGap.Sampling YauGap.Separation YauGap.Rotation YauGap.Limit YauGap.Normalization
open scoped Topology ContDiff InnerProductSpace ENNReal BigOperators NNReal
namespace YauGap.Hodge
variable {n:ℕ}
local notation "V" => LocalAmbient n
local notation "S" => RoundSphere n

theorem actualProduct_source_restrict_smul (M P:Set V)(a:ℝ≥0∞):
    (volumeSphereTraceMeasure M a).restrict ((Subtype.val:S→V) ⁻¹' P)=
      a•rootWedgePhysicalSource M P:=by
  have he:MeasurableEmbedding (Subtype.val:S→V):=MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet
  unfold volumeSphereTraceMeasure rootWedgePhysicalSource
  rw[←he.comap_restrict,Measure.restrict_smul,Measure.comap_smul]

theorem actualProduct_projected_ball_integrable {M:Set V}(hM:Hypersurface M){ψ:V→ℝ}{K:ℝ≥0}
    (hψ:LipschitzWith K ψ)(y:S)(h:ℝ)(hh:0<h)(hh1:h≤1):
    Integrable (projectedGradientEnergy M ψ y) (projectedGradientBallProbability y h):=by
  letI:IsProbabilityMeasure (projectedGradientBallProbability y h):=projectedGradientBallProbability_isProbability hh hh1 y
  have hm:Measurable (projectedGradientEnergy M ψ y):=
    (projectedGradient_transport_measurable hM ψ).comp (f:=fun x:S=>(y,x)) (measurable_const.prodMk measurable_id)
  exact Integrable.of_bound hm.aestronglyMeasurable ((4*(K:ℝ))^2) (ae_of_all _ fun x=>by
    rw[Real.norm_eq_abs,abs_of_nonneg (projectedGradientEnergy_bounds hM hψ y x).1]
    exact (projectedGradientEnergy_bounds hM hψ y x).2)

theorem actualProduct_projected_ball_integrable_source {M P:Set V}(hM:Hypersurface M)(hP:MeasurableSet P)
    {ψ:V→ℝ}{K:ℝ≥0}(hψ:LipschitzWith K ψ)(h:ℝ)(hh:0<h)(hh1:h≤1):
    Integrable (fun y:S=>projectedGradientBallEnergy M ψ y h) (rootWedgePhysicalSource M P):=by
  letI:IsFiniteMeasure (rootWedgePhysicalSource M P):=root_wedge_source_finite hM hP
  exact Integrable.of_bound (projectedGradientBallEnergy_measurable hM ψ h).aestronglyMeasurable ((4*(K:ℝ))^2)
    (ae_of_all _ fun y=>by
      rw[Real.norm_eq_abs,abs_of_nonneg (projectedGradientBallEnergy_bounds hM hψ y hh hh1).1]
      exact (projectedGradientBallEnergy_bounds hM hψ y hh hh1).2)

variable {Ms:ℕ→Set (LocalAmbient n)}{hMs:∀i,Hypersurface (Ms i)}
variable {P:SelectedPhysicalData Ms hMs}{hn:0<n}
variable {K Λ c₀ δ B cap θ:ℝ}{L:ℝ≥0}
variable {G:SelectedAccessibleGeometry P hn K Λ c₀ δ B cap θ L}
variable {a C Lc ε:ℝ}(T:ActualSpatialContactFamily G a C Lc ε)

/-- The actual unnormalized physical dyadic projected-energy bound of
the distance gradient used by the grouped wedge normal estimate.
The exact surface weight κ is divided out, not lost. -/
theorem actualProduct_distance_wedge_projected (hn2:2≤n)(ha:0<a)(hC:0<C)(hK:0<K)(hδ:0<δ)
    (hcap:0<cap)(hcap1:cap≤1)(hLc:0<Lc)(hε:0<ε)(hΛ:0≤Λ)(hB:0≤B)
    (A:ℝ){μ:Measure (orthogonalStabilizer (0:V))}[IsHaarMeasure μ][IsProbabilityMeasure μ][IsMulRightInvariant μ]:
    ∃b W:ℝ,0<b∧0<W∧∀ᶠ i in atTop,∀(hi:G.N ≤ i),∀t∈Ioo (0:ℝ) b,∀l:ℕ,
      let Q:=P.filtered hn
      (∑j∈T.F.I i,rootWedgeProjectedEnergy n
        (rootWedgePhysicalSource (Q.M i) (support (T.F.chi i j))) (rootWedgePhysicalOutput (n:=n) univ)
        (rootWedgeDyadicRadius (t*T.F.r i j) l)
        (fun y:S=>rootWedgeNormalExt (Q.M i) (Q.c i) y)
        (fun x:S=>actualProductAlphaVector T A i hi j (3:Fin 5) x))
      ≤ENNReal.ofReal (W/Q.κ i):=by
  obtain ⟨b₀,W,hb₀,hW,hDist⟩:=actualProduct_distance_selected T hn2 ha hC hK hδ hcap hcap1 hLc hε hΛ hB (μ:=μ)
  obtain ⟨b₁,hb₁,hPatch⟩:=actualProduct_distance_patch T hn2 ha hC hK hδ hcap hcap1 hLc hε
  obtain ⟨Cvol,hCvol,hVol⟩:=actualProduct_global_volume_growth n
  let b:=min (b₀/2) (min (b₁/2) (1/2))
  have hb:0<b:=lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  let Avol:=Cvol*2^(n+1)
  have hAV:0≤Avol:=by dsimp[Avol];positivity
  refine ⟨b,1+Avol*W,hb,by positivity,?_⟩
  filter_upwards[hDist] with i hDisti
  intro hi t ht l Q
  have hκ:0<Q.κ i:=P.hκ i
  let D:=G.D i hi
  let r:=T.F.r i
  let h:=fun j=>rootWedgeDyadicRadius (t*r j) l
  let Src:=fun j=>support (T.F.chi i j)
  let τ:=fun j=>rootWedgePhysicalSource (Q.M i) (Src j)
  let ψ:=fun j=>clippedWeightedLogDistance (Q.M i) D.v Lc (r j/16)
  let p:=fun j=>fun y:S=>projectedGradientBallEnergy (Q.M i) (ψ j) y (2*h j)
  let ν:=volumeSphereTraceMeasure (Q.M i) (ENNReal.ofReal (Q.κ i))
  have hh(j:ℤ)(hj:j∈T.F.I i):0<h j∧h j≤t*r j:=by
    have hr:0<r j:=(T.F.scale i j hj).1
    have ht0:0<t:=ht.1
    exact ⟨by unfold h rootWedgeDyadicRadius;positivity,root_wedge_dyadicRadius_le (by positivity) l⟩
  have hh1(j:ℤ)(hj:j∈T.F.I i):2*h j≤1:=by
    have ht1:t≤1/2:=ht.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hr:=T.F.scale i j hj
    nlinarith [(hh j hj).2,mul_le_mul_of_nonneg_left hr.2 ht.1.le]
  have hBall(j:ℤ)(hj:j∈T.F.I i)(y:S)(hy:y∈actualProductDistanceSource T i j):
      ∀x∈projectedGradientBall y (2*h j),r j/16<Contacts.distance (Q.M i) D.v Lc (x:V):=by
    intro x hx
    have hyS:(y:V)∈unitSphere n:=mem_sphere_zero_iff_norm.mp y.property
    have hxS:(x:V)∈unitSphere n:=mem_sphere_zero_iff_norm.mp x.property
    have ht':t≤b₁/2:=ht.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hScale:2*h j≤b₁*r j:=by nlinarith [(hh j hj).2,mul_le_mul_of_nonneg_right ht' (T.F.scale i j hj).1.le]
    have hdb:dist (x:V) (y:V)<b₁*r j:=(root_wedge_chord_le_angle x y).trans_lt (hx.trans_le hScale)
    have h:= (hPatch i hi j hj y hyS (Or.inl hy) x ⟨hdb,hxS⟩).2
    change r j/16<T.F.Ddist i x at h
    simp only[ActualSpatialCutoffFamily.Ddist,dite_eq_left hi] at h
    exact h
  have hP(j:ℤ):MeasurableSet (Src j):=((measurableSet_eq_fun (T.F.chi_measurable i j hLc) measurable_const)).compl
  have hSrc(j:ℤ):MeasurableSet (actualProductDistanceSource T i j):=(hP j).preimage measurable_subtypeVal
  have hLip(j:ℤ)(hj:j∈T.F.I i):LipschitzWith ⟨Real.exp Lc/(r j/16),by have hp:0<r j:=(T.F.scale i j hj).1;positivity⟩ (ψ j):=
    clippedWeightedLogDistance_lipschitz (Q.hM i) D.continuous_v (G.competitor i hi) hLc.le (div_pos (T.F.scale i j hj).1 (by norm_num))
  have hInt(j:ℤ)(hj:j∈T.F.I i):Integrable (p j) (τ j):=
    actualProduct_projected_ball_integrable_source (Q.hM i) (hP j) (hLip j hj) _ (by have hp:0<h j:=(hh j hj).1;positivity) (hh1 j hj)
  have hpnn(j:ℤ)(hj:j∈T.F.I i):∀y,0≤p j y:=fun y=>(projectedGradientBallEnergy_bounds (Q.hM i) (hLip j hj) y
    (by have hp:0<h j:=(hh j hj).1;positivity) (hh1 j hj)).1
  have hScale(j:ℤ)(hj:j∈T.F.I i):0<2*h j∧2*h j≤b₀*r j:=by
    have ht':t≤b₀/2:=ht.2.le.trans (min_le_left _ _)
    refine ⟨by have hp:0<h j:=(hh j hj).1;positivity,?_⟩
    nlinarith [(hh j hj).2,mul_le_mul_of_nonneg_right ht' (T.F.scale i j hj).1.le]
  have hSum:=hDisti hi (fun j=>2*h j) hScale
  have hEq(j:ℤ)(hj:j∈T.F.I i):
      (∫y in actualProductDistanceSource T i j,
        projectedGradientBallEnergy (Q.M i) (weightedLogDistance (Q.M i) D.v Lc) y (2*h j)∂ν)
      =Q.κ i*(∫y,p j y∂τ j):=by
    have hhEq:(∫y in actualProductDistanceSource T i j,
        projectedGradientBallEnergy (Q.M i) (weightedLogDistance (Q.M i) D.v Lc) y (2*h j)∂ν)
      =∫y in actualProductDistanceSource T i j,p j y∂ν:=by
      apply setIntegral_congr_fun (hSrc j)
      intro y hy
      exact projectedGradientBallEnergy_unclip (Q.hM i) D.continuous_v (G.competitor i hi) hLc.le y (hBall j hj y hy)
    rw[hhEq]
    change ∫y,p j y∂ν.restrict ((Subtype.val:S→V) ⁻¹' Src j)=_
    rw[actualProduct_source_restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hκ.le,smul_eq_mul]
  have hSreal:∑j∈T.F.I i,∫y,p j y∂τ j≤W/Q.κ i:=by
    apply (le_div_iff₀ hκ).mpr
    rw[mul_comm,Finset.mul_sum]
    calc
      _=∑j∈T.F.I i,∫y in actualProductDistanceSource T i j,
        projectedGradientBallEnergy (Q.M i) (weightedLogDistance (Q.M i) D.v Lc) y (2*h j)∂ν:=
          sum_congr rfl fun j hj=>(hEq j hj).symm
      _≤W:=hSum
  have hSL:∑j∈T.F.I i,∫⁻y,ENNReal.ofReal (p j y)∂τ j≤ENNReal.ofReal (W/Q.κ i):=by
    calc
      _=ENNReal.ofReal (∑j∈T.F.I i,∫y,p j y∂τ j):=by
        rw[ENNReal.ofReal_sum_of_nonneg fun j hj=>integral_nonneg (hpnn j hj)]
        exact sum_congr rfl fun j hj=>(ofReal_integral_eq_lintegral_ofReal (hInt j hj) (ae_of_all _ (hpnn j hj))).symm
      _≤_:=ENNReal.ofReal_le_ofReal hSreal
  have hB(j:ℤ)(hj:j∈T.F.I i):rootWedgeProjectedEnergy n (τ j) (rootWedgePhysicalOutput (n:=n) univ) (h j)
      (fun y:S=>rootWedgeNormalExt (Q.M i) (Q.c i) y)
      (fun x:S=>actualProductAlphaVector T A i hi j (3:Fin 5) x)
      ≤ENNReal.ofReal Avol*(∫⁻y,ENNReal.ofReal (p j y)∂τ j):=by
    apply root_wedge_projected_average_bridge (Q:=univ) (Q.hM i) (hP j) (Q.hc i) (ψ j)
      (actualProductAlphaVector T A i hi j (3:Fin 5)) _ (hh j hj).1 (hh1 j hj) hCvol
      (fun x=>hVol x _ (by have hp:0<h j:=(hh j hj).1;positivity))
      (fun y=>actualProduct_projected_ball_integrable (Q.hM i) (hLip j hj) y _ (by have hp:0<h j:=(hh j hj).1;positivity) (hh1 j hj))
    intro x hx
    exact (actualProduct_alpha_vector_properties T A i hi j (3:Fin 5)).2.2.2 x hx
  calc
    _≤∑j∈T.F.I i,ENNReal.ofReal Avol*(∫⁻y,ENNReal.ofReal (p j y)∂τ j):=sum_le_sum fun j hj=>hB j hj
    _=ENNReal.ofReal Avol*(∑j∈T.F.I i,∫⁻y,ENNReal.ofReal (p j y)∂τ j):=by rw[Finset.mul_sum]
    _≤ENNReal.ofReal Avol*ENNReal.ofReal (W/Q.κ i):=mul_le_mul_right hSL _
    _≤_:=by
      rw[←ENNReal.ofReal_mul hAV]
      apply ENNReal.ofReal_le_ofReal
      rw[←mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hκ.le

end YauGap.Hodge
